/- Correctness for the pointer-write EABI leaf shape. -/
import LCC.PowerPC.StoreMemory

namespace LCC.PowerPC.Stores

open Target.Cminor
open Loads (Kind chunk effective Regs write)

private theorem read_ok {t : Target} (x : Target.Value t) :
    readValue t x.toVal = some x := (readValue_iff ..).mpr rfl

private theorem inspect_target (c : Config) (eff : Effects) (ge : Cminor.genv)
    (m : Target.Memory c.target) (f : Cminor.Function) (k : Kind) (d : Int16)
    (cont : Cminor.Cont) (b : Block) (ofs : c.target.Ptrofs) (n : Int32)
    (after : Target.Memory c.target)
    (hc : inspect f = some (k,d))
    (ht : m.storev (chunk k) (effective (.ptr b ofs) d) (.int n) = some after) :
    ∃ final, SameCaller m.raw final after.raw ∧
      Leaf.steps c.target eff ge (.Callstate (.Internal f)
        [(Target.Value.ptr (t := c.target) b ofs).toVal, .Vint n] cont m.raw)
        E0 (.Returnstate (.Vint n) (Cminor.call_cont cont) final) := by
  unfold inspect at hc
  split at hc
  next hs =>
    split at hc
    next x y ch a id id' hparams hbody =>
      split at hc
      next heq =>
        obtain ⟨hne,hid,hid'⟩ := heq
        subst id id'
        simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hc
        obtain ⟨kind,hkind,off,haddr,rfl,rfl⟩ := hc
        have hch := Loads.chunk_select hkind
        subst ch
        let args := [(Target.Value.ptr (t := c.target) b ofs).toVal, .Vint n]
        let e := Cminor.set_params args [x,y]
        have hin : readValue c.target (.Vint n) = some (.int n) := (readValue_iff ..).mpr rfl
        have hargs : acceptArgs c.target args f.fn_sig.sig_args = true := by
          rw [hs.1]
          simp only [args, sig, acceptArgs, read_ok, hin, Option.isSome_some, Bool.true_and]
          rfl
        obtain ⟨m₁,frame,halloc⟩ : ∃ m₁ frame, Mem.alloc m.raw 0 0 = (m₁,frame) :=
          ⟨(Mem.alloc m.raw 0 0).1,(Mem.alloc m.raw 0 0).2,rfl⟩
        obtain ⟨src,hstore,hagree⟩ := storev_alloc halloc ht
        obtain ⟨final,hfree⟩ := Mem.range_perm_free src.raw frame 0 0 (by intro o ho; omega)
        have hfresh := Mem.fresh_block_alloc _ _ _ _ _ halloc
        let sp := Val.Vptr frame POfs.zero
        let stmt := Cminor.Stmt.Sstore (chunk kind) a (.Evar y)
        let ret := Cminor.Stmt.Sreturn (some (.Evar y))
        let seq := Cminor.Cont.Kseq ret cont
        have hsp : readValue c.target sp = some (.ptr frame 0) := (readValue_iff ..).mpr rfl
        have hx := Loads.address_correct c ge (.ptr frame 0) ⟨m₁⟩ x e a b ofs off
          (by simp only [e,args,Cminor.set_params,PTree.gss]) haddr
        have ha : evalIn c.target ge sp e m₁ a = some (effective (.ptr b ofs) off
            (t := c.target)).toVal := by
          simp only [evalIn,hsp,Option.bind_some,hx,Option.map_some]
        have hv (mem : Mem) : evalIn c.target ge sp e mem (.Evar y) = some (.Vint n) := by
          have hy : PTree.get y e = some (.Vint n) := by
            simp only [e,args,Cminor.set_params]
            rw [PTree.gso _ _ _ _ (Ne.symm hne), PTree.gss]
          simp only [evalIn,hsp,Option.bind_some,eval,hy,hin,Option.map_some]
          rfl
        refine ⟨final,hagree.free hfresh hfree,?_⟩
        refine .step (s₂ := .State f f.fn_body cont sp e m₁) (t₁ := E0) ?_ ?_ rfl
        · change Completes eff (prepare c.target ge (.Callstate (.Internal f) args cont m.raw)) _ _
          simp only [prepare,hargs,↓reduceIte,hs.2.2,halloc,hs.2.1,hparams]
          exact .silent _
        rw [hbody]
        refine .step (s₂ := .State f stmt seq sp e m₁) (t₁ := E0) (.silent _) ?_ rfl
        refine .step (s₂ := .State f .Sskip seq sp e src.raw) (t₁ := E0) ?_ ?_ rfl
        · simp only [stmt,prepare,ha,hv,bind,Option.bind_some,storeIn,read_ok,hin,hstore,
            Option.map_some]
          exact .silent _
        refine .step (s₂ := .State f ret cont sp e src.raw) (t₁ := E0) (.silent _) ?_ rfl
        apply Leaf.returnExpr_target c.target eff ge f _ _ _ _ _ _ _ cont rfl (hv src.raw)
        simp only [popFrame,sp,↓reduceIte,hs.2.2,hfree]
      next => contradiction
    next => contradiction
  next => contradiction

theorem compile_target (c : Config) (eff : Effects) (ge : Cminor.genv)
    (m : Target.Memory c.target) (f : Cminor.Function) (image : List Byte)
    (cont : Cminor.Cont) (rs : Regs c) (b : Block) (ofs : c.target.Ptrofs) (n : Int32)
    (hc : compile f = some image) (ha : rs 3 = .ptr b ofs) (hv : rs 4 = .int n) :
    ∃ k d, inspect f = some (k,d) ∧
      runBytes c image (rs,m) =
        (m.storev (chunk k) (effective (rs 3) d) (.int n)).map (fun m' => (write rs (.int n),m')) ∧
      ∀ rs' after, runBytes c image (rs,m) = some (rs',after) →
        (∀ r, r ≠ 3 → rs' r = rs r) ∧
        ∃ final, SameCaller m.raw final after.raw ∧
          Leaf.steps c.target eff ge (.Callstate (.Internal f)
            [(rs 3).toVal,(rs 4).toVal] cont m.raw)
            E0 (.Returnstate (rs' 3).toVal (Cminor.call_cont cont) final) := by
  obtain ⟨⟨k,d⟩,hi,rfl⟩ := Option.map_eq_some_iff.mp hc
  refine ⟨k,d,hi,runBytes_emit c rs m k d n hv, ?_⟩
  intro rs' after hr
  rw [runBytes_emit c rs m _ _ n hv,ha] at hr
  obtain ⟨m',hstore,heq⟩ := Option.map_eq_some_iff.mp hr
  cases heq
  refine ⟨fun r h => if_neg h,?_⟩
  rw [ha,hv]
  exact inspect_target c eff ge m f k d cont b ofs n _ hi hstore

end LCC.PowerPC.Stores
