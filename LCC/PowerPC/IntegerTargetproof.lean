/- Target-indexed Cminor steps for paired longs and conditional selection. -/
import LCC.PowerPC.Targetproof
import LCC.PowerPC.Longproof
import LCC.PowerPC.Select

namespace LCC.PowerPC

open Target.Cminor Asm

private theorem readValue_long (t : Target) (x : Int64) :
    readValue t (.Vlong x) = some (.long x) := (readValue_iff ..).mpr rfl

private theorem readValue_int (t : Target) (x : Int32) :
    readValue t (.Vint x) = some (.int x) := (readValue_iff ..).mpr rfl

namespace Long

theorem compile_target (c : Config) (eff : Effects) (ge : Cminor.genv) (m : Mem)
    (f : Cminor.Function) (image : List Byte) (h : compile c f = some image)
    (k : Cminor.Cont) (rs : Native.Regs) (ca : Int32) :
    let w := Native.words rs
    ∃ rs', runBytes c image rs ca = some rs' ∧
      ∃ m', Stores.SameCaller m m' m ∧ Leaf.steps c.target eff ge (.Callstate (.Internal f)
        [.Vlong (pair w 3 4), .Vlong (pair w 5 6)] k m)
        E0 (.Returnstate (.Vlong (pair rs' 3 4)) (Cminor.call_cont k) m') := by
  unfold compile at h
  split at h
  next hs =>
    split at h
    next a b src x y hargs hbody =>
      split at h
      next hxy =>
        obtain ⟨rfl, rfl, hne⟩ := hxy
        obtain ⟨op, hop, rfl⟩ := Option.map_eq_some_iff.mp h
        refine ⟨Long.run c op rs ca, runBytes_emit .., ?_⟩
        refine Leaf.return_target c.target eff ge f _ k m
          (.long (pair (Long.run c op rs ca) 3 4)) _ hs.2.1 hs.2.2 ?_ hbody ?_
        · rw [hs.1]
          simp only [sig, acceptArgs, readValue_long, Option.isSome_some, argType, Bool.true_and]
        · intro block mem
          simp only [hargs, Target.Cminor.eval, Cminor.set_params, PTree.gss,
            PTree.gso _ _ _ _ (Ne.symm hne), Option.bind_some, readValue_long, bind]
          rw [correct]
          cases src <;> simp only [select, reduceCtorEq, Option.some.injEq] at hop
          all_goals first | contradiction | (subst op; rfl)
      next => contradiction
    next => contradiction
  next => contradiction

end Long

namespace Select

private theorem read_int (t : Target) (ge : Cminor.genv) (b : Block) (m : Mem)
    (e : Cminor.env) (x : Ident) (v : Int32) (he : PTree.get x e = some (.Vint v)) :
    evalIn t ge (.Vptr b POfs.zero) e m (.Evar x) = some (.Vint v) := by
  have hsp : readValue t (.Vptr b POfs.zero) = some (.ptr b 0) :=
    (readValue_iff ..).mpr (by simp [Target.Value.toVal]; rfl)
  simp only [evalIn, hsp, Option.bind_some, eval, he, readValue_int]
  rfl

theorem compile_target (c : Config) (eff : Effects) (ge : Cminor.genv) (m : Mem)
    (f : Cminor.Function) (image : List Byte) (hc : compile c f = some image)
    (k : Cminor.Cont) (rs : Regset) (eq : Bool) (hbool : rs 3 = I32.zero ∨ rs 3 = I32.one) :
    ∃ rs', runBytes c image ⟨rs,eq⟩ = some rs' ∧
      ∃ m', Stores.SameCaller m m' m ∧ Leaf.steps c.target eff ge (.Callstate (.Internal f)
        [.Vint (rs 3), .Vint (rs 4), .Vint (rs 5)] k m)
        E0 (.Returnstate (.Vint (rs' 3)) (Cminor.call_cont k) m') := by
  unfold compile at hc
  split at hc
  next hs =>
    split at hc
    next a b d x y z hparams hbody =>
      split at hc
      next h =>
        cases hc
        obtain ⟨rfl, rfl, rfl, hxy, hxz, hyz⟩ := h
        let args := [Val.Vint (rs 3), Val.Vint (rs 4), Val.Vint (rs 5)]
        let e := Cminor.set_params args [x,y,z]
        refine ⟨_, runBytes_emit .., ?_⟩
        rw [lower_correct c rs eq hbool]
        apply Leaf.call_target c.target eff ge f args k m _ hs.2.1 hs.2.2
        · rw [hs.1]
          simp only [sig, args, acceptArgs, readValue_int, Option.isSome_some, argType, Bool.true_and]
          rcases hbool with h|h <;> rw [h] <;> rfl
        · intro block m₁ m₂ hf
          have hx := read_int c.target ge block m₁ e x (rs 3) (by
            simp only [e, args, Cminor.set_params, PTree.gss])
          have hy := read_int c.target ge block m₁ e y (rs 4) (by
            simp only [e, args, Cminor.set_params]
            rw [PTree.gso _ _ _ _ (Ne.symm hxy), PTree.gss])
          have hz := read_int c.target ge block m₁ e z (rs 5) (by
            simp only [e, args, Cminor.set_params]
            rw [PTree.gso _ _ _ _ (Ne.symm hxz), PTree.gso _ _ _ _ (Ne.symm hyz), PTree.gss])
          unfold e at hx
          rw [hparams,hbody]
          let s := if !(I32.eq (rs 3) I32.zero) then Cminor.Stmt.Sreturn (some (.Evar y))
            else .Sreturn (some (.Evar z))
          refine .step (s₂ := .State f s k (.Vptr block POfs.zero) e m₁) (t₁ := E0) ?_ ?_ rfl
          · simp only [prepare, hx, bind, Option.bind_some, boolValue]
            exact .silent _
          · unfold s value
            split
            · exact Leaf.returnExpr_target c.target eff ge f _ _ _ _ _ _ _ k rfl hy hf
            · exact Leaf.returnExpr_target c.target eff ge f _ _ _ _ _ _ _ k rfl hz hf
      next => contradiction
    next => contradiction
  next => contradiction

end Select
end LCC.PowerPC
