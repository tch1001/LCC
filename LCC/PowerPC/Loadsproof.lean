/- Refinement of target-indexed loads by big-endian PowerPC instructions. -/
import LCC.PowerPC.Loads

namespace LCC.PowerPC.Loads

open Target.Cminor

private theorem extend_decode (t : Target) (bs : List Memval) :
    extendByte (t.decode_val .Mint8unsigned bs) = t.decode_val .Mint8signed bs := by
  simp only [Target.decode_val]
  cases proj_bytes bs with
  | none => rfl
  | some bytes =>
    simp only [extendByte, I32.sign_ext_zero_ext 8 _ (by decide)]

theorem load_signed_byte {t : Target} (m : Target.Memory t) (a : Target.Value t) :
    (m.loadv .Mint8unsigned a).map extendByte = m.loadv .Mint8signed a := by
  cases a <;> try rfl
  simp only [Target.Memory.loadv, Target.Memory.load, size_chunk, Target.align_chunk,
    align_chunk]
  split <;> try rfl
  split <;> try rfl
  simp only [Option.map_map]
  exact congrArg (fun f => Option.map f _) (funext (extend_decode t))

private theorem write_twice {c : Config} (rs : Regs c) (v w : Target.Value c.target) :
    write (write rs v) w = write rs w := by
  funext r
  simp only [write]
  split <;> rfl

/-- Includes the failure behavior for unaligned, inaccessible or
    out-of-range accesses. -/
theorem runBytes_emit (c : Config) (m : Target.Memory c.target) (rs : Regs c)
    (k : Kind) (d : Int16) :
    runBytes c m (emit k d) rs =
      (m.loadv (chunk k) (effective (rs 3) d)).map (write rs) := by
  unfold runBytes emit
  rw [Encoding.parseWith_emit decode encode _ rfl (fun i _ => decode_encode i)]
  cases k <;> simp only [chunk, lower, Option.bind_some, List.foldlM_cons,
    List.foldlM_nil, exec, load, bind, pure]
  all_goals try simp
  rw [← load_signed_byte]
  cases m.loadv .Mint8unsigned (effective (rs 3) d) with
  | none => rfl
  | some v =>
    change some (write (write rs v) (extendByte v)) = some (write rs (extendByte v))
    rw [write_twice]

/-- Every successful access in the caller is preserved across Cminor's
    allocation of a fresh stack block. -/
theorem loadv_alloc {t : Target} {m m' : Mem} {b : Block} {ch : MemoryChunk}
    {a v : Target.Value t} (halloc : Mem.alloc m 0 0 = (m',b))
    (h : Target.Memory.loadv ⟨m⟩ ch a = some v) :
    Target.Memory.loadv ⟨m'⟩ ch a = some v := by
  cases a <;> simp only [Target.Memory.loadv] at h ⊢ <;> try contradiction
  rename_i block ofs
  split at h
  next hbound =>
    rw [if_pos hbound]
    obtain ⟨halign,bs,hload,hdecode⟩ := Target.Memory.load_iff.mp h
    have hp := Mem.loadbytes_range_perm _ _ _ _ _ hload
    have hb : Mem.valid_block m block :=
      Mem.perm_valid_block m block ofs.toNat .Cur .Readable
        (hp _ ⟨Int.le_refl _, Int.lt_add_of_pos_right _ (size_chunk_pos ch)⟩)
    refine Target.Memory.load_iff.mpr ⟨halign,bs,?_,hdecode⟩
    exact (Mem.loadbytes_alloc_unchanged m 0 0 m' b halloc block _ _ hb).trans hload
  next => contradiction

theorem address_correct (c : Config) (ge : Cminor.genv) (sp : Target.Value c.target)
    (m : Target.Memory c.target) (param : Ident) (e : Cminor.env) (a : Cminor.Expr)
    (block : Block) (ofs : c.target.Ptrofs) (d : Int16)
    (hvar : PTree.get param e = some (Target.Value.ptr (t := c.target) block ofs).toVal)
    (ha : address param a = some d) :
    eval (Genv.find_symbol ge) sp (fun i => (PTree.get i e).bind (readValue c.target))
      m a = some (effective (.ptr block ofs) d) := by
  have hr := (readValue_iff c.target _ (.ptr block ofs)).mpr rfl
  unfold address at ha
  split at ha
  next id =>
    split at ha
    next heq =>
      subst id
      cases ha
      simp only [eval, hvar, Option.bind_some, hr]
      change some (Target.Value.ptr (t := c.target) block ofs) =
        some (.ptr block (ofs + 0))
      simp
    next => contradiction
  next id off =>
    dsimp only at ha
    split at ha
    next h =>
      obtain ⟨rfl,hd⟩ := h
      cases ha
      simp only [eval, hvar, Option.bind_some, hr, eval_constant, bind, eval_binop,
        effective, hd]
    next => contradiction
  next => contradiction

theorem inspect_target (c : Config) (eff : Effects) (ge : Cminor.genv)
    (m : Target.Memory c.target) (f : Cminor.Function) (k : Kind) (d : Int16)
    (cont : Cminor.Cont) (b : Block) (ofs : c.target.Ptrofs) (v : Target.Value c.target)
    (hc : inspect f = some (k,d))
    (hl : m.loadv (chunk k) (effective (.ptr b ofs) d) = some v) :
    ∃ m', Stores.SameCaller m.raw m' m.raw ∧ Leaf.steps c.target eff ge (.Callstate (.Internal f)
      [(Target.Value.ptr (t := c.target) b ofs).toVal] cont m.raw)
      E0 (.Returnstate v.toVal (Cminor.call_cont cont) m') := by
  unfold inspect at hc
  split at hc
  next hs =>
    split at hc
    next param ch a hargs hbody =>
      simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hc
      obtain ⟨kind,hkind,off,haddr,rfl,rfl⟩ := hc
      have hch := chunk_select hkind
      subst ch
      apply Leaf.call_alloc_target c.target eff ge f _ cont m.raw _ hs.2.1 hs.2.2
      · rw [hs.1]
        have hr := (readValue_iff c.target _ (.ptr b ofs)).mpr rfl
        simp only [sig, acceptArgs, hr, Option.isSome_some, Bool.true_and]
        rfl
      · intro frame m₁ m₂ halloc hf
        rw [hs.2.2] at halloc
        have hread := loadv_alloc halloc hl
        apply Leaf.returnExpr_target c.target eff ge f _ _ _ _ _ _ _ cont hbody _ hf
        have hsp : readValue c.target (.Vptr frame POfs.zero) = some (.ptr frame 0) :=
          (readValue_iff ..).mpr rfl
        have he := address_correct c ge (.ptr frame 0) ⟨m₁⟩ param
          (Cminor.set_params [(Target.Value.ptr (t := c.target) b ofs).toVal] f.fn_params)
          a b ofs off (by simp only [hargs, Cminor.set_params, PTree.gss]) haddr
        simp only [evalIn, hsp, eval, he, bind, Option.bind_some, hread]
        rfl
    next => contradiction
  next => contradiction

/-- The bytes return exactly the load result when the read succeeds.
    For all other addresses the generated code also fails the access.
    Successful calls preserve every GPR except the EABI return register. -/
theorem compile_target (c : Config) (eff : Effects) (ge : Cminor.genv)
    (m : Target.Memory c.target) (f : Cminor.Function) (image : List Byte)
    (cont : Cminor.Cont) (rs : Regs c) (b : Block) (ofs : c.target.Ptrofs)
    (hc : compile f = some image) (ha : rs 3 = .ptr b ofs) :
    ∃ k d, inspect f = some (k,d) ∧
      runBytes c m image rs = (m.loadv (chunk k) (effective (rs 3) d)).map (write rs) ∧
      ∀ rs', runBytes c m image rs = some rs' →
        (∀ r, r ≠ 3 → rs' r = rs r) ∧
        ∃ m', Stores.SameCaller m.raw m' m.raw ∧ Leaf.steps c.target eff ge (.Callstate (.Internal f)
          [(rs 3).toVal] cont m.raw) E0
          (.Returnstate (rs' 3).toVal (Cminor.call_cont cont) m') := by
  obtain ⟨⟨k,d⟩,hi,rfl⟩ := Option.map_eq_some_iff.mp hc
  refine ⟨k,d,hi,runBytes_emit c m rs k d, ?_⟩
  intro rs' hr
  rw [runBytes_emit,ha] at hr
  obtain ⟨v,hload,rfl⟩ := Option.map_eq_some_iff.mp hr
  refine ⟨fun r h => if_neg h, ?_⟩
  rw [ha]
  exact inspect_target c eff ge m f k d cont b ofs v hi hload

end LCC.PowerPC.Loads
