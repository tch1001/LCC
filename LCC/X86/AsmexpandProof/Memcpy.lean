/-
  Local proof for Asmexpand's large copy with operands already in RSI/RDI.
  REP MOVSL's per-element iteration implements a single source memcpy.
-/
import LCC.X86.AsmexpandProof.Frame

namespace LCC.AsmexpandProof.LargeCopy

open Asm Ireg Asmexpand Asmexpandaux

def size (n : Int32) : Int := (↑(4 * n.toNat) : Int)

def instruction (n : Int32) (al : Int) : Instruction :=
  .Pbuiltin (.EF_memcpy (size n) al) [.BA (.IR RDI), .BA (.IR RSI)] .BR_none

def block (n : Int32) : Asm.code := [.Pmovl_ri RCX n, .Prep_movsl]

theorem emitted [InternStringOracle] (s : Emitter) (n : Int32) (al : Int)
    (hn : 8 < n.toNat) :
    (expand_instruction (instruction n al)).run s = .ok
      ((), {s with current_code := (block n).reverse ++ s.current_code}) := by
  have hbig : ¬size n ≤ 32 := by unfold size; omega
  have hmod₄ : ¬size n % 4 ≥ 2 := by unfold size; omega
  have hmod₂ : ¬size n % 2 ≥ 1 := by unfold size; omega
  have hdiv : size n / 4 = I32.unsigned n := by unfold size I32.unsigned; omega
  simp only [instruction, expand_instruction, expand_builtin_memcpy, pure_bind, if_neg hbig,
    expand_builtin_memcpy_big, if_neg hmod₄, if_neg hmod₂, hdiv, I32.repr_unsigned]
  rfl

private theorem rep_preserves {rs rs' : regset} {m m' : Mem}
    (h : repMovsl rs m = .Next rs' m') {r : preg} (hd : data_preg r = true)
    (hc : r ≠ .IR RCX) (hs : r ≠ .IR RSI) (ht : r ≠ .IR RDI) : rs' r = rs r := by
  unfold repMovsl at h
  split at h <;> try contradiction
  unfold stringMove at h
  split at h <;> try contradiction
  cases h
  rw [Asmgenproof.nextinstr_inv1 hd]
  simp [Pregmap.set, hc, hs, ht]

/-- A successful source external-call premise suffices to execute the target
    loads and stores. The target memory after REP is exactly the abstract
    memcpy result, including for equal source and destination. -/
theorem execute {n : Int32} {al : Int} (tge : genv) (tf : Asm.Function)
    {rs : regset} {m m' : Mem} {sb db : Block} {so d : Ptrofs}
    {ge : Senv.T} {v : Val} (hn : 8 < n.toNat)
    (hsrc : rs (.IR RSI) = .Vptr sb so)
    (hdst : rs (.IR RDI) = .Vptr db d)
    (hs : POfs.unsigned so + size n ≤ I64.max_unsigned)
    (hd : POfs.unsigned d + size n ≤ I64.max_unsigned)
    (h : ExtcallMemcpySem (size n) al ge [.Vptr db d, .Vptr sb so] m E0 v m') :
    ∃ rs', Straight tge tf (block n) rs m rs' m' ∧
      rs' (.IR RCX) = .Vint I32.zero ∧
      rs' (.IR RSI) = .Vptr sb (POfs.add so (POfs.repr (size n))) ∧
      rs' (.IR RDI) = .Vptr db (POfs.add d (POfs.repr (size n))) ∧
      ∀ r, data_preg r = true → r ≠ .IR RCX → r ≠ .IR RSI → r ≠ .IR RDI →
        rs' r = rs r := by
  let tmp := nextinstr_nf (Pregmap.set (.IR RCX) (.Vint n) rs)
  have hc : tmp (.IR RCX) = .Vint n := rfl
  have h₁ : tmp (.IR RSI) = .Vptr sb so := hsrc
  have h₂ : tmp (.IR RDI) = .Vptr db d := hdst
  obtain ⟨rs', he⟩ := repMovsl_copy hc h₁ h₂ (by omega) hs hd h
  obtain ⟨hz, h₃, h₄, hp⟩ := repMovsl_effect hc h₁ h₂ he
  refine ⟨rs', .cons (i := .Pmovl_ri RCX n) (r := tmp) (t := m) rfl rfl
    (.one (i := .Prep_movsl) he hp), hz, h₃, h₄, ?_⟩
  intro r hr hcx hsi hdi
  rw [rep_preserves he hr hcx hsi hdi]
  unfold tmp
  rw [Asmgenproof.nextinstr_nf_inv1 hr]
  exact Pregmap.gso _ _ _ _ hcx

/-- A local simulation at equal input memory and data registers. The source
    may forget the copy temporaries, so target results are more defined. -/
theorem simulation [ExternalCalls] {n : Int32} {al : Int}
    {ge : genv} {f : Asm.Function} {b : Block} {pc : Ptrofs}
    (tge : genv) (tf : Asm.Function) {rs trs : regset} {m m' : Mem}
    {sb db : Block} {so d : Ptrofs} {v : Val}
    (hpc : rs .PC = .Vptr b pc) (hf : Genv.find_funct_ptr ge b = some (.Internal f))
    (hi : find_instr (POfs.unsigned pc) f.fn_code = some (instruction n al))
    (ha : ∀ r, data_preg r = true → rs r = trs r)
    (hn : 8 < n.toNat) (hsrc : rs (.IR RSI) = .Vptr sb so)
    (hdst : rs (.IR RDI) = .Vptr db d)
    (hs : POfs.unsigned so + size n ≤ I64.max_unsigned)
    (hd : POfs.unsigned d + size n ≤ I64.max_unsigned)
    (h : ExtcallMemcpySem (size n) al (Genv.to_senv ge) [.Vptr db d, .Vptr sb so] m E0 v m') :
    ∃ rs' trs', Asm.Step ge (.State rs m) E0 (.State rs' m') ∧
      Straight tge tf (block n) trs m trs' m' ∧
      ∀ r, data_preg r = true → Val.lessdef (rs' r) (trs' r) := by
  have hsi := (ha (.IR RSI) rfl).symm.trans hsrc
  have hdi := (ha (.IR RDI) rfl).symm.trans hdst
  obtain ⟨trs', ht, _, _, _, ho⟩ := execute tge tf hn hsi hdi hs hd h
  let rs' := nextinstr_nf (undef_regs [.IR RCX, .IR RSI, .IR RDI] rs)
  refine ⟨rs', trs', ?_, ht, ?_⟩
  · refine .exec_step_builtin b pc f (.EF_memcpy (size n) al)
      [.BA (.IR RDI), .BA (.IR RSI)] .BR_none rs m [.Vptr db d, .Vptr sb so]
      E0 v rs' m' hpc hf hi ?_ h ?_
    · rw [← hdst, ← hsrc]
      exact .cons (.eval_BA _) (.cons (.eval_BA _) .nil)
    · have hbig : ¬size n ≤ 32 := by unfold size; omega
      simp only [destroyed_by_builtin, if_neg hbig]
      rfl
  · intro r hr
    by_cases hc : r = .IR RCX
    · subst r; exact .lessdef_undef _
    by_cases hs' : r = .IR RSI
    · subst r; exact .lessdef_undef _
    by_cases hd' : r = .IR RDI
    · subst r; exact .lessdef_undef _
    apply Val.lessdef_same
    unfold rs'
    rw [Asmgenproof.nextinstr_nf_inv1 hr, ho r hr hc hs' hd']
    simp [undef_regs, Pregmap.set, hc, hs', hd', ha r hr]

end LCC.AsmexpandProof.LargeCopy
