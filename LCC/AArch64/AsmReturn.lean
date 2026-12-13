/-
  Static return addresses of every Mach call. The Stacking pass needs
  this property before an execution or a translation result is available.
-/
import LCC.AArch64.AsmLabels

namespace LCC.AArch64.Asmgen
open Asm

/-- Every accepted instruction emits a prefix before its continuation.
    For a non-label we use lookup in the continuation itself as the
    final action, so the continuation need not contain any label. -/
theorem transl_instr_tail {syms : Symbols} {f : Mach.Function} {i : Mach.Instruction}
    {before : Bool} {k ac : Code} (hi : transl_instr syms f i before k = .ok ac) :
    k <:+ ac := by
  by_cases h : i = .Mlabel .xH
  · subst i
    change Res.ok (.Plabel .xH :: k) = .ok ac at hi
    cases hi
    exact ⟨[.Plabel .xH], rfl⟩
  · have same : TargetLabel .xH k k (fun pos => label_pos .xH pos k) :=
      ⟨[], rfl, by intro pos; simp [list_length_z]⟩
    obtain ⟨pre, eq, _⟩ := same.instr hi h
    exact ⟨pre, eq.symm⟩

theorem transl_code_tail {syms : Symbols} {f : Mach.Function} {tail c : Mach.code}
    {before : Bool} {ac : Code} (h : tail <:+ c) (tr : transl_code syms f c before = .ok ac) :
    ∃ p k, transl_code syms f tail p = .ok k ∧ k <:+ ac := by
  obtain ⟨pre, rfl⟩ := h
  induction pre generalizing before ac with
  | nil => exact ⟨_, _, tr, ⟨[], rfl⟩⟩
  | cons i pre ih =>
    obtain ⟨k, hk, hi⟩ := transl_cons_inv tr
    obtain ⟨p, t, ht, sub⟩ := ih hk
    exact ⟨p, t, ht, sub.trans (transl_instr_tail hi)⟩

/-- AArch64 Asmgenproof.return_address_exists, for direct and indirect
    calls. If translation succeeds, the bounded function size makes the
    exact prefix length representable. The relation is vacuous if
    function translation fails. -/
theorem return_address_exists (syms : Symbols) {f : Mach.Function} {sg : Signature}
    {ros : Sum Mreg Ident} {c : Mach.code} (htail : .Mcall sg ros :: c <:+ f.fn_code) :
    ∃ ra, return_address_offset syms f c ra := by
  cases htf : transf_function syms f with
  | error err =>
    refine ⟨0, ?_⟩
    intro tf tc hf
    rw [htf] at hf
    contradiction
  | ok tf =>
    obtain ⟨ac, tr, _, shape, bound⟩ := transf_function_inv htf
    obtain ⟨_, tc, hc, sub⟩ := transl_code_tail htail tr
    obtain ⟨k, hk, hi⟩ := transl_cons_inv hc
    change transl_code syms f c false = .ok k at hk
    obtain ⟨body, eq⟩ := (transl_instr_tail hi).trans sub
    let pre := Instruction.Pallocframe f.fn_stacksize f.fn_link_ofs f.fn_retaddr_ofs ::
      Instruction.Pcfi_rel_offset (POfs.to_int f.fn_retaddr_ofs) :: body
    have suffix : tf.fn_code = pre ++ k := by rw [shape, ← eq]; rfl
    have nonneg : 0 ≤ list_length_z pre := by simp [list_length_z]
    have upper : list_length_z pre ≤ POfs.max_unsigned := by
      rw [suffix] at bound
      simp only [list_length_z, List.length_append, Int.natCast_add] at bound ⊢
      omega
    refine ⟨POfs.repr (list_length_z pre), ?_⟩
    intro tf' tc' htf' htc'
    rw [htf] at htf'
    cases htf'
    rw [hk] at htc'
    cases htc'
    exact ⟨pre, suffix, I64.unsigned_repr _ nonneg upper⟩

end LCC.AArch64.Asmgen
