/-
  Conditional branches of Asmgen, by shape: one instruction that tests a
  register, or a comparison followed by a branch on the flags.
-/
import LCC.AArch64.ExpandAt
import LCC.AArch64.ExpandShape
import LCC.AArch64.AsmBranchPlan

namespace LCC.AArch64.Expand
open Asm Asmgen Smallstep

inductive BranchShape (c : Condition) (args : List Mreg) (lbl : Label) (k : Code) : Code → Prop where
  | test {i} (d : destination i = some lbl)
      (ev : ∀ rs m b, condition_value rs m c args = some b → taken i rs m = some b) :
      BranchShape c args lbl k (i :: k)
  | flags {ac} (tr : transl_cond c args (.Pbc (cond_for_cond c) lbl :: k) = .ok ac) :
      BranchShape c args lbl k ac

private theorem zero_shape (z : ZeroTest) {a : Mreg} {lbl : Label} {k ac : Code}
    (tr : transl_cond_branch z.cond [a] lbl k = .ok ac) : BranchShape z.cond [a] lbl k ac := by
  obtain ⟨r, hr, rfl⟩ := ZeroTest.ireg tr
  refine .test (by unfold ZeroTest.instr; split <;> rfl) ?_
  intro rs m b ev
  have h := ZeroTest.eval (z := z) (x := rs (preg_of a)) ev (Val.lessdef_same _ _ (congrArg rs hr))
  rcases z with ⟨sz, u, e⟩
  cases e <;> simp only [ZeroTest.instr, if_true, if_false, Bool.false_eq_true, taken] <;>
    simp only [Option.map_eq_some_iff] at h ⊢ <;> obtain ⟨x, hx, rfl⟩ := h
  · exact ⟨x, hx, by cases x <;> rfl⟩
  · rw [hx]; cases x <;> rfl

private theorem bit_eval (sz : Isize) (nz : Bool) (n : Int32) (x : Val) (m : Mem) :
    eval_condition (bit_cond sz nz n) [x] m = (eval_testbit sz x n).map (fun b => b == nz) := by
  cases sz <;> cases nz <;> cases x <;> try rfl
  all_goals simp [bit_cond, eval_condition, eval_testbit, Val.cmp_bool, Val.cmpl_bool,
    Val.and, Val.andl, I32.cmp, I64.cmp] <;> rfl

private theorem bit_shape (sz : Isize) (nz : Bool) (n : Int32) {a : Mreg} {lbl : Label} {k ac : Code}
    (tr : Res.bind (ireg_of a) (fun r => .ok (bit_instr sz nz r n lbl :: k)) = .ok ac) :
    BranchShape (bit_cond sz nz n) [a] lbl k ac := by
  obtain ⟨r, hr, h⟩ := Res.bind_inversion tr
  cases h
  refine .test (by cases nz <;> rfl) ?_
  intro rs m b ev
  change eval_condition (bit_cond sz nz n) [rs (preg_of a)] m = some b at ev
  rw [ireg_of_eq hr, bit_eval, Option.map_eq_some_iff] at ev
  obtain ⟨x, hx, rfl⟩ := ev
  cases nz <;> simp only [bit_instr, if_true, if_false, Bool.false_eq_true, taken, hx] <;>
    cases x <;> rfl

private theorem mask32_eq {n a : Int32} (h : I32.is_power2 n = some a) : n = I32.shl 1 a := by
  rw [← I32.mul_pow2 _ _ _ h, I32.mul_commut]
  exact (I32.mul_one n).symm

private theorem mask64_eq {n : Int64} {a : Int32} (h : I64.is_power2' n = some a) :
    n = I64.shl' 1 a := by
  rw [← I64.mul_pow2' _ _ _ h, I64.mul_commut]
  exact (I64.mul_one n).symm

theorem branch_shape {c : Condition} {args : List Mreg} {lbl : Label} {k ac : Code}
    (tr : transl_cond_branch c args lbl k = .ok ac) : BranchShape c args lbl k ac := by
  have fallback : transl_cond_branch_default c args lbl k = .ok ac →
      BranchShape c args lbl k ac := .flags
  match args with
  | [] => exact fallback tr
  | _ :: _ :: _ => exact fallback tr
  | [a] =>
    cases c with
    | Ccompimm cmp n =>
      by_cases h : n = I32.zero
      · subst n
        cases cmp with
        | Ceq => exact zero_shape ⟨.W, false, true⟩ (a := a) tr
        | Cne => exact zero_shape ⟨.W, false, false⟩ (a := a) tr
        | _ => exact fallback tr
      · apply fallback
        cases cmp <;> first | exact tr | (simp only [transl_cond_branch, if_neg h] at tr; exact tr)
    | Ccompuimm cmp n =>
      by_cases h : n = I32.zero
      · subst n
        cases cmp with
        | Ceq => exact zero_shape ⟨.W, true, true⟩ (a := a) tr
        | Cne => exact zero_shape ⟨.W, true, false⟩ (a := a) tr
        | _ => exact fallback tr
      · apply fallback
        cases cmp <;> first | exact tr | (simp only [transl_cond_branch, if_neg h] at tr; exact tr)
    | Ccomplimm cmp n =>
      by_cases h : n = I64.zero
      · subst n
        cases cmp with
        | Ceq => exact zero_shape ⟨.X, false, true⟩ (a := a) tr
        | Cne => exact zero_shape ⟨.X, false, false⟩ (a := a) tr
        | _ => exact fallback tr
      · apply fallback
        cases cmp <;> first | exact tr | (simp only [transl_cond_branch, if_neg h] at tr; exact tr)
    | Ccompluimm cmp n =>
      by_cases h : n = I64.zero
      · subst n
        cases cmp with
        | Ceq => exact zero_shape ⟨.X, true, true⟩ (a := a) tr
        | Cne => exact zero_shape ⟨.X, true, false⟩ (a := a) tr
        | _ => exact fallback tr
      · apply fallback
        cases cmp <;> first | exact tr | (simp only [transl_cond_branch, if_neg h] at tr; exact tr)
    | Cmaskzero mask =>
      cases h : I32.is_power2 mask with
      | none =>
        simp only [transl_cond_branch, h] at tr
        exact fallback tr
      | some n =>
        simp only [transl_cond_branch, h, Res.bind_def, Res.pure_def] at tr
        rw [mask32_eq h]
        exact bit_shape .W false n (a := a) tr
    | Cmasknotzero mask =>
      cases h : I32.is_power2 mask with
      | none =>
        simp only [transl_cond_branch, h] at tr
        exact fallback tr
      | some n =>
        simp only [transl_cond_branch, h, Res.bind_def, Res.pure_def] at tr
        rw [mask32_eq h]
        exact bit_shape .W true n (a := a) tr
    | Cmasklzero mask =>
      cases h : I64.is_power2' mask with
      | none =>
        simp only [transl_cond_branch, h] at tr
        exact fallback tr
      | some n =>
        simp only [transl_cond_branch, h, Res.bind_def, Res.pure_def] at tr
        rw [mask64_eq h]
        exact bit_shape .X false n (a := a) tr
    | Cmasklnotzero mask =>
      cases h : I64.is_power2' mask with
      | none =>
        simp only [transl_cond_branch, h] at tr
        exact fallback tr
      | some n =>
        simp only [transl_cond_branch, h, Res.bind_def, Res.pure_def] at tr
        rw [mask64_eq h]
        exact bit_shape .X true n (a := a) tr
    | _ => exact fallback tr

/-- A translated conditional branch, comparison included. -/
theorem At.cond [ExternalCalls] {abi : Archi.AbiKind} {rel : Relocation} {ge : Genv} {tf : Function}
    {b : Block} {c : Condition} {args : List Mreg} {k ac jc pre : Code} {lbl : Label} {rs : Regset}
    {m : Mem} {test : Bool}
    (tr : transl_cond_branch c args lbl k = .ok ac)
    (loc : At abi ge tf b rs ac) (al : Expanded.Aligned (rs .SP)) (fl : Flags rs)
    (ev : condition_value rs m c args = some test)
    (go : test = true → tf.fn_code = pre ++ jc ∧ label_pos lbl 0 tf.fn_code = some (list_length_z pre)) :
    ∃ t, Plus (Expanded.Step abi rel) ge (.State rs m) E0 (.State t m) ∧
      At abi ge tf b t (if test then jc else k) ∧ t .SP = rs .SP ∧ Flags t ∧
      ∀ r, t (preg_of r) = rs (preg_of r) := by
  cases branch_shape tr with
  | test d h =>
    obtain ⟨t, run, next, same⟩ := loc.branch (rel := rel) fl d (h rs m test ev) go
    exact ⟨t, run, next, same _ (by simp), fl.keep fun c => same _ (by simp),
      fun r => same _ (preg_not_reserved r).2.2.2.2⟩
  | flags tr =>
    obtain ⟨p, rfl, plain, all⟩ := emits_cond c args _ _ tr
    have tr' := all []
    rw [List.append_nil] at tr'
    obtain ⟨t, m', run, _, next, tsp, fl', _, rfl, kept, val⟩ := loc.replay (rel := rel) (m := m)
      (Q := fun t m' => m' = m ∧ (∀ r, t (preg_of r) = rs (preg_of r)) ∧
        eval_testcond (cond_for_cond c) t = some test) plain al fl (by
        intro rel' ge' _ _ here
        obtain ⟨t, run, done, _, same, kept, val⟩ :=
          (condition_plan rel' ge' m rs tr').steps abi here
        exact ⟨t, m, plus_star _ run, done, same, rfl, kept, val test ev⟩)
    obtain ⟨u, jump, here, same⟩ := next.branch (rel := rel) (m := m') fl' rfl val go
    refine ⟨u, star_plus_trans _ run jump rfl, here, (same _ (by simp)).trans tsp,
      fl'.keep fun c => same _ (by simp), fun r => ?_⟩
    rw [same _ (preg_not_reserved r).2.2.2.2, kept r]

end LCC.AArch64.Expand
