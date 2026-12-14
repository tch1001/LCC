/- Optimized zero and single-bit tests and the general comparison + branch path. -/
import LCC.AArch64.AsmSelect

namespace LCC.AArch64.Asmgen
open Asm Smallstep

/-- Signed and unsigned zero tests for either integer width. -/
structure ZeroTest where
  size : Isize
  unsigned : Bool
  eq : Bool

def ZeroTest.cond (z : ZeroTest) : Condition :=
  let cmp := if z.eq then Comparison.Ceq else .Cne
  match z.size, z.unsigned with
  | .W, false => .Ccompimm cmp I32.zero
  | .W, true => .Ccompuimm cmp I32.zero
  | .X, false => .Ccomplimm cmp I64.zero
  | .X, true => .Ccompluimm cmp I64.zero

def ZeroTest.instr (z : ZeroTest) (r : Ireg) (lbl : Label) : Instruction :=
  if z.eq then .Pcbz z.size r lbl else .Pcbnz z.size r lbl

theorem ZeroTest.transl (z : ZeroTest) (a : Mreg) (lbl : Label) (k : Code) :
    transl_cond_branch z.cond [a] lbl k = (do return z.instr (← ireg_of a) lbl :: k) := by
  rcases z with ⟨sz, u, e⟩
  cases sz <;> cases u <;> cases e <;> rfl

theorem ZeroTest.ireg {z : ZeroTest} {a : Mreg} {lbl : Label} {k c : Code}
    (h : transl_cond_branch z.cond [a] lbl k = .ok c) :
    ∃ r, preg_of a = .IR r ∧ c = z.instr r lbl :: k := by
  rw [z.transl] at h
  cases ha : ireg_of a <;> simp only [ha, Res.bind_def, Res.pure_def, Res.bind] at h
  · cases h
    exact ⟨_, ireg_of_eq ha, rfl⟩
  · contradiction

theorem ZeroTest.eval {z : ZeroTest} {x x' : Val} {m : Mem} {target : Bool}
    (h : eval_condition z.cond [x] m = some target) (le : Val.lessdef x x') :
    (eval_testzero z.size x' m).map (fun b => b == z.eq) = some target := by
  rcases z with ⟨sz, u, e⟩
  cases le with
  | lessdef_undef =>
    cases sz <;> cases u <;> cases e <;> contradiction
  | lessdef_refl =>
    cases sz <;> cases u <;> cases e <;> cases x <;> try contradiction
    all_goals
      simp only [cond, eval_condition, eval_testzero, Val.cmp_bool, Val.cmpu_bool,
        Val.cmpl_bool, Val.cmplu_bool, LCC.Archi.ptr64, Bool.not_true, Bool.false_eq_true,
        if_false, if_true, I32.cmp, I32.cmpu, I64.cmp, I64.cmpu, Val.cmp_different_blocks,
        Option.map_some] at h ⊢
    all_goals first
      | rw [show ∀ v : Bool, (v == true) = v from by decide]; exact h
      | rw [show ∀ v : Bool, (v == false) = !v from by decide]; exact h
      | split at h <;> simp_all <;> rfl

theorem ZeroTest.extends_eval {z : ZeroTest} {x : Val} {m tm : Mem} {target : Bool}
    (ext : Mem.«extends» m tm) (h : eval_condition z.cond [x] m = some target) :
    eval_condition z.cond [x] tm = some target := by
  have mono : ∀ b ofs, Mem.valid_pointer m b ofs = true → Mem.valid_pointer tm b ofs = true :=
    fun _ _ hp => Mem.valid_pointer_extends ext hp
  rcases z with ⟨sz, u, e⟩
  cases sz <;> cases u <;> cases e <;> try exact h
  all_goals
    simp only [cond, eval_condition, if_true, if_false, Bool.false_eq_true] at h ⊢
    first
      | exact Val.cmpu_bool_lessdef _ _ _ _ _ _ _ _ mono (.lessdef_refl _) (.lessdef_refl _) h
      | exact Val.cmplu_bool_lessdef _ _ _ _ _ _ _ _ mono (.lessdef_refl _) (.lessdef_refl _) h

theorem ZeroTest.execute {z : ZeroTest} {x : Val} {r : Ireg} {rs : Regset}
    {m : Mem} {target : Bool} (h : eval_condition z.cond [x] m = some target)
    (le : Val.lessdef x (rs (.IR r))) (lbl : Label)
    (rel : Relocation) (ge : Asm.Genv) (tf : Asm.Function) :
    exec_instr rel ge tf (z.instr r lbl) rs m =
      if target then goto_label tf lbl rs m else .Next (nextinstr rs) m := by
  have eval := z.eval h le
  have hbranch : exec_instr rel ge tf (z.instr r lbl) rs m =
      branch tf lbl rs m z.eq (eval_testzero z.size (rs (.IR r)) m) := by
    rcases z with ⟨sz, u, e⟩
    cases e <;> rfl
  rw [hbranch]
  unfold branch
  cases ht : eval_testzero z.size (rs (.IR r)) m <;> simp only [ht, Option.map] at eval
  · contradiction
  · cases eval
    simp

inductive BranchPlan (rel : Relocation) (ge : Asm.Genv) (m : Mem) (lbl : Label)
    (v : Option Bool) (k : Code) (rs : Regset) : Code → Prop where
  | direct {i} (plain : ∀ l, i ≠ .Plabel l)
      (exec : ∀ b, v = some b → ∀ f, exec_instr rel ge f i rs m =
        if b then goto_label f lbl rs m else .Next (nextinstr rs) m) :
      BranchPlan rel ge m lbl v k rs (i :: k)
  | tested {cc ac} (plan : CondPlan rel ge m cc v (.Pbc cc lbl :: k) ac rs) :
      BranchPlan rel ge m lbl v k rs ac

theorem BranchPlan.prepare [ExternalCalls] (abi : Archi.AbiKind)
    {rel : Relocation} {ge : Asm.Genv} {m : Mem} {lbl : Label} {b : Bool}
    {k ac : Code} {rs : Regset} (plan : BranchPlan rel ge m lbl (some b) k rs ac)
    (loc : Located ge rs ac) :
    ∃ t i, Star (Step abi rel) ge (.State rs m) E0 (.State t m) ∧ Located ge t (i :: k) ∧
      t .SP = rs .SP ∧ SameBlock rs t ∧ (∀ r, t (preg_of r) = rs (preg_of r)) ∧
      ∀ f, exec_instr rel ge f i t m =
        if b then goto_label f lbl t m else .Next (nextinstr t) m := by
  cases plan with
  | direct _ exec => exact ⟨_, _, .refl _, loc, rfl, (fun _ h => h), (fun _ => rfl), exec b rfl⟩
  | @tested cc ac plan =>
    obtain ⟨t, run, ready, tsp, same, kept, test⟩ := plan.steps abi loc
    refine ⟨t, _, plus_star _ run, ready, tsp, same, kept, ?_⟩
    intro f
    change branch f lbl t m true (eval_testcond cc t) = _
    rw [test b rfl]
    rfl

theorem zero_plan (rel : Relocation) (ge : Asm.Genv) (m : Mem) (rs : Regset)
    (z : ZeroTest) {a : Mreg} {lbl : Label} {k ac : Code}
    (tr : transl_cond_branch z.cond [a] lbl k = .ok ac) :
    BranchPlan rel ge m lbl (condition_value rs m z.cond [a]) k rs ac := by
  obtain ⟨r, hr, rfl⟩ := ZeroTest.ireg tr
  refine .direct (by unfold ZeroTest.instr; split <;> simp) ?_
  intro b ev f
  exact ZeroTest.execute (z := z) (x := rs (preg_of a)) ev (Val.lessdef_same _ _ (congrArg rs hr))
    lbl rel ge f

def bit_cond (sz : Isize) (nz : Bool) (n : Int32) : Condition :=
  match sz, nz with
  | .W, false => .Cmaskzero (I32.shl 1 n)
  | .W, true => .Cmasknotzero (I32.shl 1 n)
  | .X, false => .Cmasklzero (I64.shl' 1 n)
  | .X, true => .Cmasklnotzero (I64.shl' 1 n)

def bit_instr (sz : Isize) (nz : Bool) (r : Ireg) (n : Int32) (lbl : Label) : Instruction :=
  if nz then .Ptbnz sz r n lbl else .Ptbz sz r n lbl

private theorem bit_eval (sz : Isize) (nz : Bool) (n : Int32) (x : Val) (m : Mem) :
    eval_condition (bit_cond sz nz n) [x] m = (eval_testbit sz x n).map (fun b => b == nz) := by
  cases sz <;> cases nz <;> cases x <;> try rfl
  all_goals simp [bit_cond, eval_condition, eval_testbit, Val.cmp_bool, Val.cmpl_bool,
    Val.and, Val.andl, I32.cmp, I64.cmp] <;> rfl

theorem bit_plan (rel : Relocation) (ge : Asm.Genv) (m : Mem) (rs : Regset)
    (sz : Isize) (nz : Bool) (n : Int32) {a : Mreg} {lbl : Label} {k ac : Code}
    (tr : Res.bind (ireg_of a) (fun r => .ok (bit_instr sz nz r n lbl :: k)) = .ok ac) :
    BranchPlan rel ge m lbl (condition_value rs m (bit_cond sz nz n) [a]) k rs ac := by
  obtain ⟨r, hr, h⟩ := Res.bind_inversion tr
  cases h
  refine .direct (by cases nz <;> simp [bit_instr]) ?_
  intro b ev f
  change eval_condition (bit_cond sz nz n) [rs (preg_of a)] m = some b at ev
  rw [ireg_of_eq hr, bit_eval] at ev
  have fire : exec_instr rel ge f (bit_instr sz nz r n lbl) rs m =
      branch f lbl rs m nz (eval_testbit sz (rs (.IR r)) n) := by cases nz <;> rfl
  rw [fire]
  unfold branch
  cases test : eval_testbit sz (rs (.IR r)) n <;> simp only [test, Option.map] at ev
  · contradiction
  · cases ev; simp

private theorem mask32_eq {n a : Int32} (h : I32.is_power2 n = some a) : n = I32.shl 1 a := by
  rw [← I32.mul_pow2 _ _ _ h, I32.mul_commut]
  exact (I32.mul_one n).symm

private theorem mask64_eq {n : Int64} {a : Int32} (h : I64.is_power2' n = some a) :
    n = I64.shl' 1 a := by
  rw [← I64.mul_pow2' _ _ _ h, I64.mul_commut]
  exact (I64.mul_one n).symm


theorem branch_plan (rel : Relocation) (ge : Asm.Genv) (m : Mem) (rs : Regset)
    {c : Condition} {args : List Mreg} {lbl : Label} {k ac : Code}
    (tr : transl_cond_branch c args lbl k = .ok ac) :
    BranchPlan rel ge m lbl (condition_value rs m c args) k rs ac := by
  have fallback : transl_cond_branch_default c args lbl k = .ok ac →
      BranchPlan rel ge m lbl (condition_value rs m c args) k rs ac :=
    fun h => .tested (condition_plan rel ge m rs h)
  match args with
  | [] => exact fallback tr
  | _ :: _ :: _ => exact fallback tr
  | [a] =>
    cases c with
    | Ccompimm cmp n =>
      by_cases h : n = I32.zero
      · subst n
        cases cmp with
        | Ceq => exact zero_plan rel ge m rs ⟨.W, false, true⟩ (a := a) tr
        | Cne => exact zero_plan rel ge m rs ⟨.W, false, false⟩ (a := a) tr
        | _ => exact fallback tr
      · apply fallback
        cases cmp <;> first | exact tr | (simp only [transl_cond_branch, if_neg h] at tr; exact tr)
    | Ccompuimm cmp n =>
      by_cases h : n = I32.zero
      · subst n
        cases cmp with
        | Ceq => exact zero_plan rel ge m rs ⟨.W, true, true⟩ (a := a) tr
        | Cne => exact zero_plan rel ge m rs ⟨.W, true, false⟩ (a := a) tr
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
        exact bit_plan rel ge m rs .W false n (a := a) tr
    | Cmasknotzero mask =>
      cases h : I32.is_power2 mask with
      | none =>
        simp only [transl_cond_branch, h] at tr
        exact fallback tr
      | some n =>
        simp only [transl_cond_branch, h, Res.bind_def, Res.pure_def] at tr
        rw [mask32_eq h]
        exact bit_plan rel ge m rs .W true n (a := a) tr
    | Ccomplimm cmp n =>
      by_cases h : n = I64.zero
      · subst n
        cases cmp with
        | Ceq => exact zero_plan rel ge m rs ⟨.X, false, true⟩ (a := a) tr
        | Cne => exact zero_plan rel ge m rs ⟨.X, false, false⟩ (a := a) tr
        | _ => exact fallback tr
      · apply fallback
        cases cmp <;> first | exact tr | (simp only [transl_cond_branch, if_neg h] at tr; exact tr)
    | Ccompluimm cmp n =>
      by_cases h : n = I64.zero
      · subst n
        cases cmp with
        | Ceq => exact zero_plan rel ge m rs ⟨.X, true, true⟩ (a := a) tr
        | Cne => exact zero_plan rel ge m rs ⟨.X, true, false⟩ (a := a) tr
        | _ => exact fallback tr
      · apply fallback
        cases cmp <;> first | exact tr | (simp only [transl_cond_branch, if_neg h] at tr; exact tr)
    | Cmasklzero mask =>
      cases h : I64.is_power2' mask with
      | none =>
        simp only [transl_cond_branch, h] at tr
        exact fallback tr
      | some n =>
        simp only [transl_cond_branch, h, Res.bind_def, Res.pure_def] at tr
        rw [mask64_eq h]
        exact bit_plan rel ge m rs .X false n (a := a) tr
    | Cmasklnotzero mask =>
      cases h : I64.is_power2' mask with
      | none =>
        simp only [transl_cond_branch, h] at tr
        exact fallback tr
      | some n =>
        simp only [transl_cond_branch, h, Res.bind_def, Res.pure_def] at tr
        rw [mask64_eq h]
        exact bit_plan rel ge m rs .X true n (a := a) tr
    | _ => exact fallback tr

end LCC.AArch64.Asmgen
