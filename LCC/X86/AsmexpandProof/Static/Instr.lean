/-
  Branches of the expanded program, and calls of external functions.
-/
import LCC.X86.AsmexpandProof.Static.Entry
import LCC.X86.Asmgenproof1

namespace LCC.AsmexpandProof.Static
open Asm Asmgen Asmgenproof Smallstep Ireg

attribute [local instance] origin

variable {F : Open.Meaning} {H : Raw.Marks} {ge : genv} {xf : Asm.Function} {fb : Block} {rs : regset} {k c c' : code}
    {m : Mem} {l : label}

theorem nextinstr_other (rs : regset) (r : preg) (hr : data_preg r = true) : nextinstr rs r = rs r := nextinstr_inv1 hr

/-- One jump instruction. -/
theorem At.jump {i : Instruction} (loc : At H ge xf fb rs (i :: k)) (one : Static.group i = [i])
    (code : Image H fb xf c) (find : find_label l c = some c')
    (fire : exec ge xf i rs m = goto_label xf l rs m) :
    ∃ t, Plus (Raw.Step F H) ge (.State rs m) E0 (.State t m) ∧ At H ge xf fb t c' ∧ ∀ r, data_preg r = true → t r = rs r := by
  obtain ⟨t, go, next, other⟩ := loc.goto (m := m) code find
  exact ⟨t, plus_one _ (loc.step one (fire.trans go)), next, fun r hr => other r (data_diff hr rfl)⟩

/-- One jump instruction that does not jump. -/
theorem At.skip {i : Instruction} (loc : At H ge xf fb rs (i :: k)) (one : Static.group i = [i])
    (fire : exec ge xf i rs m = .Next (nextinstr rs) m) :
    Plus (Raw.Step F H) ge (.State rs m) E0 (.State (nextinstr rs) m) ∧ At H ge xf fb (nextinstr rs) k :=
  loc.group (by rw [one]; exact .one fire rfl) (by rw [marks_one one, one]; rfl)

theorem exec_jcc (cc : testcond) (rs : regset) : exec ge xf (.Pjcc cc l) rs m =
    match eval_testcond cc rs with
    | some true => goto_label xf l rs m
    | some false => .Next (nextinstr rs) m
    | none => .Stuck := rfl

theorem exec_jcc2 (c₁ c₂ : testcond) (rs : regset) : exec ge xf (.Pjcc2 c₁ c₂ l) rs m =
    match eval_testcond c₁ rs, eval_testcond c₂ rs with
    | some true, some true => goto_label xf l rs m
    | some _, some _ => .Next (nextinstr rs) m
    | _, _ => .Stuck := rfl

/-- The condition holds. -/
theorem At.branch {xc : extcond} (loc : At H ge xf fb rs (mk_jcc xc l k)) (h : eval_extcond xc rs = some true)
    (code : Image H fb xf c) (find : find_label l c = some c') :
    ∃ t, Plus (Raw.Step F H) ge (.State rs m) E0 (.State t m) ∧ At H ge xf fb t c' ∧ ∀ r, data_preg r = true → t r = rs r := by
  cases xc with
  | Cond_base cc => exact loc.jump rfl code find (by rw [exec_jcc, show eval_testcond cc rs = some true from h])
  | Cond_and c₁ c₂ =>
    simp only [eval_extcond] at h
    refine loc.jump rfl code find ?_
    rw [exec_jcc2]
    cases h₁ : eval_testcond c₁ rs <;> cases h₂ : eval_testcond c₂ rs <;> simp_all
  | Cond_or c₁ c₂ =>
    simp only [eval_extcond] at h
    cases h₁ : eval_testcond c₁ rs with
    | none => simp [h₁] at h
    | some b₁ =>
      cases h₂ : eval_testcond c₂ rs with
      | none => simp [h₁, h₂] at h
      | some b₂ =>
        cases b₁ with
        | true => exact loc.jump rfl code find (by rw [exec_jcc, h₁])
        | false =>
          obtain rfl : b₂ = true := by simpa [h₁, h₂] using h
          obtain ⟨s₁, loc₁⟩ := loc.skip (F := F) (m := m) rfl (by rw [exec_jcc, h₁])
          obtain ⟨t, s₂, loc₂, other⟩ := loc₁.jump (F := F) (m := m) rfl code find
            (by rw [exec_jcc, eval_testcond_nextinstr, h₂])
          exact ⟨t, plus_trans _ s₁ s₂ rfl, loc₂, fun r hr => (other r hr).trans (nextinstr_other _ _ hr)⟩

/-- The condition does not hold. -/
theorem At.pass {xc : extcond} (loc : At H ge xf fb rs (mk_jcc xc l k)) (h : eval_extcond xc rs = some false) :
    ∃ t, Plus (Raw.Step F H) ge (.State rs m) E0 (.State t m) ∧ At H ge xf fb t k ∧ ∀ r, data_preg r = true → t r = rs r := by
  cases xc with
  | Cond_base cc =>
    obtain ⟨s, loc'⟩ := loc.skip (F := F) (m := m) rfl (by rw [exec_jcc, show eval_testcond cc rs = some false from h])
    exact ⟨_, s, loc', nextinstr_other _⟩
  | Cond_and c₁ c₂ =>
    simp only [eval_extcond] at h
    obtain ⟨s, loc'⟩ := loc.skip (F := F) (m := m) rfl (by
      rw [exec_jcc2]
      cases h₁ : eval_testcond c₁ rs <;> cases h₂ : eval_testcond c₂ rs <;> simp_all)
    exact ⟨_, s, loc', nextinstr_other _⟩
  | Cond_or c₁ c₂ =>
    simp only [eval_extcond] at h
    cases h₁ : eval_testcond c₁ rs with
    | none => simp [h₁] at h
    | some b₁ =>
      cases h₂ : eval_testcond c₂ rs with
      | none => simp [h₁, h₂] at h
      | some b₂ =>
        obtain ⟨rfl, rfl⟩ : b₁ = false ∧ b₂ = false := by simpa [h₁, h₂] using h
        obtain ⟨s₁, loc₁⟩ := loc.skip (F := F) (m := m) rfl (by rw [exec_jcc, h₁])
        obtain ⟨s₂, loc₂⟩ := loc₁.skip (F := F) (m := m) rfl (by rw [exec_jcc, eval_testcond_nextinstr, h₂])
        exact ⟨_, plus_trans _ s₁ s₂ rfl, loc₂,
          fun r hr => (nextinstr_other _ _ hr).trans (nextinstr_other _ _ hr)⟩

/-- A jump through a table. -/
theorem At.table {r : ireg} {tbl : List label} {n : Int32} (loc : At H ge xf fb rs (.Pjmptbl r tbl :: k))
    (hr : rs (.IR r) = .Vint n) (nth : list_nth_z tbl (I32.unsigned n) = some l)
    (code : Image H fb xf c) (find : find_label l c = some c') :
    ∃ t, Plus (Raw.Step F H) ge (.State rs m) E0 (.State t m) ∧ At H ge xf fb t c' ∧
      ∀ r, data_preg r = true → r ≠ .IR RAX → r ≠ .IR RDX → t r = rs r := by
  let u := Pregmap.set (.IR RDX) .Vundef (Pregmap.set (.IR RAX) .Vundef rs)
  have loc' : At H ge xf fb u (.Pjmptbl r tbl :: k) := loc.congr rfl
  obtain ⟨t, go, next, other⟩ := loc'.goto (m := m) code find
  refine ⟨t, plus_one _ (loc.step rfl ?_), next, fun q hq ha hd => ?_⟩
  · change (match rs (.IR r) with
      | .Vint i => match list_nth_z tbl (I32.unsigned i) with
        | none => Outcome.Stuck
        | some l => goto_label xf l u m
      | _ => Outcome.Stuck) = _
    rw [hr]
    dsimp only
    rw [nth]
    exact go
  · rw [other q (data_diff hq rfl)]
    exact (Pregmap.gso _ _ _ _ hd).trans (Pregmap.gso _ _ _ _ ha)

end LCC.AsmexpandProof.Static
