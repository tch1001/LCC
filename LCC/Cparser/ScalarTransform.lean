/-
  Checked preservation of whole units for ScalarSemantics. The check
  compares the normal forms of corresponding functions. It is a static
  test on syntax and evaluates neither unit. Budgets stay equal.
-/
import LCC.Cparser.ScalarSame

namespace LCC.Cparser.CSemantics.Scalars
open Calls (Funs functions)

/-- Parameters agree in number, stamps and types. -/
def sameParams : List (C.ident × C.typ) → List (C.ident × C.typ) → Bool
  | [], [] => true
  | (i, t) :: ps, (j, u) :: qs => i.stamp == j.stamp && sameType t u && sameParams ps qs
  | _, _ => false

/-- `g` is `f` after hoisting, up to names, nesting and the grouping of
    switch cases. The body of `g` has no block. -/
def validateFun (f g : C.fundef) : Bool :=
  header g && sameType f.fd_ret g.fd_ret && sameParams f.fd_params g.fd_params &&
    plain g.fd_body && sameList (flat f.fd_body) (flat g.fd_body)

def validateFuns : Funs → Funs → Bool
  | [], [] => true
  | (i, f) :: E, (j, g) :: E' => i == j && validateFun f g && validateFuns E E'
  | _, _ => false

/-- Both units have the same functions in the same order. -/
def validate (p q : C.program) : Bool :=
  validateFuns (functions p) (functions q) &&
    match mains p, mains q with
    | some [f], some [g] => validateFun f g
    | _, _ => false

theorem sameParams_bind : ∀ {ps qs}, sameParams ps qs → ∀ vs, bindParams ps vs = bindParams qs vs
  | [], [], _, _ => rfl
  | (i, t) :: ps, (j, u) :: qs, h, vs => by
      simp only [sameParams, Bool.and_eq_true, beq_iff_eq] at h
      cases vs with
      | nil => rfl
      | cons v vs => simp only [bindParams, h.1.1, sameParams_bind h.2 vs]
  | [], _ :: _, h, _ | _ :: _, [], h, _ => by simp [sameParams] at h

variable {φ ψ : Oracle} {n m : Nat}

theorem function_sim (hφ : φ.Le ψ) (hm : n ≤ m) {f g : C.fundef} (hc : validateFun f g)
    {vs : List Val} {v : Val} (h : runFun φ n f vs = some v) : runFun ψ m g vs = some v := by
  simp only [validateFun, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨hh, hr⟩, hp⟩, hb⟩, hs⟩ := hc
  have hs := sameList_alike hs
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ρ, h₂, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨o, h₃, h⟩ := Option.bind_eq_some_iff.mp h
  rw [sameParams_bind hp vs] at h₂
  rw [sameType_eq hr] at h h₃
  obtain ⟨o', h₄, ho⟩ := run_flat hφ hm f.fd_body ρ ρ (.refl ρ) o h₃
  rw [hs.run, flat_run _ hb] at h₄
  have hj : ∀ l ρ σ, Store.Le ρ σ → Fits (Flow.Rel Store.Le)
      (resume φ g.fd_ret n (.label l) ρ f.fd_body)
      (resume ψ g.fd_ret m (.label l) σ g.fd_body) := by
    intro l ρ σ hl o ho
    have ht := resume_holds ho
    obtain ⟨o', h', hr⟩ := resume_flat hφ hm f.fd_body (.label l) ht ρ σ hl o ho
    rw [← flat_holds, hs.holds, flat_holds] at ht
    rw [hs.resume, flat_resume _ hb _ ht] at h'
    exact ⟨o', h', hr⟩
  exact Option.bind_eq_some_iff.mpr ⟨(), by simp [guard, hh],
    Option.bind_eq_some_iff.mpr ⟨ρ, h₂, Option.bind_eq_some_iff.mpr ⟨o', h₄,
      finish_fits _ _ hj hm ho h⟩⟩⟩

theorem lookup_sim {E E' : Funs} (hc : validateFuns E E') {i : Nat} {f : C.fundef}
    (h : E.lookup i = some f) : ∃ g, E'.lookup i = some g ∧ validateFun f g := by
  fun_induction validateFuns E E' with
  | case1 => contradiction
  | case2 j a E k b E' ih =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨rfl, hx⟩, hs⟩ := hc
    rw [List.lookup_cons] at h ⊢
    cases he : i == j <;> simp only [he] at h ⊢
    · exact ih hs h
    · cases h; exact ⟨b, rfl, hx⟩
  | case3 => contradiction

/-- Every call that returns before the passes returns the same value after
    them, recursion included. -/
theorem call_sim {E E' : Funs} (hc : validateFuns E E') (n : Nat) :
    (call E n).Le (call E' n) := by
  induction n with
  | zero => intro _ _ _ h; cases h
  | succ n ih =>
    intro i vs v h
    rw [call_succ] at h ⊢
    obtain ⟨f, hf, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨g, hg, hx⟩ := lookup_sim hc hf
    exact Option.bind_eq_some_iff.mpr ⟨g, hg, function_sim ih (Nat.le_refl n) hx h⟩

theorem validateFuns_plain {E E' : Funs} (hc : validateFuns E E') : ∀ x ∈ E', plain x.2.fd_body := by
  fun_induction validateFuns E E' with
  | case1 => simp
  | case2 i f E j g E' ih =>
    simp only [Bool.and_eq_true, validateFun] at hc
    simpa using ⟨hc.1.2.1.2, by simpa using ih hc.2⟩
  | case3 => contradiction

/-- The unit after the passes has no blocks. -/
theorem validate_lowered {p q : C.program} (hc : validate p q) : lowered q := by
  simp only [validate, Bool.and_eq_true] at hc
  have h := validateFuns_plain hc.1
  clear hc
  simp only [lowered, List.all_eq_true]
  intro g hg
  split
  · rename_i f hf
    refine h (f.fd_name.stamp, f) ?_
    clear h
    induction q with
    | nil => contradiction
    | cons a q ih =>
      rcases List.mem_cons.mp hg with rfl | hg
      · rcases g with ⟨d, l⟩
        cases hf
        simp [functions]
      · have := ih hg
        rcases a with ⟨d, l⟩
        cases d <;> simp [functions, this]
  · rfl

theorem validate_run {p q : C.program} (hc : validate p q) {n : Nat} {r : Int32}
    (h : runProgram n p = some r) : runProgram n q = some r := by
  obtain ⟨f, hf, h⟩ := runProgram_iff.mp h
  simp only [validate, Bool.and_eq_true, hf] at hc
  obtain ⟨hs, hc⟩ := hc
  split at hc
  · rename_i f' g he hg
    cases he
    exact runProgram_iff.mpr ⟨g, hg, function_sim (call_sim hs n) (Nat.le_refl n) hc h⟩
  · contradiction

theorem validate_returns {p q : C.program} (hc : validate p q) {r : Int32} (h : Returns p r) :
    Returns q r := by
  obtain ⟨n, h⟩ := h
  exact ⟨n, validate_run hc h⟩

end LCC.Cparser.CSemantics.Scalars
