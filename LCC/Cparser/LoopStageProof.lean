/-
  Exact same-fuel equivalence after hoisting. All accepted target programs
  agree even in the absence of a successful source observation. Equality
  of two failed observations supplies no evidence of termination.
-/
import LCC.Cparser.LoopScopeProof

namespace LCC.Cparser.LoopProof
open CSemantics CSemantics.Loops

theorem simple_of_valid {ids : List Nat} {s : C.stmt} (h : (clause s).valid ids) :
    simple s := by
  rcases s with ⟨d, _⟩
  cases d <;> first | contradiction | rfl

theorem target_shape {ids : List Nat} {s : C.stmt} (h : target ids s) :
    source s ∧ extra s = 0 := by
  fun_induction target ids s
  all_goals first | exact ⟨rfl, rfl⟩ | contradiction | skip
  case case6 ih₁ ih₂ | case7 ih₁ ih₂ =>
    simp only [Bool.and_eq_true] at h
    have hx := ih₁ h.1
    have hy := ih₂ h.2
    simp [source, extra, hx, hy]
  case case8 ih | case9 ih => exact ih h
  case case10 ih =>
    simp only [Bool.and_eq_true] at h
    have hb := ih h.2
    simp [source, extra, simple_of_valid h.1.1, simple_of_valid h.1.2, hb]

theorem target_run {ids : List Nat} {s : C.stmt} (ht : target ids s) (n : Nat) (ρ : Store) :
    TypedLoops.run n ρ s = Loops.run n ρ s := by
  induction n generalizing s ρ with
  | zero => rfl
  | succ n ih =>
    rcases s with ⟨d, loc⟩
    cases d <;> first | contradiction | rfl | skip
    case Sseq a b =>
      have hx := Bool.and_eq_true _ _ |>.mp ht
      simp only [TypedLoops.run, Loops.run, ih hx.1, ih hx.2]
    case Sif e a b =>
      have hx := Bool.and_eq_true _ _ |>.mp ht
      simp only [TypedLoops.run, Loops.run, ih hx.1, ih hx.2]
    case Swhile e b =>
      simp only [TypedLoops.run, Loops.run, ih (s := b) ht, ih ht]
    case Sdowhile b e =>
      simp only [TypedLoops.run, Loops.run, ih (s := b) ht, ih ht]
    case Sfor i a j b =>
      simp only [target, Bool.and_eq_true] at ht
      have hn : target ids ⟨.Sfor ⟨.Sskip, loc⟩ a j b, loc⟩ :=
        Bool.and_eq_true _ _ |>.mpr ⟨Bool.and_eq_true _ _ |>.mpr ⟨rfl, ht.1.2⟩, ht.2⟩
      simp only [TypedLoops.run, Loops.run, ih ht.2, ih hn]

/-- Being checked against the same block-structured unit also certifies
    the direct edge between any two post-hoisting intermediates. -/
theorem validate_between {p q r : C.program} (hq : validate p q) (hr : validate p r) :
    validate q r := by
  unfold validate at *
  split at hq <;> try contradiction
  rename_i ρ s τ t hp hq'
  rw [hp] at hr
  rw [hq']
  cases he : entry r with
  | none => rw [he] at hr; contradiction
  | some v =>
    rcases v with ⟨μ, u⟩
    rw [he] at hr
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hq hr ⊢
    rw [← hq.2]
    exact ⟨⟨⟨hr.1.1.1, (target_shape hq.1.2).1⟩, hr.1.2⟩, hr.2⟩

theorem target_forward {p q r : C.program} (hq : validate p q) (hr : validate p r)
    {n : Nat} {v : Int32} (h : Loops.runProgram n q = some v) :
    Loops.runProgram n r = some v := by
  have hqr := validate_between hq hr
  unfold validate at hq
  split at hq <;> try contradiction
  rename_i ρ s τ t hp hq'
  simp only [Bool.and_eq_true] at hq
  have ht := hq.1.2
  have hu : TypedLoops.runProgram n q = some v := by
    rw [typed_observe, observe_iff hq', target_run ht]
    rwa [target_observe, observe_iff hq'] at h
  apply validate_bound hqr hu
  simp [targetFuel, hq', (target_shape ht).2]

theorem target_eq {p q r : C.program} (hq : validate p q) (hr : validate p r) (n : Nat) :
    Loops.runProgram n q = Loops.runProgram n r := by
  cases h : Loops.runProgram n q with
  | some v => exact (target_forward hq hr h).symm
  | none =>
    cases h' : Loops.runProgram n r with
    | none => rfl
    | some v =>
      have he := target_forward hr hq h'
      rw [h] at he
      contradiction

end LCC.Cparser.LoopProof

namespace LCC.Cparser.LoopProof
open CSemantics CSemantics.Loops

/-- Where both source models return, they cannot disagree, even at
    different fuels. This does not assert that they have equal domains. -/
theorem scoped_typed_agree {p q : C.program} {n m : Nat} {v w : Int32}
    (hc : validate p q) (hs : ScopedLoops.runProgram n p = some v)
    (ht : TypedLoops.runProgram m p = some w) : v = w := by
  let fuel := max (targetFuel p n) (targetFuel p m)
  have hq := validate_scoped hc hs fuel (Nat.le_max_left _ _)
  exact Option.some.inj (hq.symm.trans (validate_bound hc ht fuel (Nat.le_max_right _ _)))

end LCC.Cparser.LoopProof

namespace LCC.Driver.FrontendHook
open Cparser Cparser.CSemantics

namespace TransformTrace

def stages (t : TransformTrace) : List C.program :=
  [t.unblocked, t.switched, t.packed, t.passed, t.result.program]

theorem validated_stage {p q : C.program} {t : TransformTrace} (h : t.checkLoops p)
    (hq : q ∈ t.stages) : LoopProof.validate p q := by
  simp only [checkLoops, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hu, hs⟩, hp⟩, ha⟩, hr⟩ := h
  simp only [stages, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> assumption

theorem stage_eq {p q r : C.program} {t : TransformTrace} (h : t.checkLoops p)
    (hq : q ∈ t.stages) (hr : r ∈ t.stages) (fuel : Nat) :
    Loops.runProgram fuel q = Loops.runProgram fuel r :=
  LoopProof.target_eq (validated_stage h hq) (validated_stage h hr) fuel

end TransformTrace

/-- The witness is the same trace returned by the production action,
    including diagnostic state and scope events. No source evaluation is
    required for equivalence among these post-Unblock stages. -/
theorem transformWithDebug_loop_stages {flags : Clflags} {initial : Cparser.Env.Initial}
    {es : Elab.ElabState} {p : C.program} {ds ds' : Diagnostics.DiagState} {out : TransformResult}
    (hr : transformWithDebug flags initial es p ds = .ok (out, ds'))
    (hc : checkLoopTransforms flags initial es p ds) :
    ∃ t, traceTransforms flags initial es p ds = .ok (t, ds') ∧ t.result = out ∧
      ∀ q ∈ t.stages, ∀ fuel, Loops.runProgram fuel q = Loops.runProgram fuel out.program := by
  rw [← traceTransforms_erase] at hr
  unfold checkLoopTransforms at hc
  split at hc
  · rename_i t d ht
    change Except.map (fun r => (TransformTrace.result r.1, r.2))
      (traceTransforms flags initial es p ds) = .ok (out, ds') at hr
    rw [ht] at hr
    have he := Except.ok.inj hr
    change (t.result, d) = (out, ds') at he
    cases he
    exact ⟨t, ht, rfl, fun _ hq => TransformTrace.stage_eq hc hq (by simp [TransformTrace.stages])⟩
  · contradiction

end LCC.Driver.FrontendHook
