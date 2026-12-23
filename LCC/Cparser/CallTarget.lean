/-
  The symbolic tree of a hoisted body is realized by the body itself, at
  the same budget and with the same calls.
-/
import LCC.Cparser.CallCode
import LCC.Cparser.CallConservative

namespace LCC.Cparser.CSemantics.Calls.Proof
open Loops (Flow sequence repeatFrom liftOutcome)
open LoopProof (State Exit put project Live Ready Realizes)

variable {ψ : Oracle}

theorem effect_target {ids : List Nat} {ρ : Store} {σ : State} {e : C.exp}
    (hl : Live ids ρ) (hk : (effect e).valid ids)
    (h : (effect e).exec ψ (read ρ) = some σ) :
    ∃ τ, execExp ψ ρ e = some τ ∧ read τ = σ ∧ Live ids τ := by
  unfold effect execExp at *
  generalize lowerEffect e = a at *
  unfold core at hk h
  unfold execCore
  split
  · rename_i id a
    simp [Act.valid] at hk
    simp only [Act.exec, term_eval, bind, Option.bind_eq_some_iff] at h
    obtain ⟨v, hv, hs⟩ := h
    cases hs
    exact ⟨_, by simp [hv, write, hl _ hk], LoopProof.read_write _ _ _, hl.push _ _⟩
  · simp only [Act.exec, term_eval, bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, hv, hs⟩ := h
    cases hs
    exact ⟨ρ, by simp [hv], rfl, hl⟩

theorem clause_target {ids : List Nat} {ρ : Store} {σ : State} {s : C.stmt}
    (hl : Live ids ρ) (hk : (clause s).valid ids)
    (h : (clause s).exec ψ (read ρ) = some σ) :
    ∃ τ, action ψ ρ s = some τ ∧ read τ = σ ∧ Live ids τ := by
  rcases s with ⟨d, l⟩
  cases d <;> try contradiction
  · exact ⟨_, rfl, Option.some.inj h, hl⟩
  · exact effect_target hl hk h

private theorem arm_target {ids : List Nat} {ops : List SwitchOp} {ρ : Store} {z : Exit}
    (hk : ops.all fun | .effect e => (effect e).valid ids | _ => true)
    (hl : Live ids ρ) (h : runOps ψ (read ρ) (ops.map lowerOp) = some z) :
    Realizes ids (liftOutcome <$> runArm ψ ρ ops) z := by
  induction ops generalizing ρ with
  | nil => cases h; exact ⟨_, rfl, rfl, hl⟩
  | cons op ops ih =>
    rw [List.all_cons, Bool.and_eq_true] at hk
    cases op with
    | stop => cases h; exact ⟨_, rfl, rfl, hl⟩
    | caseOf | fallback => exact ih hk.2 hl h
    | ret e =>
      rw [List.map_cons, lowerOp, runOps, term_eval] at h
      obtain ⟨v, he, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨.returned v, by rw [runArm, he]; rfl, rfl, trivial⟩
    | effect e =>
      rw [List.map_cons, lowerOp, runOps] at h
      obtain ⟨σ, he, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨τ, ht, rfl, hv⟩ := effect_target hl hk.1 he
      rw [runArm, ht]
      exact ih hk.2 hv h

private theorem realize_next {ids : List Nat} {act : Option Flow} {x y : Exit}
    {k : Store → Option Flow} {K : State → Option Exit}
    (ha : Realizes ids act x) (h : x.next K = some y)
    (hk : ∀ τ, Live ids τ → K (read τ) = some y → Realizes ids (k τ) y) :
    Realizes ids (act >>= fun p => sequence p k) y := by
  obtain ⟨p, rfl, rfl, hp⟩ := ha
  cases p with
  | normal τ => exact hk τ hp h
  | _ => cases h; exact ⟨_, rfl, rfl, hp⟩

private theorem realize_again {ids : List Nat} {act : Option Flow} {x y : Exit}
    {k : Store → Option Flow} {K : State → Option Exit}
    (ha : Realizes ids act x) (h : x.again K = some y)
    (hk : ∀ τ, Live ids τ → K (read τ) = some y → Realizes ids (k τ) y) :
    Realizes ids (act >>= fun p => repeatFrom p k) y := by
  obtain ⟨p, rfl, rfl, hp⟩ := ha
  cases p with
  | normal τ | continued τ => exact hk τ hp h
  | _ => cases h; exact ⟨_, rfl, rfl, hp⟩

theorem target_realizes {ids : List Nat} {n : Nat} {ρ : Store} {s : C.stmt} {o : Exit}
    (ht : target ids s) (hl : Live ids ρ) (h : run ψ n (read ρ) (lower s) = some o) :
    Realizes ids (Calls.run ψ n ρ s) o := by
  induction n generalizing ρ s o with
  | zero => contradiction
  | succ n ih =>
    rcases s with ⟨d, l⟩
    cases d <;> try contradiction
    case Sskip => cases h; exact ⟨_, rfl, rfl, hl⟩
    case Sbreak | Scontinue => cases h; exact ⟨_, rfl, rfl, hl⟩
    case Sdo e =>
      rw [lower, run] at h
      obtain ⟨σ, he, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨τ, hr, rfl, hv⟩ := effect_target hl ht he
      exact ⟨.normal τ, by rw [Calls.run, hr]; rfl, rfl, hv⟩
    case Sreturn a =>
      cases a with
      | none => contradiction
      | some e =>
        rw [lower, run, term_eval] at h
        obtain ⟨v, he, rfl⟩ := Option.map_eq_some_iff.mp h
        exact ⟨.returned v, by rw [Calls.run, he]; rfl, rfl, trivial⟩
    case Sswitch a body =>
      rw [target] at ht
      split at ht
      · rename_i ops ho
        rw [lower, ho] at h
        simp only at h
        rw [run, term_eval] at h
        obtain ⟨v, he, h⟩ := Option.bind_eq_some_iff.mp h
        rw [defaultOps_map, selectOps_map] at h
        obtain ⟨p, hp, hq⟩ := arm_target
          (selectTarget_all v (defaultTarget_all ht) ht) hl h
        refine ⟨p, ?_, hq⟩
        rw [Calls.run, evalSwitch, he, ho]
        exact hp
      · contradiction
    case Sseq s t =>
      have hx := Bool.and_eq_true _ _ |>.mp ht
      rw [lower, run] at h
      obtain ⟨p, hp, ho⟩ := Option.bind_eq_some_iff.mp h
      rw [Calls.run]
      exact realize_next (ih hx.1 hl hp) ho (fun _ => ih hx.2)
    case Sif a t f =>
      have hx := Bool.and_eq_true _ _ |>.mp ht
      rw [lower, run, term_test] at h
      obtain ⟨b, he, h⟩ := Option.bind_eq_some_iff.mp h
      rw [Calls.run, he]
      cases b
      · exact ih hx.2 hl h
      · exact ih hx.1 hl h
    case Swhile a b =>
      rw [lower, run, term_test] at h
      obtain ⟨val, he, h⟩ := Option.bind_eq_some_iff.mp h
      rw [Calls.run, he]
      cases val
      · cases h
        exact ⟨_, rfl, rfl, hl⟩
      · obtain ⟨p, hp, ho⟩ := Option.bind_eq_some_iff.mp h
        exact realize_again (ih (s := b) ht hl hp) ho
          (fun _ => ih (s := ⟨.Swhile a b, l⟩) ht)
    case Sdowhile b a =>
      rw [lower, run] at h
      obtain ⟨p, hp, ho⟩ := Option.bind_eq_some_iff.mp h
      rw [Calls.run]
      refine realize_again (ih (s := b) ht hl hp) ho ?_
      intro τ hv hr
      rw [term_test] at hr
      obtain ⟨v, he, hr⟩ := Option.bind_eq_some_iff.mp hr
      rw [he]
      cases v
      · cases hr
        exact ⟨_, rfl, rfl, hv⟩
      · exact ih (s := ⟨.Sdowhile b a, l⟩) ht hv hr
    case Sfor i a j b =>
      simp only [target, Bool.and_eq_true] at ht
      rw [lower, run] at h
      obtain ⟨σ, hi, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨τ, hτ, rfl, hv⟩ := clause_target hl ht.1.1 hi
      rw [term_test] at h
      obtain ⟨v, he, h⟩ := Option.bind_eq_some_iff.mp h
      rw [Calls.run, hτ]
      simp only [bind, Option.bind_some, he]
      cases v
      · cases h
        exact ⟨_, rfl, rfl, hv⟩
      · obtain ⟨p, hp, ho⟩ := Option.bind_eq_some_iff.mp h
        refine realize_again (ih ht.2 hv hp) ho ?_
        intro μ hu hr
        obtain ⟨ν, hj, hr⟩ := Option.bind_eq_some_iff.mp hr
        obtain ⟨ω, hw, rfl, hl'⟩ := clause_target hu ht.1.2 hj
        rw [hw]
        have hn : target ids ⟨.Sfor ⟨.Sskip, l⟩ a j b, l⟩ :=
          Bool.and_eq_true _ _ |>.mpr ⟨Bool.and_eq_true _ _ |>.mpr ⟨rfl, ht.1.2⟩, ht.2⟩
        exact ih hn hl' hr

end LCC.Cparser.CSemantics.Calls.Proof
