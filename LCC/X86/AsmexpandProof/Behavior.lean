/-
  Exact whole-program behavior for accepted expansions. Silent paths in
  determinate semantics cannot be preempted by an observable step, even
  when the semantics elsewhere permits external choices.
-/
import LCC.X86.AsmexpandProof.Cycle
import LCC.Common.Determinism

namespace LCC.AsmexpandProof

open Smallstep

theorem deterministic (tp : Asm.program) : SemDeterministic (semantics tp) := by
  constructor
  · rintro _ _ _ _ _ ⟨rfl, h⟩ ⟨rfl, h'⟩
    exact ⟨Option.some.inj (h.symm.trans h'), rfl⟩
  · intro _ _ h h'
    change start tp = some _ at h h'
    exact Option.some.inj (h.symm.trans h')
  · intro s _ _ h h'
    change exitResult s = some _ at h h'
    exact Option.some.inj (h.symm.trans h')
  · rintro _ _ h _ _ ⟨_, hn⟩
    rw [exit_stops h] at hn
    contradiction

theorem determinate (tp : Asm.program) : Determinate (semantics tp) := by
  have hd := deterministic tp
  refine ⟨?_, ?_, hd.det_initial_state, hd.det_final_nostep, hd.det_final_state⟩
  · rintro _ _ _ _ _ ⟨rfl, h⟩ ⟨rfl, h'⟩
    exact ⟨.match_traces_E0, fun _ => Option.some.inj (h.symm.trans h')⟩
  · rintro _ _ _ ⟨rfl, _⟩
    simp [E0]

section
variable {L : Semantics} {x y : L.State} {b : ProgramBehavior}

/-- The only possible observable result from a given silent run. -/
private inductive Silent (L : Semantics) : L.State → ProgramBehavior → Prop where
  | stop {s : L.State} {r : Int32} :
      L.final_state s r → Silent L s (.Terminates E0 r)
  | step {s s' : L.State} {b : ProgramBehavior} :
      L.Step s E0 s' → Silent L s' b → Silent L s b
  | forever {s : L.State} : L.ForeverSilent s → Silent L s (.Diverges E0)

private theorem Silent.behaves (h : Silent L x b) : StateBehaves L x b := by
  induction h with
  | stop hf => exact .state_terminates _ _ _ (.refl _) hf
  | forever hinf => exact .state_diverges _ _ (.refl _) hinf
  | step hs _ ih => simpa only [behavior_app_E0] using
      state_behaves_app L (star_one L.step hs) ih

private theorem Silent.of_star {r : Int32} (hs : L.Star x E0 y) (hf : L.final_state y r) :
    Silent L x (.Terminates E0 r) := by
  apply star_E0_ind L.step
    (fun s t => L.final_state t r → Silent L s (.Terminates E0 r)) ?_ ?_ hs hf
  · exact fun _ h => .stop h
  · exact fun _ _ _ h ih hfin => .step h (ih hfin)

variable (D : Determinate L)
include D

private theorem Silent.advance {t : Trace} (h : Silent L x b) (hs : L.Step x t y) :
    t = E0 ∧ Silent L y b := by
  cases h with
  | stop hf => exact (D.sd_final_nostep _ _ hf _ _ hs).elim
  | step ha ht =>
    obtain ⟨rfl, rfl⟩ := D.sd_determ_3 hs ha
    exact ⟨rfl, ht⟩
  | forever hi =>
    unfold Semantics.ForeverSilent at hi
    cases hi with
    | intro ha ht =>
      obtain ⟨rfl, rfl⟩ := D.sd_determ_3 hs ha
      exact ⟨rfl, .forever ht⟩

private theorem Silent.advance_star {t : Trace} (h : Silent L x b) (hs : L.Star x t y) :
    t = E0 ∧ Silent L y b := by
  induction hs with
  | refl => exact ⟨rfl, h⟩
  | step hs _ he ih =>
    obtain ⟨rfl, ht⟩ := h.advance D hs
    obtain ⟨rfl, ht'⟩ := ih ht
    exact ⟨he, ht'⟩

private theorem Silent.infinite (h : Silent L x b) (hi : L.ForeverSilent x) :
    b = .Diverges E0 := by
  induction h with
  | forever => rfl
  | stop hf =>
    unfold Semantics.ForeverSilent at hi
    cases hi with
    | intro ha _ => exact (D.sd_final_nostep _ _ hf _ _ ha).elim
  | step hs _ ih =>
    unfold Semantics.ForeverSilent at hi
    cases hi with
    | intro ha ht =>
      cases D.sd_determ_2 hs ha
      exact ih ht

private theorem Silent.unique {b' : ProgramBehavior} (h : Silent L x b)
    (hb : StateBehaves L x b') : b' = b := by
  cases hb with
  | state_terminates _ _ _ hs hf =>
    obtain ⟨rfl, ht⟩ := h.advance_star D hs
    cases ht with
    | stop hf' => rw [D.sd_final_determ _ _ _ hf hf']
    | step ha _ => exact (D.sd_final_nostep _ _ hf _ _ ha).elim
    | forever hi =>
      unfold Semantics.ForeverSilent at hi
      cases hi with
      | intro ha _ => exact (D.sd_final_nostep _ _ hf _ _ ha).elim
  | state_diverges _ _ hs hi =>
    obtain ⟨rfl, ht⟩ := h.advance_star D hs
    exact (ht.infinite D hi).symm
  | state_reacts _ hr =>
    unfold Semantics.ForeverReactive at hr
    cases hr with
    | intro hs hn _ => exact (hn (h.advance_star D hs).1).elim
  | state_goes_wrong _ _ hs hn hnf =>
    cases (h.advance_star D hs).2 with
    | stop hf => exact (hnf _ hf).elim
    | step ha _ => exact (hn _ _ ha).elim
    | forever hi =>
      unfold Semantics.ForeverSilent at hi
      cases hi with
      | intro ha _ => exact (hn _ _ ha).elim

private theorem Silent.only (hs : L.initial_state x) (h : Silent L x b) (b' : ProgramBehavior) :
    ProgramBehaves L b' ↔ b' = b := by
  constructor
  · intro hb
    cases hb with
    | program_goes_initially_wrong hn => exact (hn _ hs).elim
    | program_runs _ _ hi hx =>
      cases D.sd_initial_determ _ _ hs hi
      exact h.unique D hx
  · rintro rfl
    exact .program_runs _ _ hs h.behaves
end

theorem targetRun_sound {tp : Asm.program} {fuel : Nat} {s : Asm.State} {r : Int32}
    (h : targetRun tp fuel s = some r) :
    ∃ sf, (semantics tp).Star s E0 sf ∧ exitResult sf = some r := by
  unfold targetRun at h
  induction fuel generalizing s with
  | zero => exact ⟨s, .refl _, h⟩
  | succ k ih =>
    rw [run] at h
    split at h
    · cases h
      exact ⟨_, .refl _, by assumption⟩
    · split at h
      · obtain ⟨sf, hs, hf⟩ := ih h
        exact ⟨sf, .step ⟨rfl, by assumption⟩ hs rfl, hf⟩
      · contradiction

/-- Equal singleton sets of behaviors. The full Asm semantics is used on
    the source, including all of its possible external choices. -/
theorem check_behaviors [ExternalCalls] {p tp : Asm.program} {fuel : Nat}
    (hc : check fuel p tp = true) :
    ∃ r, (∀ b, ProgramBehaves (Asm.semantics p) b ↔ b = .Terminates E0 r) ∧
      (∀ b, ProgramBehaves (semantics tp) b ↔ b = .Terminates E0 r) := by
  unfold check at hc
  split at hc <;> try contradiction
  rename_i s t hs ht
  split at hc <;> try contradiction
  rename_i r v hr hv
  have heq : r = v := of_decide_eq_true hc
  subst v
  obtain ⟨_, hsrc, hf⟩ := sourceRun_sound hr
  obtain ⟨_, htgt, hg⟩ := targetRun_sound hv
  exact ⟨r, Silent.only (Asm.semantics_determinate p) (sourceStart_sound hs)
    (.of_star hsrc hf), Silent.only (determinate tp) ht (.of_star htgt hg)⟩

theorem Cycle.check_behaviors [ExternalCalls] {p tp : Asm.program} {w tw : Cycle.Witness}
    (hc : Cycle.check w tw p tp = true) :
    (∀ b, ProgramBehaves (Asm.semantics p) b ↔ b = .Diverges E0) ∧
    (∀ b, ProgramBehaves (semantics tp) b ↔ b = .Diverges E0) := by
  obtain ⟨⟨s, hs, hsrc⟩, ⟨t, ht, htgt⟩⟩ := Cycle.check_sound hc
  exact ⟨Silent.only (Asm.semantics_determinate p) (sourceStart_sound hs)
    (.forever hsrc), Silent.only (determinate tp) ht (.forever htgt)⟩

/-- Fuel limits validation only. Every terminating expanded program has a
    bound beyond which all runs observe its result. -/
theorem targetRun_complete {tp : Asm.program} {r : Int32}
    (h : ProgramBehaves (semantics tp) (.Terminates E0 r)) :
    ∃ s fuel, start tp = some s ∧ ∀ n ≥ fuel, targetRun tp n s = some r := by
  cases h with
  | program_runs s _ hi hb =>
    cases hb with
    | state_terminates _ sf _ hs hf =>
      let P := fun (x y : Asm.State) => exitResult y = some r →
        ∃ k, ∀ n ≥ k, targetRun tp n x = some r
      have aux : P s sf := by
        apply star_E0_ind Step P ?_ ?_ hs
        · intro x hx
          refine ⟨0, ?_⟩
          intro n _
          cases n <;> simp [targetRun, run, hx]
        · intro x y z hstep ih hz
          obtain ⟨k, hk⟩ := ih hz
          refine ⟨k+1, ?_⟩
          intro n hn
          cases n with
          | zero => omega
          | succ n =>
            have he : exitResult x = none := by
              cases he : exitResult x with
              | none => rfl
              | some v =>
                have hs' := hstep.2
                rw [exit_stops he] at hs'
                contradiction
            have hnxt : tick exec (Genv.globalenv tp) x = some y := hstep.2
            simpa only [targetRun, run, he, hnxt] using hk n (by omega)
      obtain ⟨k, hk⟩ := aux hf
      exact ⟨s, k, hi, hk⟩

private theorem run_extend {next : Asm.State → Option Asm.State}
    {finish : Asm.State → Option Int32} {n : Nat} {s : Asm.State} {r : Int32}
    (h : run next finish n s = some r) (extra : Nat) :
    run next finish (extra + n) s = some r := by
  induction n generalizing s with
  | zero =>
    change finish s = some r at h
    cases extra <;> simp [run, h]
  | succ n ih =>
    rw [Nat.add_succ, run]
    rw [run] at h
    split at h
    · cases h
      simp [*]
    · split at h
      · simp only [*, ih h]
      · contradiction

theorem check_mono {p tp : Asm.program} {k n : Nat}
    (h : check k p tp = true) (hle : k ≤ n) : check n p tp = true := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [Nat.add_comm]
  unfold check at h ⊢
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i r v hr hv
  simp only [sourceRun] at hr
  simp only [targetRun] at hv
  simp only [sourceRun, targetRun, run_extend hr d, run_extend hv d, h]

theorem check_excludes_cycle [ExternalCalls] {p tp : Asm.program} {fuel : Nat}
    (h : check fuel p tp = true) (w tw : Cycle.Witness) :
    Cycle.check w tw p tp = false := by
  obtain ⟨r, _, ht⟩ := check_behaviors h
  cases hc : Cycle.check w tw p tp with
  | false => rfl
  | true =>
    have hd := (Cycle.check_behaviors hc).2
    have he := (hd _).mp ((ht _).mpr rfl)
    contradiction

/-- Either checker proves equality of the complete sets of behaviors.
    No compiler options or expansion-success premise is needed for this
    implication about arbitrary accepted pairs. -/
theorem behaviors_eq [ExternalCalls] {p tp : Asm.program}
    (h : (∃ k, check k p tp = true) ∨ (∃ w tw, Cycle.check w tw p tp = true))
    (b : ProgramBehavior) : ProgramBehaves (Asm.semantics p) b ↔ ProgramBehaves (semantics tp) b := by
  rcases h with ⟨_, hc⟩ | ⟨_, _, hc⟩
  · obtain ⟨_, hs, ht⟩ := check_behaviors hc
    exact (hs _).trans (ht _).symm
  · obtain ⟨hs, ht⟩ := Cycle.check_behaviors hc
    exact (hs _).trans (ht _).symm

end LCC.AsmexpandProof
