/- A successful internal Linear run determines the complete source
   behavior, hence also the behavior of generated ARM assembly. -/
import LCC.ARM.LinearExec
import LCC.ARM.LinearCorrect

namespace LCC.ARM
open Smallstep

namespace Linear

def runFuel (cfg : Config) (ge : genv) : Nat → State → Option Int32
  | 0, _ => none
  | fuel + 1, s =>
    match result cfg s with
    | some n => some n
    | none =>
      match advance cfg ge s with
      | some s' => runFuel cfg ge fuel s'
      | none => none

def run (cfg : Config) (p : Program) (fuel : Nat) : Option Int32 :=
  match start cfg p with
  | some s => runFuel cfg (Genv.globalenv p) fuel s
  | none => none

variable {cfg : Config} {ext : ExternalCall}
    {p : Program} {ge : genv} {s s' : State} {fuel : Nat} {n : Int32} {t : LCC.Trace}

private theorem step_not_final (step : common_step cfg ext ge s t s') : result cfg s = none := by
  obtain ⟨_,st,_⟩ := step
  cases st <;> rfl

private theorem runFuel_step (step : common_step cfg ext ge s t s')
    (ok : runFuel cfg ge (fuel + 1) s = some n) :
    t = E0 ∧ runFuel cfg ge fuel s' = some n := by
  simp only [runFuel, step_not_final step] at ok
  split at ok <;> try contradiction
  rename_i next h
  obtain ⟨tr, st, rfl⟩ := step
  obtain ⟨rfl, rfl⟩ := advance_unique h st
  exact ⟨rfl, ok⟩

private theorem runFuel_star (steps : Star (common_step cfg ext) ge s t s')
    (ok : runFuel cfg ge fuel s = some n) :
    t = E0 ∧ ∃ k, runFuel cfg ge k s' = some n := by
  induction steps generalizing fuel with
  | refl => exact ⟨rfl, fuel, ok⟩
  | step h _ tr ih =>
    cases fuel with
    | zero => contradiction
    | succ k =>
      obtain ⟨rfl, more⟩ := runFuel_step h ok
      obtain ⟨rfl, rest⟩ := ih more
      exact ⟨tr, rest⟩

private theorem runFuel_finite (ok : runFuel cfg ge fuel s = some n) :
    ¬ForeverSilent (common_step cfg ext) ge s := by
  induction fuel generalizing s with
  | zero => contradiction
  | succ k ih =>
    intro inf
    obtain ⟨q, first, rest⟩ := foreverSilent_inv inf
    exact ih (runFuel_step first ok).2 rest

theorem runFuel_sound (ok : runFuel cfg ge fuel s = some n) :
    ∃ sf, Star (common_step cfg ext) ge s E0 sf ∧ FinalState cfg sf n := by
  induction fuel generalizing s with
  | zero => contradiction
  | succ k ih =>
    rw [runFuel] at ok
    split at ok
    · cases ok
      exact ⟨_, .refl _, result_iff.mp (by assumption)⟩
    · split at ok <;> try contradiction
      rename_i next h
      obtain ⟨sf, path, final⟩ := ih ok
      exact ⟨sf, .step ⟨[], advance_sound h, rfl⟩ path rfl, final⟩

private theorem runFuel_only (ok : runFuel cfg (Genv.globalenv p) fuel s = some n)
    {b : ProgramBehavior} (beh : StateBehaves (semantics cfg ext p) s b) :
    b = .Terminates E0 n := by
  cases beh with
  | state_terminates t sf r path final =>
    obtain ⟨rfl, k, done⟩ := runFuel_star path ok
    cases k with
    | zero => contradiction
    | succ k =>
      simp only [runFuel, result_iff.mpr final, Option.some.injEq] at done
      rw [done]
  | state_diverges t sf path inf =>
    obtain ⟨_, k, done⟩ := runFuel_star path ok
    exact (runFuel_finite done inf).elim
  | state_reacts tr inf =>
    obtain ⟨sf, t, _, path, nonempty, _⟩ := foreverReactive_inv inf
    exact (nonempty (runFuel_star path ok).1).elim
  | state_goes_wrong t sf path stuck nofinal =>
    obtain ⟨_, k, done⟩ := runFuel_star path ok
    obtain ⟨q, more, final⟩ := runFuel_sound done
    cases more with
    | refl => exact (nofinal _ final).elim
    | step h _ _ => exact (stuck _ _ h).elim

/-- The initial symbol, memory, function and signature are all checked.
    Since every evaluated step is forced, there are no other behaviors. -/
theorem run_correct (ok : run cfg p fuel = some n) (b : ProgramBehavior) :
    ProgramBehaves (semantics cfg ext p) b ↔ b = .Terminates E0 n := by
  unfold run at ok
  split at ok <;> try contradiction
  rename_i s h
  constructor
  · intro beh
    cases beh with
    | program_goes_initially_wrong bad => exact (bad _ (start_iff.mp h)).elim
    | program_runs st _ initial steps =>
      have eq := Option.some.inj (h.symm.trans (start_iff.mpr initial))
      subst st
      exact runFuel_only ok steps
  · rintro rfl
    obtain ⟨sf, path, final⟩ := runFuel_sound ok
    exact .program_runs s _ (start_iff.mp h) (StateBehaves.state_terminates (L := semantics cfg ext p) (s := s) E0 sf n path final)

end Linear

namespace LinearBackend

/-- Run the source independently of the machine translation. No target
    result comparison, program safety or trace assumption is needed. -/
def check (cfg : Config) (p : Linear.Program) (fuel : Nat) : Option (Asm.Program × Int32) :=
  match compile cfg p, Linear.run cfg p fuel with
  | .ok tp, some n => some (tp, n)
  | _, _ => none

theorem check_correct {cfg : Config} {ext : ExternalCall} (E : ExternalOk ext)
    {p : Linear.Program} {tp : Asm.Program} {fuel : Nat} {n : Int32}
    (ok : check cfg p fuel = some (tp, n)) :
    compile cfg p = .ok tp ∧
    (∀ b, ProgramBehaves (Linear.semantics cfg ext p) b ↔ b = .Terminates E0 n) ∧
    (∀ b, ProgramBehaves (Asm.semantics cfg ext tp) b ↔ b = .Terminates E0 n) := by
  unfold check at ok
  split at ok <;> try contradiction
  rename_i q r tr source
  cases ok
  have src := Linear.run_correct (ext := ext) source
  have safe : ∀ b, ProgramBehaves (Linear.semantics cfg ext p) b → not_wrong b := by
    intro b hb
    rw [(src b).mp hb]
    trivial
  exact ⟨tr, src, fun b => (same_behaviors E tr safe b).symm.trans (src b)⟩

end LinearBackend
end LCC.ARM
