/- Evaluation of a deterministic internal program determines its complete
   behavior. The language provides an executable step function whose
   successful results are silent transitions with no alternative. -/
import LCC.Common.Behaviors

namespace LCC.ARM

open LCC LCC.Smallstep

structure Machine (State : Type) where
  start : Option State
  result : State → Option Int32
  advance : State → Option State

namespace Machine

variable {State : Type} (V : Machine State)

def runFuel : Nat → State → Option Int32
  | 0, _ => none
  | fuel + 1, s =>
    match V.result s with
    | some n => some n
    | none =>
      match V.advance s with
      | some s' => runFuel fuel s'
      | none => none

/-- `none` means only that no result was found within the fuel. -/
def run (fuel : Nat) : Option Int32 := V.start.bind (V.runFuel fuel)

end Machine

structure Evaluates (L : Semantics) (V : Machine L.State) : Prop where
  start_iff : ∀ {s}, V.start = some s ↔ L.initial_state s
  result_iff : ∀ {s n}, V.result s = some n ↔ L.final_state s n
  sound : ∀ {s s'}, V.advance s = some s' → L.Step s E0 s'
  unique : ∀ {s s' t other}, V.advance s = some s' → L.Step s t other → t = E0 ∧ other = s'
  not_final : ∀ {s t s'}, L.Step s t s' → V.result s = none

namespace Evaluates

open Machine

variable {L : Semantics} {V : Machine L.State} (H : Evaluates L V)
include H

variable {s s' : L.State} {fuel : Nat} {n : Int32} {t : Trace}

private theorem runFuel_step (step : L.Step s t s') (ok : V.runFuel (fuel + 1) s = some n) :
    t = E0 ∧ V.runFuel fuel s' = some n := by
  simp only [runFuel,H.not_final step] at ok
  split at ok <;> try contradiction
  next h =>
  obtain ⟨rfl,rfl⟩ := H.unique h step
  exact ⟨rfl,ok⟩

private theorem runFuel_star (steps : L.Star s t s') (ok : V.runFuel fuel s = some n) :
    t = E0 ∧ ∃ k, V.runFuel k s' = some n := by
  induction steps generalizing fuel with
  | refl => exact ⟨rfl,fuel,ok⟩
  | step h _ tr ih =>
    cases fuel with
    | zero => contradiction
    | succ k =>
      obtain ⟨rfl,more⟩ := runFuel_step H h ok
      obtain ⟨rfl,rest⟩ := ih more
      exact ⟨tr,rest⟩

private theorem runFuel_finite (ok : V.runFuel fuel s = some n) : ¬ L.ForeverSilent s := by
  induction fuel generalizing s with
  | zero => contradiction
  | succ k ih =>
    intro inf
    obtain ⟨q,first,rest⟩ := foreverSilent_inv inf
    exact ih (runFuel_step H first ok).2 rest

theorem runFuel_sound (ok : V.runFuel fuel s = some n) :
    ∃ sf, L.Star s E0 sf ∧ L.final_state sf n := by
  induction fuel generalizing s with
  | zero => contradiction
  | succ k ih =>
    rw [runFuel] at ok
    split at ok
    · cases ok
      exact ⟨_,.refl _,H.result_iff.mp (by assumption)⟩
    · split at ok <;> try contradiction
      next h =>
      obtain ⟨sf,path,final⟩ := ih ok
      exact ⟨sf,.step (H.sound h) path rfl,final⟩

private theorem runFuel_only (ok : V.runFuel fuel s = some n) {b : ProgramBehavior}
    (beh : StateBehaves L s b) : b = .Terminates E0 n := by
  cases beh with
  | state_terminates t sf r path final =>
    obtain ⟨rfl,k,done⟩ := runFuel_star H path ok
    cases k with
    | zero => contradiction
    | succ k =>
      simp only [runFuel,H.result_iff.mpr final,Option.some.injEq] at done
      rw [done]
  | state_diverges t sf path inf =>
    obtain ⟨_,k,done⟩ := runFuel_star H path ok
    exact (runFuel_finite H done inf).elim
  | state_reacts tr inf =>
    obtain ⟨sf,t,_,path,nonempty,_⟩ := foreverReactive_inv inf
    exact (nonempty (runFuel_star H path ok).1).elim
  | state_goes_wrong t sf path stuck nofinal =>
    obtain ⟨_,k,done⟩ := runFuel_star H path ok
    obtain ⟨q,more,final⟩ := runFuel_sound H done
    cases more with
    | refl => exact (nofinal _ final).elim
    | step h _ _ => exact (stuck _ _ h).elim

theorem run_correct (ok : V.run fuel = some n) (b : ProgramBehavior) :
    ProgramBehaves L b ↔ b = .Terminates E0 n := by
  obtain ⟨s,h,ok⟩ := Option.bind_eq_some_iff.mp ok
  constructor
  · intro beh
    cases beh with
    | program_goes_initially_wrong bad => exact (bad _ (H.start_iff.mp h)).elim
    | program_runs st _ initial steps =>
      cases h.symm.trans (H.start_iff.mpr initial)
      exact runFuel_only H ok steps
  · rintro rfl
    obtain ⟨sf,path,final⟩ := runFuel_sound H ok
    exact .program_runs s _ (H.start_iff.mp h) (.state_terminates E0 sf n path final)

end Evaluates
end LCC.ARM
