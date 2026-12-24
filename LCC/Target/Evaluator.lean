/- Bounded evaluation of silent programs for any small-step semantics.

   A result returned by the evaluator is a theorem about the program: its
   only behavior is to terminate silently with that exit code. Running out of
   fuel, an external call or an undefined operation gives no result. -/
import LCC.Common.Behaviors
import LCC.Common.Values

namespace LCC.Target
open Smallstep

/-- Decidable checks of the arguments that calls pass to functions. -/
instance (v : Val) (x : Xtype) : Decidable (Val.has_argtype v x) := by
  cases v <;> cases x <;> simp only [Val.has_argtype] <;> infer_instance

instance decidableForall2 {A B : Type} {P : A → B → Prop} [∀ a b, Decidable (P a b)] :
    ∀ xs ys, Decidable (ListForall2 P xs ys)
  | [], [] => .isTrue .nil
  | [], _ :: _ | _ :: _, [] => .isFalse nofun
  | x :: xs, y :: ys =>
    if head : P x y then
      match decidableForall2 (P := P) xs ys with
      | .isTrue rest => .isTrue (.cons head rest)
      | .isFalse bad => .isFalse fun | .cons _ rest => bad rest
    else .isFalse fun | .cons first _ => head first

instance (vs : List Val) (xs : List Xtype) : Decidable (Val.has_argtype_list vs xs) :=
  inferInstanceAs (Decidable (ListForall2 _ _ _))

structure Evaluator (S : Type) where
  start : Option S
  result : S → Option Int32
  advance : S → Option S

namespace Evaluator

def runFuel {S : Type} (E : Evaluator S) : Nat → S → Option Int32
  | 0, _ => none
  | fuel + 1, s =>
    match E.result s with
    | some n => some n
    | none =>
      match E.advance s with
      | some s' => E.runFuel fuel s'
      | none => none

def run {S : Type} (E : Evaluator S) (fuel : Nat) : Option Int32 :=
  match E.start with
  | some s => E.runFuel fuel s
  | none => none

/-- The evaluator computes the initial state, the final states and, where it
    is defined, the only step of a semantics. -/
structure Valid (L : Semantics) (E : Evaluator L.State) : Prop where
  start_iff : ∀ {s}, E.start = some s ↔ L.initial_state s
  result_iff : ∀ {s n}, E.result s = some n ↔ L.final_state s n
  sound : ∀ {s s'}, E.advance s = some s' → L.step L.globalenv s E0 s'
  unique : ∀ {s s' t other}, E.advance s = some s' → L.step L.globalenv s t other →
    t = E0 ∧ other = s'
  running : ∀ {s t s'}, L.step L.globalenv s t s' → E.result s = none

namespace Valid
variable {L : Semantics} {E : Evaluator L.State} (h : Valid L E)
    {s s' : L.State} {fuel : Nat} {n : Int32} {t : Trace}
include h

private theorem step (first : L.step L.globalenv s t s')
    (ok : E.runFuel (fuel + 1) s = some n) : t = E0 ∧ E.runFuel fuel s' = some n := by
  simp only [runFuel, h.running first] at ok
  split at ok <;> try contradiction
  rename_i next eq
  obtain ⟨silent, rfl⟩ := h.unique eq first
  exact ⟨silent, ok⟩

private theorem star (steps : Star L.step L.globalenv s t s')
    (ok : E.runFuel fuel s = some n) : t = E0 ∧ ∃ k, E.runFuel k s' = some n := by
  induction steps generalizing fuel with
  | refl => exact ⟨rfl, fuel, ok⟩
  | step first _ tr ih =>
    cases fuel with
    | zero => contradiction
    | succ k =>
      obtain ⟨rfl, more⟩ := h.step first ok
      obtain ⟨rfl, rest⟩ := ih more
      exact ⟨tr, rest⟩

private theorem finite (ok : E.runFuel fuel s = some n) :
    ¬ForeverSilent L.step L.globalenv s := by
  induction fuel generalizing s with
  | zero => contradiction
  | succ k ih =>
    intro inf
    obtain ⟨q, first, rest⟩ := foreverSilent_inv inf
    exact ih (h.step first ok).2 rest

private theorem reaches (ok : E.runFuel fuel s = some n) :
    ∃ sf, Star L.step L.globalenv s E0 sf ∧ L.final_state sf n := by
  induction fuel generalizing s with
  | zero => contradiction
  | succ k ih =>
    rw [runFuel] at ok
    split at ok
    · cases ok
      exact ⟨_, .refl _, h.result_iff.mp (by assumption)⟩
    · split at ok <;> try contradiction
      obtain ⟨sf, path, final⟩ := ih ok
      exact ⟨sf, .step (h.sound (by assumption)) path rfl, final⟩

private theorem only (ok : E.runFuel fuel s = some n) {b : ProgramBehavior}
    (beh : StateBehaves L s b) : b = .Terminates E0 n := by
  cases beh with
  | state_terminates t sf r path final =>
    obtain ⟨rfl, k, done⟩ := h.star path ok
    cases k with
    | zero => contradiction
    | succ k =>
      simp only [runFuel, h.result_iff.mpr final, Option.some.injEq] at done
      rw [done]
  | state_diverges t sf path inf =>
    obtain ⟨_, k, done⟩ := h.star path ok
    exact (h.finite done inf).elim
  | state_reacts tr inf =>
    obtain ⟨sf, t, _, path, nonempty, _⟩ := foreverReactive_inv inf
    exact (nonempty (h.star path ok).1).elim
  | state_goes_wrong t sf path stuck nofinal =>
    obtain ⟨_, k, done⟩ := h.star path ok
    obtain ⟨q, more, final⟩ := h.reaches done
    cases more with
    | refl => exact (nofinal _ final).elim
    | step first _ _ => exact (stuck _ _ first).elim

/-- A computed result is the complete behavior of the program. -/
theorem run_correct (ok : E.run fuel = some n) (b : ProgramBehavior) :
    ProgramBehaves L b ↔ b = .Terminates E0 n := by
  unfold run at ok
  split at ok <;> try contradiction
  rename_i s eq
  constructor
  · intro beh
    cases beh with
    | program_goes_initially_wrong bad => exact (bad _ (h.start_iff.mp eq)).elim
    | program_runs st _ initial steps =>
      cases eq.symm.trans (h.start_iff.mpr initial)
      exact h.only ok steps
  · rintro rfl
    obtain ⟨sf, path, final⟩ := h.reaches ok
    exact .program_runs s _ (h.start_iff.mp eq) (.state_terminates E0 sf n path final)

end Valid
end Evaluator
end LCC.Target
