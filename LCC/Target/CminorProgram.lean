/-
  Program entry, target-parametric small-step semantics and a checked
  interpreter for completed runs without external actions.
-/
import LCC.Target.Globalenvs
import LCC.Target.CminorStep
import LCC.Common.Behaviors

namespace LCC.Target.Cminor

open LCC.Cminor

def initial (t : Target) (p : program) : Option State := do
  let ge := Genv.globalenv p
  let m ← t.initMem p
  let b ← Genv.find_symbol ge p.prog_main
  let fd ← Genv.find_funct_ptr ge b
  if t.cminorSig fd = signature_main then some (.Callstate fd [] .Kstop m) else none

theorem initial_iff (p : program) (s : State) :
    initial built p = some s ↔ InitialState p s := by
  simp only [initial, initMem_built, cminorSig_built, Option.bind_eq_bind, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨m, hm, b, hb, fd, hf, hs⟩
    split at hs <;> cases hs
    exact .initial_state_intro b fd m hm hb hf (by assumption)
  · intro h
    cases h with
    | initial_state_intro b fd m hm hb hf hs =>
      exact ⟨m, hm, b, hb, fd, hf, if_pos hs⟩

def step (t : Target) (effects : Effects) (ge : genv) (s : State) (tr : Trace) (next : State) :
    Prop := Completes effects (prepare t ge s) tr next

/-- The full semantics allows external calls to depend on the symbol
    environment, as in Cminor.Step. -/
def withEffects (t : Target) (effects : genv → Effects) (p : program) :
    Smallstep.Semantics :=
  Smallstep.Semantics.ofGenv (fun ge => step t (effects ge) ge)
    (fun s => initial t p = some s) FinalState (Genv.globalenv p)

def semantics (t : Target) (effects : Effects) (p : program) : Smallstep.Semantics :=
  withEffects t (fun _ => effects) p

/-- Equality at the semantics level also covers divergent, reactive and
    erroneous behaviors, with the same external-call instance. -/
theorem semantics_built [ExternalCalls] (p : program) :
    withEffects built effectsBuilt p = LCC.Cminor.semantics p := by
  have hstep : (fun ge => step built (effectsBuilt ge) ge) = LCC.Cminor.Step := by
    funext ge s tr next
    exact propext (prepare_iff ..)
  have hinit : (fun s => initial built p = some s) = InitialState p := by
    funext s
    exact propext (initial_iff ..)
  unfold withEffects LCC.Cminor.semantics
  rw [hstep, hinit]

def execute (t : Target) (p : program) (fuel : Nat) : Option (Int32 × Mem) :=
  (initial t p).bind (runSilent t (Genv.globalenv p) fuel)

theorem runSilent_star {t : Target} (effects : genv → Effects) (ge : genv) (fuel : Nat)
    (s : State) (n : Int32) (m : Mem) (h : runSilent t ge fuel s = some (n, m)) :
    Smallstep.Star (fun g => step t (effects g) g) ge s E0
      (.Returnstate (Vint n) .Kstop m) := by
  induction fuel generalizing s with
  | zero =>
    obtain rfl := (result_iff ..).mp h
    exact .refl _
  | succ fuel ih =>
    simp only [runSilent] at h
    split at h
    · rename_i next hp
      have hs : step t (effects ge) ge s E0 next := by
        unfold step
        rw [hp]
        exact .silent _
      exact .step hs (ih next h) rfl
    · obtain rfl := (result_iff ..).mp h
      exact .refl _

/-- A successful execution witnesses termination for *every* choice of
    external effects. No call is silently discharged by the interpreter. -/
theorem execute_sound {t : Target} (effects : genv → Effects) {p : program} {fuel : Nat}
    {n : Int32} {m : Mem} (h : execute t p fuel = some (n, m)) :
    ProgramBehaves (withEffects t effects p) (.Terminates E0 n) := by
  obtain ⟨s, hi, hr⟩ := Option.bind_eq_some_iff.mp h
  unfold withEffects Smallstep.Semantics.ofGenv
  refine .program_runs s _ hi ?_
  exact .state_terminates E0 (State.Returnstate (Vint n) .Kstop m) n
    (runSilent_star effects (Genv.globalenv p) fuel s n m hr) (FinalState.final_state_intro n m)

theorem execute_built [ExternalCalls] {p : program} {fuel : Nat} {n : Int32} {m : Mem}
    (h : execute built p fuel = some (n, m)) :
    ProgramBehaves (LCC.Cminor.semantics p) (.Terminates E0 n) := by
  rw [← semantics_built]
  exact execute_sound effectsBuilt h

end LCC.Target.Cminor
