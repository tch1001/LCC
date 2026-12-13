/-
  Connect known builtins, primitive external actions and runtime helpers to
  Cminor execution. Only exact name/signature matches are handled locally.
-/
import LCC.Target.Builtins
import LCC.Target.CminorEvents

namespace LCC.Target.Cminor

open LCC.Cminor

/-- Distinguish an unknown function (handled by the external relation)
    from an undefined known operation (cannot fall through). -/
def knownEffects (t : Target) (name : String) (sg : Signature)
    (other : List Val → Mem → Trace → Val → Mem → Prop) :
    List Val → Mem → Trace → Val → Mem → Prop :=
  match Builtins.lookup t name sg with
  | none => other
  | some b => fun args m tr v m' => b.eval args = some v ∧ tr = E0 ∧ m' = m

def runKnown (t : Target) (name : String) (sg : Signature) (args : List Val) (m : Mem) :
    Option (Trace × Val × Mem) := do
  let b ← Builtins.lookup t name sg
  let v ← b.eval args
  some (E0, v, m)

theorem runKnown_sound {t : Target} {name : String} {sg : Signature}
    {args : List Val} {m m' : Mem} {tr : Trace} {v : Val}
    (other : List Val → Mem → Trace → Val → Mem → Prop)
    (h : runKnown t name sg args m = some (tr, v, m')) :
    knownEffects t name sg other args m tr v m' := by
  simp only [runKnown, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨b, hb, v', hv, he⟩ := h
  cases he
  unfold knownEffects
  rw [hb]
  exact ⟨hv, rfl, rfl⟩

theorem knownEffects_built [ExternalCalls] (ge : Senv.T) (name : String) (sg : Signature) :
    knownEffects built name sg (builtin_or_external_sem name sg ge) =
      builtin_or_external_sem name sg ge := by
  unfold knownEffects
  rw [Builtins.lookup_built]
  cases hb : lookup_builtin_function name sg with
  | none => rfl
  | some b =>
    funext args m tr v m'
    apply propext
    simp only [builtin_or_external_sem, hb, Option.map_some, Builtins.eval_built]
    constructor
    · rintro ⟨hv, rfl, rfl⟩
      exact .intro _ _ _ hv
    · intro h
      cases h
      exact ⟨by assumption, rfl, rfl⟩

def standardEffects (t : Target) (ge : Senv.T) (other : Effects) : Effects := fun ef =>
  match ef with
  | .EF_builtin name sg | .EF_runtime name sg => knownEffects t name sg (other ef)
  | _ => eventEffects t ge other ef

def standardHandler (t : Target) (ge : Senv.T) (input : VolatileInput) : Handler := fun ef =>
  match ef with
  | .EF_builtin name sg | .EF_runtime name sg => runKnown t name sg
  | _ => eventHandler t ge input ef

theorem handles_standard (t : Target) (ge : Senv.T) (input : VolatileInput) (other : Effects) :
    Handles (standardEffects t ge other) (standardHandler t ge input) := by
  intro ef args m tr v m' h
  cases ef <;> simp only [standardEffects, standardHandler] at h ⊢
  case EF_builtin | EF_runtime => exact runKnown_sound _ h
  all_goals exact handles_events t ge input other _ _ _ _ _ _ h

theorem standardEffects_built [ExternalCalls] (ge : genv) :
    standardEffects built (Genv.to_senv ge) (effectsBuilt ge) = effectsBuilt ge := by
  funext ef
  unfold standardEffects
  rw [eventEffects_built]
  cases ef <;> try rfl
  case EF_builtin name sg | EF_runtime name sg => exact knownEffects_built _ name sg

/-- All standard action families, with a caller-selected relation for
    unknown functions, ordinary external calls and inline assembly. -/
def standardSemantics (t : Target) (other : genv → Effects) (p : program) :
    Smallstep.Semantics :=
  withEffects t (fun ge => standardEffects t (Genv.to_senv ge) (other ge)) p

theorem standardSemantics_built [ExternalCalls] (p : program) :
    standardSemantics built effectsBuilt p = LCC.Cminor.semantics p := by
  simp only [standardSemantics, standardEffects_built, semantics_built]

def executeStandard (t : Target) (p : program) (input : VolatileInput) (fuel : Nat) :
    Option (Trace × Int32 × Mem) :=
  executeWith t p (standardHandler t (Genv.to_senv (Genv.globalenv p)) input) fuel

theorem executeStandard_sound {t : Target} {p : program} {input : VolatileInput}
    (other : genv → Effects) {fuel : Nat} {tr : Trace} {n : Int32} {m : Mem}
    (h : executeStandard t p input fuel = some (tr, n, m)) :
    ProgramBehaves (standardSemantics t other p) (.Terminates tr n) :=
  executeWith_sound (effects := fun ge => standardEffects t (Genv.to_senv ge) (other ge))
    (handles_standard t _ input _) h

theorem executeStandard_built [ExternalCalls] {p : program} {input : VolatileInput}
    {fuel : Nat} {tr : Trace} {n : Int32} {m : Mem}
    (h : executeStandard built p input fuel = some (tr, n, m)) :
    ProgramBehaves (LCC.Cminor.semantics p) (.Terminates tr n) := by
  rw [← standardSemantics_built]
  exact executeStandard_sound effectsBuilt h

end LCC.Target.Cminor
