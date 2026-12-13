/-
  Standard memory operations, annotations and volatile accesses in a
  single handler. Unsupported external functions have no implicit result.
-/
import LCC.Target.CminorEffects
import LCC.Target.Volatile

namespace LCC.Target.Cminor

open LCC.Cminor EventValues

def eventAction : ExternalFunction → Bool
  | .EF_annot .. | .EF_annot_val .. | .EF_vload .. | .EF_vstore .. => true
  | _ => false

def eventHandler (t : Target) (ge : Senv.T) (input : VolatileInput) : Handler
  | .EF_annot _ text ts, vs, m => do
    let args ← encodeArgs t ge ts vs
    some ([.Event_annot text args], Vundef, m)
  | .EF_annot_val _ text ty, [v], m => do
    let arg ← encode t ge ty v
    some ([.Event_annot text [arg]], v, m)
  | .EF_vload c, [Vptr b d], m => do
    let (tr,v) ← vload t ge input c m b d
    some (tr, v, m)
  | .EF_vstore c, [Vptr b d, v], m => do
    let (tr,m') ← vstore t ge c m b d v
    some (tr, Vundef, m')
  | ef, vs, m => memoryHandler t ef vs m

def eventEffects (t : Target) (ge : Senv.T) (other : Effects) : Effects :=
  fun ef args m tr v m' =>
    if eventAction ef then
      ∃ input, eventHandler t ge input ef args m = some (tr, v, m')
    else memoryEffects t other ef args m tr v m'

theorem handles_events (t : Target) (ge : Senv.T) (input : VolatileInput) (other : Effects) :
    Handles (eventEffects t ge other) (eventHandler t ge input) := by
  intro ef args m tr v m' h
  unfold eventEffects
  split
  · exact ⟨input, h⟩
  · rename_i he
    apply handles_memory
    cases ef <;> simp [eventAction, eventHandler] at he h <;> exact h

theorem eventHandler_built [ExternalCalls] (ge : genv) (input : VolatileInput) :
    Handles (effectsBuilt ge) (eventHandler built (Genv.to_senv ge) input) := by
  intro ef args m tr v m' h
  unfold eventHandler at h
  split at h
  · obtain ⟨es, hs, he⟩ := Option.bind_eq_some_iff.mp h
    cases he
    exact ExtcallAnnotSem.intro _ _ es ((encodeArgs_built ..).mp hs)
  · obtain ⟨ev, hv, he⟩ := Option.bind_eq_some_iff.mp h
    cases he
    exact ExtcallAnnotValSem.intro _ _ ev (encode_built.mp hv)
  · obtain ⟨⟨_, _⟩, hl, he⟩ := Option.bind_eq_some_iff.mp h
    cases he
    exact VolatileLoadSem.intro _ _ _ _ _ (vload_sound hl)
  · obtain ⟨⟨_, _⟩, hs, he⟩ := Option.bind_eq_some_iff.mp h
    cases he
    exact VolatileStoreSem.intro _ _ _ _ _ _ (vstore_built.mp hs)
  · exact handles_built ge _ _ _ _ _ _ h

theorem eventEffects_built [ExternalCalls] (ge : genv) :
    eventEffects built (Genv.to_senv ge) (effectsBuilt ge) = effectsBuilt ge := by
  funext ef args m tr v m'
  apply propext
  unfold eventEffects
  rw [memoryEffects_built]
  split
  · rename_i tag
    constructor
    · rintro ⟨input, h⟩
      exact eventHandler_built ge input _ _ _ _ _ _ h
    · intro h
      unfold effectsBuilt at h
      cases ef <;> simp only [eventAction] at tag <;> try contradiction
      case EF_annot _ text ts =>
        change ExtcallAnnotSem text ts _ _ _ _ _ _ at h
        cases h with
        | intro es hs =>
          exact ⟨fun _ _ _ => none, by simp [eventHandler, (encodeArgs_built ..).mpr hs]⟩
      case EF_annot_val _ text ty =>
        change ExtcallAnnotValSem text ty _ _ _ _ _ _ at h
        cases h with
        | intro v m ev he =>
          exact ⟨fun _ _ _ => none, by simp [eventHandler, encode_built.mpr he]⟩
      case EF_vload c =>
        change VolatileLoadSem c _ _ _ _ _ _ at h
        cases h with
        | intro b d m tr v hl =>
          obtain ⟨input, h⟩ := vload_built.mpr hl
          exact ⟨input, by simp [eventHandler, h]⟩
      case EF_vstore c =>
        change VolatileStoreSem c _ _ _ _ _ _ at h
        cases h with
        | intro b d m v tr m' hs =>
          exact ⟨fun _ _ _ => none, by simp [eventHandler, vstore_built.mpr hs]⟩
  · exact Iff.rfl

def executeEvents (t : Target) (p : program) (input : VolatileInput) (fuel : Nat) :
    Option (Trace × Int32 × Mem) :=
  executeWith t p (eventHandler t (Genv.to_senv (Genv.globalenv p)) input) fuel

theorem executeEvents_sound {t : Target} {p : program} {input : VolatileInput}
    (other : genv → Effects) {fuel : Nat} {tr : Trace} {n : Int32} {m : Mem}
    (h : executeEvents t p input fuel = some (tr, n, m)) :
    ProgramBehaves (withEffects t (fun ge => eventEffects t (Genv.to_senv ge) (other ge)) p)
      (.Terminates tr n) :=
  executeWith_sound (effects := fun ge => eventEffects t (Genv.to_senv ge) (other ge))
    (handles_events t _ input _) h

theorem executeEvents_built [ExternalCalls] {p : program} {input : VolatileInput}
    {fuel : Nat} {tr : Trace} {n : Int32} {m : Mem}
    (h : executeEvents built p input fuel = some (tr, n, m)) :
    ProgramBehaves (LCC.Cminor.semantics p) (.Terminates tr n) := by
  rw [← semantics_built]
  exact executeWith_sound (effects := effectsBuilt) (eventHandler_built _ input) h

end LCC.Target.Cminor
