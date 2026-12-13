/-
  External actions for the target-parametric Cminor stepper. Handlers can
  emit a trace and change memory. Unhandled actions suspend execution.
-/
import LCC.Target.CminorProgram
import LCC.Target.ExternalMemory

namespace LCC.Target.Cminor

open LCC.Cminor ExternalMemory

abbrev Handler := ExternalFunction → List Val → Mem → Option (Trace × Val × Mem)

def Handles (effects : Effects) (handler : Handler) : Prop :=
  ∀ ef args m tr v m', handler ef args m = some (tr, v, m') → effects ef args m tr v m'

def memoryAction : ExternalFunction → Bool
  | .EF_malloc | .EF_free | .EF_memcpy .. | .EF_debug .. => true
  | _ => false

def memoryHandler (t : Target) : Handler
  | .EF_malloc, [v], m => (malloc t m v).map (fun r => (E0, r))
  | .EF_free, [v], m => (release t m v).map (fun m' => (E0, Vundef, m'))
  | .EF_memcpy n al, [Vptr bd d, Vptr bs s], m =>
    (copy t n al m bd d bs s).map (fun m' => (E0, Vundef, m'))
  | .EF_debug .., _, m => some (E0, Vundef, m)
  | _, _, _ => none

/-- Standard memory and debug calls have fixed semantics. Other actions use
    the relation supplied by the caller. -/
def memoryEffects (t : Target) (other : Effects) : Effects :=
  fun ef args m tr v m' =>
    if memoryAction ef then memoryHandler t ef args m = some (tr, v, m')
    else other ef args m tr v m'

theorem handles_memory (t : Target) (other : Effects) :
    Handles (memoryEffects t other) (memoryHandler t) := by
  intro ef args m tr v m' h
  unfold memoryEffects
  split
  · exact h
  · rename_i he
    cases ef <;> simp [memoryAction, memoryHandler] at he h

theorem handles_built [ExternalCalls] (ge : genv) :
    Handles (effectsBuilt ge) (memoryHandler built) := by
  intro ef args m tr v m' h
  unfold memoryHandler at h
  split at h
  · obtain ⟨⟨r, m₁⟩, hr, he⟩ := Option.map_eq_some_iff.mp h
    cases he
    exact (malloc_built _ _ _ _ _).mp hr
  · obtain ⟨m₁, hr, he⟩ := Option.map_eq_some_iff.mp h
    cases he
    exact (release_built _ _ _ _).mp hr
  · obtain ⟨m₁, hr, he⟩ := Option.map_eq_some_iff.mp h
    cases he
    exact (copy_built _ _ _ _ _ _ _ _ _).mp hr
  · cases h
    exact ExtcallDebugSem.intro _ _
  · contradiction

theorem memoryEffects_built [ExternalCalls] (ge : genv) :
    memoryEffects built (effectsBuilt ge) = effectsBuilt ge := by
  funext ef args m tr v m'
  apply propext
  unfold memoryEffects
  split
  · rename_i ok
    refine ⟨handles_built ge _ _ _ _ _ _, ?_⟩
    intro h
    unfold effectsBuilt at h
    cases ef <;> simp only [memoryAction] at ok <;> try contradiction
    case EF_malloc =>
      change ExtcallMallocSem _ _ _ _ _ _ at h
      cases h with
      | intro sz m m₁ b m₂ ha hs =>
        have hr := (malloc_built (Genv.to_senv ge) _ _ _ _).mpr
          (.intro sz _ _ _ _ ha hs)
        simp only [memoryHandler, hr]
        rfl
    case EF_free =>
      change ExtcallFreeSem _ _ _ _ _ _ at h
      cases h with
      | null =>
        have hr := (release_built (Genv.to_senv ge) _ _ _).mpr (.null m)
        simp only [memoryHandler, hr]
        rfl
      | ptr b d sz m m₁ hl hf =>
        have hr := (release_built (Genv.to_senv ge) _ _ _).mpr (.ptr b d sz _ _ hl hf)
        simp only [memoryHandler, hr]
        rfl
    case EF_memcpy n al =>
      change ExtcallMemcpySem n al _ _ _ _ _ _ at h
      cases h with
      | intro bd d bs s m bytes m₁ ha hn hal hs hd hsep hl hw =>
        have hr := (copy_built (Genv.to_senv ge) n al _ _ bd d bs s).mpr
          (.intro bd d bs s _ bytes _ ha hn hal hs hd hsep hl hw)
        simp only [memoryHandler, hr]
        rfl
    case EF_debug =>
      change ExtcallDebugSem _ _ _ _ _ _ at h
      cases h
      rfl
  · exact Iff.rfl

/-- A step with a handler exposes exactly the trace it produced. -/
def advance (t : Target) (ge : genv) (handler : Handler) (s : State) :
    Option (Trace × State) :=
  match prepare t ge s with
  | none => none
  | some (.silent next) => some (E0, next)
  | some (.external ef args m resume) => do
    let (tr,v,m') ← handler ef args m
    some (tr, resume v m')

theorem advance_sound {t : Target} {ge : genv} {effects : Effects} {handler : Handler}
    (ok : Handles effects handler) {s : State} {tr : Trace} {next : State}
    (h : advance t ge handler s = some (tr, next)) :
    step t effects ge s tr next := by
  unfold advance at h
  unfold step
  split at h
  · contradiction
  · rename_i _ hp
    rw [hp]
    cases h
    exact .silent _
  · rename_i ef args m resume hp
    rw [hp]
    obtain ⟨⟨tr', v, m'⟩, hr, he⟩ := Option.bind_eq_some_iff.mp h
    cases he
    exact .external resume (ok _ _ _ _ _ _ hr)

private def finish (s : State) : Option (Trace × Int32 × Mem) :=
  (result s).map (fun r => (E0, r))

private theorem finish_iff (s : State) (tr : Trace) (n : Int32) (m : Mem) :
    finish s = some (tr, n, m) ↔ tr = E0 ∧ s = .Returnstate (Vint n) .Kstop m := by
  constructor
  · intro h
    obtain ⟨⟨_, _⟩, hr, he⟩ := Option.map_eq_some_iff.mp h
    cases he
    exact ⟨rfl, (result_iff ..).mp hr⟩
  · rintro ⟨rfl, rfl⟩; rfl

def runWith (t : Target) (ge : genv) (handler : Handler) :
    Nat → State → Option (Trace × Int32 × Mem)
  | 0, s => finish s
  | fuel + 1, s =>
    match advance t ge handler s with
    | none => finish s
    | some (tr, next) => do
      let (rest, out) ← runWith t ge handler fuel next
      some (tr ** rest, out)

theorem runWith_star {t : Target} {effects : genv → Effects} {ge : genv}
    {handler : Handler} (ok : Handles (effects ge) handler)
    {fuel : Nat} {s : State} {tr : Trace} {n : Int32} {m : Mem}
    (h : runWith t ge handler fuel s = some (tr, n, m)) :
    Smallstep.Star (fun g => step t (effects g) g) ge s tr
      (.Returnstate (Vint n) .Kstop m) := by
  induction fuel generalizing s tr with
  | zero =>
    obtain ⟨rfl, rfl⟩ := (finish_iff ..).mp h
    exact .refl _
  | succ fuel ih =>
    simp only [runWith] at h
    split at h
    · obtain ⟨rfl, rfl⟩ := (finish_iff ..).mp h
      exact .refl _
    · rename_i tr₁ next hs
      obtain ⟨⟨rest, n', m'⟩, hr, he⟩ := Option.bind_eq_some_iff.mp h
      cases he
      exact .step (advance_sound ok hs) (ih hr) rfl

def executeWith (t : Target) (p : program) (handler : Handler) (fuel : Nat) :
    Option (Trace × Int32 × Mem) :=
  (initial t p).bind (runWith t (Genv.globalenv p) handler fuel)

/-- The callback obligation is one-way, since handlers may decline an
    action. Every returned trace, value and memory must be allowed. -/
theorem executeWith_sound {t : Target} {p : program} {effects : genv → Effects}
    {handler : Handler} (ok : Handles (effects (Genv.globalenv p)) handler)
    {fuel : Nat} {tr : Trace} {n : Int32} {m : Mem}
    (h : executeWith t p handler fuel = some (tr, n, m)) :
    ProgramBehaves (withEffects t effects p) (.Terminates tr n) := by
  obtain ⟨s, hi, hr⟩ := Option.bind_eq_some_iff.mp h
  unfold withEffects Smallstep.Semantics.ofGenv
  refine .program_runs s _ hi ?_
  exact .state_terminates tr (State.Returnstate (Vint n) .Kstop m) n
    (runWith_star (effects := effects) ok hr) (FinalState.final_state_intro n m)

def executeMemory (t : Target) (p : program) (fuel : Nat) : Option (Trace × Int32 × Mem) :=
  executeWith t p (memoryHandler t) fuel

theorem executeMemory_sound {t : Target} {p : program} (other : genv → Effects)
    {fuel : Nat} {tr : Trace} {n : Int32} {m : Mem}
    (h : executeMemory t p fuel = some (tr, n, m)) :
    ProgramBehaves (withEffects t (fun ge => memoryEffects t (other ge)) p)
      (.Terminates tr n) :=
  executeWith_sound (effects := fun ge => memoryEffects t (other ge))
    (handles_memory t _) h

theorem executeMemory_built [ExternalCalls] {p : program} {fuel : Nat}
    {tr : Trace} {n : Int32} {m : Mem}
    (h : executeMemory built p fuel = some (tr, n, m)) :
    ProgramBehaves (LCC.Cminor.semantics p) (.Terminates tr n) := by
  rw [← semantics_built]
  exact executeWith_sound (effects := effectsBuilt) (handles_built _) h

end LCC.Target.Cminor
