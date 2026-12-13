/-
  Replay a requested Cminor trace. External events are checked against
  actual steps. Each volatile read can consume a different answer even if
  the requested address and chunk are identical.
-/
import LCC.Target.CminorBuiltins

namespace LCC.Target.Cminor

open LCC.Cminor

/-- A closed program may use the standard handlers but cannot invoke
    arbitrary external functions, unknown helpers or inline assembly. -/
def noOtherCalls (_ : genv) : Effects := fun _ _ _ _ _ _ => False

def inputFrom : Trace → VolatileInput
  | .Event_vload _ _ _ ev :: _ => fun _ _ _ => some ev
  | _ => fun _ _ _ => none

private theorem vload_replay {t : Target} {ge : Senv.T} {input : VolatileInput}
    {c : MemoryChunk} {m : Mem} {b : Block} {d : LCC.Ptrofs} {tr : Trace} {v : Val}
    (suffix : Trace) (h : vload t ge input c m b d = some (tr, v)) :
    vload t ge (inputFrom (tr ** suffix)) c m b d = some (tr, v) := by
  unfold vload at h ⊢
  split at h
  · rename_i hd
    rw [if_pos hd]
    split at h
    · rename_i hv
      rw [if_pos hv]
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨id, hi, ev, _, x, hx, he⟩ := h
      cases he
      simp [Eapp, inputFrom, hi, hx]
    · rename_i hv
      rw [if_neg hv]
      exact h
  · contradiction

private theorem event_replay {t : Target} {ge : Senv.T} {input : VolatileInput}
    {ef : ExternalFunction} {args : List Val} {m m' : Mem} {tr : Trace} {v : Val}
    (suffix : Trace) (h : eventHandler t ge input ef args m = some (tr, v, m')) :
    eventHandler t ge (inputFrom (tr ** suffix)) ef args m = some (tr, v, m') := by
  unfold eventHandler at h ⊢
  split <;> try exact h
  case h_5 => split at h <;> first | exact h | solve_by_elim
  rename_i c b d
  change (vload t ge input c m b d).bind _ = some _ at h
  obtain ⟨⟨_, _⟩, hl, he⟩ := Option.bind_eq_some_iff.mp h
  cases he
  exact Option.bind_eq_some_iff.mpr ⟨_, vload_replay suffix hl, rfl⟩

private theorem known_replay {t : Target} {name : String} {sg : Signature}
    {args : List Val} {m m' : Mem} {tr : Trace} {v : Val}
    (h : knownEffects t name sg (fun _ _ _ _ _ => False) args m tr v m') :
    runKnown t name sg args m = some (tr, v, m') := by
  cases hb : Builtins.lookup t name sg with
  | none => simp [knownEffects, hb] at h
  | some b =>
    simp only [knownEffects, hb] at h
    obtain ⟨hv, rfl, rfl⟩ := h
    simp [runKnown, hb, hv]

private theorem handler_replay {t : Target} {ge : genv}
    {ef : ExternalFunction} {args : List Val} {m m' : Mem} {tr : Trace} {v : Val}
    (suffix : Trace)
    (h : standardEffects t (Genv.to_senv ge) (noOtherCalls ge) ef args m tr v m') :
    standardHandler t (Genv.to_senv ge) (inputFrom (tr ** suffix)) ef args m =
      some (tr, v, m') := by
  cases ef <;> simp only [standardEffects, standardHandler] at h ⊢
  case EF_builtin | EF_runtime => exact known_replay h
  all_goals simp only [eventEffects, eventAction, memoryEffects, memoryAction,
    noOtherCalls, Bool.false_eq_true, ↓reduceIte] at h
  all_goals first
    | exact h
    | obtain ⟨input, he⟩ := h; exact event_replay suffix he

abbrev StepWith (t : Target) (other : genv → Effects) (ge : genv) :=
  step t (standardEffects t (Genv.to_senv ge) (other ge)) ge

def replayStep (t : Target) (ge : genv) (s : State) (expected : Trace) :
    Option (Trace × State) :=
  advance t ge (standardHandler t (Genv.to_senv ge) (inputFrom expected)) s

theorem replayStep_sound {t : Target} {ge : genv} {s next : State} {expected tr : Trace}
    (other : genv → Effects)
    (h : replayStep t ge s expected = some (tr, next)) : StepWith t other ge s tr next :=
  advance_sound (handles_standard t _ _ (other ge)) h

/-- If a closed step exists, the emitted trace followed by *any* suffix
    contains all information needed to replay that step. -/
theorem replayStep_complete {t : Target} {ge : genv} {s next : State} {tr : Trace}
    (suffix : Trace) (h : StepWith t noOtherCalls ge s tr next) :
    replayStep t ge s (tr ** suffix) = some (tr, next) := by
  unfold StepWith step at h
  unfold replayStep advance
  generalize hp : prepare t ge s = r at h ⊢
  cases h with
  | silent => rfl
  | external resume he =>
    simp [handler_replay suffix he]

private def finishReplay (s : State) (tr : Trace) : Option (Int32 × Mem) :=
  if tr = E0 then result s else none

private theorem finishReplay_iff {s : State} {tr : Trace} {n : Int32} {m : Mem} :
    finishReplay s tr = some (n, m) ↔ tr = E0 ∧ s = .Returnstate (Vint n) .Kstop m := by
  simp [finishReplay, result_iff]

/-- Check every output event, including the address and chunk of a volatile
    read. The answer is a hint. It cannot override a failed check. -/
def replay (t : Target) (ge : genv) : Nat → State → Trace → Option (Int32 × Mem)
  | 0, s, tr => finishReplay s tr
  | fuel + 1, s, tr =>
    match replayStep t ge s tr with
    | none => finishReplay s tr
    | some (emitted, next) =>
      let rest := tr.drop emitted.length
      if tr = emitted ** rest then replay t ge fuel next rest else none

theorem replay_sound {t : Target} {ge : genv} {s : State} {tr : Trace} {n : Int32}
    {m : Mem} {fuel : Nat} (other : genv → Effects)
    (h : replay t ge fuel s tr = some (n, m)) :
    Smallstep.Star (StepWith t other) ge s tr (.Returnstate (Vint n) .Kstop m) := by
  induction fuel generalizing s tr with
  | zero =>
    obtain ⟨rfl, rfl⟩ := finishReplay_iff.mp h
    exact .refl _
  | succ fuel ih =>
    simp only [replay] at h
    split at h
    · obtain ⟨rfl, rfl⟩ := finishReplay_iff.mp h
      exact .refl _
    · rename_i emitted next hs
      split at h
      · rename_i ht
        exact .step (replayStep_sound other hs) (ih h) ht
      · contradiction

theorem replay_complete {t : Target} {ge : genv} {s final : State} {tr : Trace}
    {n : Int32} {m : Mem}
    (h : Smallstep.Star (StepWith t noOtherCalls) ge s tr final)
    (hf : result final = some (n, m)) :
    ∃ fuel, replay t ge fuel s tr = some (n, m) := by
  induction h with
  | refl => exact ⟨0, by simp [replay, finishReplay, hf]⟩
  | @step s₁ s₂ s₃ tr₁ tr₂ tr hs _ ht ih =>
    obtain ⟨fuel, hr⟩ := ih hf
    refine ⟨fuel + 1, ?_⟩
    rw [replay, ht, replayStep_complete tr₂ hs]
    simp [Eapp, hr]

def replayProgram (t : Target) (p : program) (tr : Trace) (fuel : Nat) :
    Option (Int32 × Mem) :=
  (initial t p).bind fun s => replay t (Genv.globalenv p) fuel s tr

theorem replayProgram_sound {t : Target} {p : program} {tr : Trace} {fuel : Nat}
    {n : Int32} {m : Mem} (other : genv → Effects)
    (h : replayProgram t p tr fuel = some (n, m)) :
    ProgramBehaves (standardSemantics t other p) (.Terminates tr n) := by
  obtain ⟨s, hi, hr⟩ := Option.bind_eq_some_iff.mp h
  unfold standardSemantics withEffects Smallstep.Semantics.ofGenv
  refine .program_runs s _ hi ?_
  exact .state_terminates tr (State.Returnstate (Vint n) .Kstop m) n
    (replay_sound other hr) (FinalState.final_state_intro n m)

/-- Exact characterization of terminating closed behaviors. Completeness
    permits an arbitrary finite step count, including repeated reads with
    distinct values. No success is claimed on unsupported external actions. -/
theorem replayProgram_iff (t : Target) (p : program) (tr : Trace) (n : Int32) :
    (∃ fuel m, replayProgram t p tr fuel = some (n, m)) ↔
    ProgramBehaves (standardSemantics t noOtherCalls p) (.Terminates tr n) := by
  constructor
  · rintro ⟨_, _, h⟩
    exact replayProgram_sound noOtherCalls h
  · intro h
    cases h with
    | program_runs s _ hi hb =>
      cases hb with
      | state_terminates _ final _ hs hf =>
        change initial t p = some s at hi
        change FinalState final n at hf
        cases hf with
        | final_state_intro _ m =>
          obtain ⟨fuel, hr⟩ := replay_complete (t := t) (ge := Genv.globalenv p) hs
            (n := n) (m := m) rfl
          exact ⟨fuel, m, Option.bind_eq_some_iff.mpr ⟨s, hi, hr⟩⟩

theorem replayProgram_built [ExternalCalls] {p : program} {tr : Trace} {fuel : Nat}
    {n : Int32} {m : Mem} (h : replayProgram built p tr fuel = some (n, m)) :
    ProgramBehaves (LCC.Cminor.semantics p) (.Terminates tr n) := by
  rw [← standardSemantics_built]
  exact replayProgram_sound effectsBuilt h

private theorem replay_final (t : Target) (ge : genv) (n : Int32) (m : Mem) (fuel : Nat) :
    replay t ge fuel (.Returnstate (Vint n) .Kstop m) E0 = some (n, m) := by
  cases fuel <;> simp [replay, replayStep, advance, prepare, finishReplay, result]

theorem replay_more {t : Target} {ge : genv} {s : State} {tr : Trace} {fuel : Nat}
    {n : Int32} {m : Mem} (extra : Nat)
    (h : replay t ge fuel s tr = some (n, m)) :
    replay t ge (fuel + extra) s tr = some (n, m) := by
  induction fuel generalizing s tr with
  | zero =>
    obtain ⟨rfl, rfl⟩ := finishReplay_iff.mp h
    exact replay_final ..
  | succ fuel ih =>
    simp only [replay] at h
    split at h
    · obtain ⟨rfl, rfl⟩ := finishReplay_iff.mp h
      exact replay_final ..
    · rename_i emitted next hs
      split at h
      · rename_i ht
        rw [Nat.succ_add, replay, hs]
        simp only [if_pos ht]
        exact ih h
      · contradiction

theorem replayProgram_more {t : Target} {p : program} {tr : Trace} {fuel : Nat}
    {n : Int32} {m : Mem} (extra : Nat)
    (h : replayProgram t p tr fuel = some (n, m)) :
    replayProgram t p tr (fuel + extra) = some (n, m) := by
  obtain ⟨s, hi, hr⟩ := Option.bind_eq_some_iff.mp h
  exact Option.bind_eq_some_iff.mpr ⟨s, hi, replay_more extra hr⟩

/-- A given complete trace determines the return value of a closed run. -/
theorem closed_result_unique {t : Target} {p : program} {tr : Trace} {a b : Int32}
    (ha : ProgramBehaves (standardSemantics t noOtherCalls p) (.Terminates tr a))
    (hb : ProgramBehaves (standardSemantics t noOtherCalls p) (.Terminates tr b)) : a = b := by
  obtain ⟨i, ma, hi⟩ := (replayProgram_iff ..).mpr ha
  obtain ⟨j, mb, hj⟩ := (replayProgram_iff ..).mpr hb
  have hi' := replayProgram_more j hi
  have hj' := replayProgram_more i hj
  rw [Nat.add_comm] at hj'
  exact congrArg Prod.fst (Option.some.inj (hi'.symm.trans hj'))

end LCC.Target.Cminor
