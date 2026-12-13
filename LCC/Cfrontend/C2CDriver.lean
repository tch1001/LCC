/-
  Successful whole-unit conversion and exact Csem behavior for closed
  main bodies with the driver's initial declarations and debug events.
-/
import LCC.Cfrontend.C2CGlobals
import LCC.Driver.FrontendHook

namespace LCC.Cfrontend.C2CProof.Direct
open Cparser Ctypes Csyntax Driver.FrontendHook

variable {s : C.stmt} {u : Csyntax.statement} {last : C.location}
  {stamp : Nat} {loc : C.location} {r : Int32}

private theorem replay_one (event : Unblock.DebugEvent) (st : C2C.State)
    (d : Diagnostics.DiagState) :
    ∃ st', C2C.DebugCallbacks.replayUnblockEvent event st d = .ok (((), st'), d) ∧
      st'.flags = st.flags ∧ st'.atoms = st.atoms := by
  cases event <;> cases hg : st.flags.option_g <;>
    simp only [C2C.DebugCallbacks.replayUnblockEvent, C2C.DebugCallbacks.add_lvar_scope,
      C2C.DebugCallbacks.enter_function_scope, C2C.DebugCallbacks.enter_scope,
      C2C.runDebugCallback, bind, StateT.bind, Except.bind,
      StateT.get, get, getThe, MonadStateOf.get, pure, StateT.pure, Except.pure, hg] <;>
    exact ⟨_, rfl, rfl, rfl⟩

theorem replay_state (events : List Unblock.DebugEvent) (st : C2C.State)
    (d : Diagnostics.DiagState) :
    ∃ st', C2C.DebugCallbacks.replayUnblockEvents events st d = .ok (((), st'), d) ∧
      st'.flags = st.flags ∧ st'.atoms = st.atoms := by
  induction events generalizing st with
  | nil => exact ⟨_, rfl, rfl, rfl⟩
  | cons x xs ih =>
    obtain ⟨st₀, hx, hf, ha⟩ := replay_one x st d
    obtain ⟨st', hs, hf', ha'⟩ := ih st₀
    refine ⟨st', ?_, hf'.trans hf, ha'.trans ha⟩
    change (C2C.DebugCallbacks.replayUnblockEvent x >>= fun _ =>
      C2C.DebugCallbacks.replayUnblockEvents xs) st d = _
    rw [bind_ok hx]
    exact hs

theorem replay (events : List Unblock.DebugEvent) (st : C2C.State)
    (d : Diagnostics.DiagState) :
    ∃ st', C2C.DebugCallbacks.replayUnblockEvents events st d = .ok (((), st'), d) ∧
      st'.flags = st.flags :=
  (replay_state events st d).imp fun _ h => ⟨h.1, h.2.1⟩

/-- The full converter, starting at an arbitrary machine state. Only the
    main name and the syntax of the preload are constrained. -/
theorem convertWithPreload (h : StmtCorrect s u last) (init : Env.Initial)
    (hp : (Env.initial_declarations init).all prototype)
    (hook : C2C.PragmaHook) (events : List Unblock.DebugEvent)
    (stamp : Nat) (loc : C.location) (st : C2C.State)
    (hname : st.flags.main_function_name = "main") (d : Diagnostics.DiagState) :
    ∃ p st' defs, C2C.convertProgramWithDebugEvents init hook events (unit stamp loc s) st d =
        .ok ((p, st'), d.reset) ∧
      FunctionsOnly defs ∧ p.prog_defs = defs ++ [(p.prog_main, .Gfun (.Internal (entry u)))] := by
  obtain ⟨st₀, he, hf⟩ := replay events st d
  let st₁ := { st₀ with
                reserved_registers := [], stringNum := 0, decl_atom := C2C.emptyAtoms,
                stringTable := {}, wstringTable := {} }
  obtain ⟨ys, st₂, hc, hy, hr⟩ := cleanup_prototypes stamp loc s _ hp st₁
    ⟨by dsimp only [st₁]; rw [hf, hname], rfl, rfl⟩ d.reset
  obtain ⟨p, st', defs, ha, ht⟩ := afterCleanup_correct h hook stamp loc ys hy st₂ hr d.reset rfl
  refine ⟨p, st', defs, ?_, ht⟩
  unfold C2C.convertProgramWithDebugEvents
  rw [bind_ok he]
  change (C2C.cleanupGlobals (Env.initial_declarations init ++ unit stamp loc s)
    >>= afterCleanup hook) st₁ d.reset = _
  rw [bind_ok hc]
  exact ha

set_option maxRecDepth 4096 in
/-- Kernel check of the real preloaded environment constructed by
    Env.set_builtins. This test only inspects source syntax. -/
theorem driver_prototypes :
    (Env.initial_declarations initialEnvironment.1).all prototype = true := by
  rfl

/-- No success premise on the validator or the translator. The source
    condition is that the closed body returns a defined int. -/
theorem convertDriver_correct [ExternalCalls] (h : ClosedStmt s)
    (hv : CSemantics.evalProgram (unit stamp loc s) = some r)
    (events : List Unblock.DebugEvent) (st : C2C.State)
    (hname : st.flags.main_function_name = "main") (d : Diagnostics.DiagState) :
    ∃ p st', C2C.convertProgramWithDebugEvents initialEnvironment.1 C2C.process_pragma
        events (unit stamp loc s) st d = .ok ((p, st'), d.reset) ∧
      ∀ beh, ProgramBehaves (Csem.semantics p) beh ↔ beh = .Terminates E0 r := by
  obtain ⟨u, last, hu⟩ := h.correct
  obtain ⟨p, st', defs, hc, hf, hd⟩ := convertWithPreload hu _ driver_prototypes
    C2C.process_pragma events stamp loc st hname d
  obtain ⟨m, hm⟩ := entry_initial hf hd
  exact ⟨p, st', hc, Exits.program hm (hu.entry_exits (unit_eval.mp hv) _ m)⟩

/-- The validator accepts the same input and output as the production
    driver for every terminating program in this source grammar. -/
theorem checkedDriver_complete (h : ClosedStmt s)
    (hv : CSemantics.evalProgram (unit stamp loc s) = some r)
    (events : List Unblock.DebugEvent) (st : C2C.State)
    (hname : st.flags.main_function_name = "main") (d : Diagnostics.DiagState) :
    ∃ p st', checkedConvert initialEnvironment.1 events (unit stamp loc s) st d =
      some (p, st', d.reset, r) := by
  obtain ⟨u, last, hu⟩ := h.correct
  obtain ⟨p, st', defs, hc, hf, hd⟩ := convertWithPreload hu _ driver_prototypes
    C2C.process_pragma events stamp loc st hname d
  obtain ⟨m, hm⟩ := entry_initial hf hd
  refine ⟨p, st', checkedConvert_iff.mpr ⟨hc, validate_iff.mpr ⟨hv, ?_⟩⟩⟩
  cases hm with
  | initial_state_intro _ _ _ hmem hs hp ht =>
    unfold evalTarget Cexec.do_initial_state
    simp only [hmem, bind, Option.bind_some, hs, hp, ht, ↓reduceIte]
    exact hu.entry_eval (unit_eval.mp hv) _ m

/-- Discharge the validation premise for an actual driver trace. -/
theorem validate_driver {p : Csyntax.program} {events : List Unblock.DebugEvent}
    {st st' : C2C.State} {d d' : Diagnostics.DiagState}
    (h : ClosedStmt s) (hv : CSemantics.evalProgram (unit stamp loc s) = some r)
    (hname : st.flags.main_function_name = "main")
    (hc : C2C.convertProgramWithDebugEvents initialEnvironment.1 C2C.process_pragma
      events (unit stamp loc s) st d = .ok ((p, st'), d')) :
    validate (unit stamp loc s) p = some r := by
  obtain ⟨q, t, hq⟩ := checkedDriver_complete h hv events st hname d
  obtain ⟨he, hvalid⟩ := checkedConvert_iff.mp hq
  cases he.symm.trans hc
  exact hvalid

end LCC.Cfrontend.C2CProof.Direct
