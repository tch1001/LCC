/-
  LCC — Lean C Compiler
  Executable IO boundary for the pure source interpreter in `Driver/Interp.lean`.

  The front end remains outside this module: callers supply the translated
  `Csyntax.program` and its atom table.  Expected interpreter failures are
  returned as typed completions rather than raised as generic IO exceptions.
-/

import LCC.Driver.Interp
import LCC.Cfrontend.Atoms

namespace LCC
namespace InterpRuntime

/-- Explicit limits and presentation choices for one interpreted source file. -/
structure Config : Type where
  executionFuel : Nat
  maxStringBytes : Nat
  mode : Interp.Mode
  trace : Nat
  deriving Repr, Inhabited

/-- Configuration requests that the current IO adapter cannot honor. -/
inductive Rejection : Type where
  | unsupportedTrace (trace : Nat)
  deriving Repr, DecidableEq

/-- An unexpected status returned by a mode-specific pure execution API. -/
inductive ExecutionFailure : Type where
  | unsupportedAllMode
  | selectionFailed
  deriving Repr, DecidableEq

/-- Typed process-level outcome of interpreting one source file. -/
inductive Completion : Type where
  | exited (code : Int32)
  | allCompleted
  | undefinedBehavior
  | preparationFailed (error : Interp.PreparationError)
  | limitExceeded
  | rejected (reason : Rejection)
  | executionFailed (error : ExecutionFailure)
  deriving Repr, DecidableEq

/-- Platform-observable process status associated with a typed completion. -/
def Completion.exitStatus : Completion → UInt32
  | .exited code => UInt32.ofNat (code.toNat % 256)
  | .allCompleted => 0
  | .undefinedBehavior | .preparationFailed _ => 126
  | .limitExceeded | .rejected _ | .executionFailed _ => 1

/-- Full adapter result.  The returned table includes the `%main%` atom used
    when the interpreter has to synthesize a standard entry-point wrapper. -/
structure Result : Type where
  completion : Completion
  atoms : Atoms.Table

private def preparationMessage (atoms : Atoms.Table) (program : Csyntax.program) :
    Interp.PreparationError → String
  | .noEntryFunction =>
      s!"ERROR: no entry function {Atoms.extern_atom atoms program.prog_main}()."
  | .wrongEntryType =>
      s!"ERROR: wrong type for entry function {Atoms.extern_atom atoms program.prog_main}()."
  | .worldMemoryUndefined => "ERROR: World memory state undefined"
  | .initialStateUndefined => "ERROR: Initial state undefined"

private def rejectionMessage : Rejection → String
  | .unsupportedTrace trace =>
      s!"interpreter trace level {trace} is unsupported; supported levels are 0 and 1"

private def executionFailureMessage : ExecutionFailure → String
  | .unsupportedAllMode => "interpreter dispatched All mode to a single-path execution"
  | .selectionFailed => "interpreter could not select a successor state"

private def printObservableEvent (atoms : Atoms.Table) (time : Nat)
    (event : Event) : IO Unit :=
  IO.println s!"Time {time}: observable event:\n{Interp.print_event (Atoms.extern_atom atoms) event}"

private def printStuckExpressions (atoms : Atoms.Table)
    (expressions : List Csyntax.expr) : IO Unit := do
  for expression in expressions do
    IO.println s!"Stuck subexpression:\n{PrintCsyntax.print_expr (Atoms.extern_atom atoms) expression}"

private def printPresentationEvent (atoms : Atoms.Table) :
    Interp.PresentationEvent → IO Unit
  | .state .. => pure ()
  | .callback _ output => IO.print output
  | .observable point event => printObservableEvent atoms point.time event
  | .selectedTransition .. => pure ()
  | .allTransition .. => pure ()
  | .terminated point code =>
      IO.println s!"Time {point.time}: program terminated (exit code = {I32.signed code})"
  | .stuck _ _ _ expressions => do
      printStuckExpressions atoms expressions
      IO.println "ERROR: Undefined behavior"

private def printPresentation (atoms : Atoms.Table)
    (events : List Interp.PresentationEvent) : IO Unit := do
  for event in events do
    printPresentationEvent atoms event

private def reportSingleCompletion (report : Interp.ExecutionReport) : Completion :=
  match report.status with
  | .terminated code => .exited code
  | .stuck => .undefinedBehavior
  | .fuelExhausted => .limitExceeded
  | .unsupportedAllMode => .executionFailed .unsupportedAllMode
  | .selectionFailed => .executionFailed .selectionFailed

private def reportAllCompletion (report : Interp.AllRuntimeReport) : Completion :=
  match report.status with
  | .completed => .allCompleted
  | .stuck => .undefinedBehavior
  | .fuelExhausted => .limitExceeded

private def randomIndex (seed time successorCount : Nat) : Nat :=
  (seed + time * 1103515245 + 12345) % successorCount

private def finishSingle (config : Config) (atoms : Atoms.Table)
    (ordered : Interp.OrderedExecutionReport) : IO Completion := do
  if config.trace = 0 then
    IO.print ordered.report.capturedOutput
  else
    printPresentation atoms ordered.presentation
  let completion := reportSingleCompletion ordered.report
  match completion with
  | .limitExceeded =>
      IO.eprintln s!"ERROR: interpreter execution fuel exhausted after {config.executionFuel} transitions"
  | .executionFailed error => IO.eprintln s!"ERROR: {executionFailureMessage error}"
  | _ => pure ()
  pure completion

private def finishAll (config : Config) (atoms : Atoms.Table)
    (report : Interp.AllRuntimeReport) : IO Completion := do
  if config.trace = 0 then
    IO.print report.capturedOutput
  else
    printPresentation atoms report.presentation
  let completion := reportAllCompletion report
  match completion with
  | .limitExceeded =>
      IO.eprintln s!"ERROR: interpreter execution fuel exhausted after {config.executionFuel} frontier levels"
  | _ => pure ()
  pure completion

/-- Execute one already-translated Csyntax program and retain its typed
    completion.  Trace 0 emits only captured program stdout.  Trace 1 also
    emits observable events and terminal diagnostics.  Higher levels are
    rejected before preparation because state rendering is not yet available. -/
def runDetailed (config : Config) (program : Csyntax.program)
    (atoms : Atoms.Table) : IO Result := do
  if config.trace > 1 then
    let rejection := Rejection.unsupportedTrace config.trace
    IO.eprintln s!"ERROR: {rejectionMessage rejection}"
    return { completion := .rejected rejection, atoms }
  let (generatedMainId, atoms) := Atoms.intern_string atoms "%main%"
  let seed ← if config.mode == .Random then IO.monoMsNow else pure 0
  let callbacks := Interp.sourceExecutionCallbacks config.maxStringBytes
    (randomIndex seed)
  let completion ← match Interp.prepareDetailed program generatedMainId with
    | .error error => do
        IO.eprintln (preparationMessage atoms program error)
        pure (.preparationFailed error)
    | .ok initial =>
        match config.mode with
        | .First | .Random =>
            finishSingle config atoms <|
              Interp.explore_one_fuel_ordered config.executionFuel config.mode
                initial.ge callbacks initial.state initial.world
        | .All =>
            finishAll config atoms <|
              Interp.explore_all_fuel_ocaml_early config.executionFuel initial.ge
                callbacks [{ id := 1, state := initial.state, world := initial.world }]
  pure { completion, atoms }

/-- Process-status adapter used by the executable driver.  Expected execution,
    limit, preparation, and feature failures never become generic exceptions. -/
def run (config : Config) (program : Csyntax.program)
    (atoms : Atoms.Table) : IO UInt32 := do
  pure (← runDetailed config program atoms).completion.exitStatus

#guard Completion.exitStatus (.exited (I32.repr (-1))) == 255
#guard Completion.exitStatus (.preparationFailed .noEntryFunction) == 126
#guard Completion.exitStatus (.rejected (.unsupportedTrace 2)) == 1

end InterpRuntime
end LCC
