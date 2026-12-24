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
  | stringLimitExceeded
  | rejected (reason : Rejection)
  | executionFailed (error : ExecutionFailure)
  deriving Repr, DecidableEq

/-- Platform-observable process status associated with a typed completion. -/
def Completion.exitStatus : Completion → UInt32
  | .exited code => UInt32.ofNat (code.toNat % 256)
  | .allCompleted => 0
  | .undefinedBehavior | .preparationFailed _ => 126
  | .limitExceeded | .stringLimitExceeded | .rejected _ | .executionFailed _ => 1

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
      s!"interpreter trace level {trace} is unsupported; supported levels are 0, 1, and 2"

private def executionFailureMessage : ExecutionFailure → String
  | .unsupportedAllMode => "interpreter dispatched All mode to a single-path execution"
  | .selectionFailed => "interpreter could not select a successor state"

private def printPresentation (traceLevel : Nat) (context : Interp.RenderContext)
    (showStuck : Bool) (events : List Interp.PresentationEvent) : IO Unit := do
  let mut column := 0
  for event in events do
    let output := match event with
      | .stuck .. =>
          if showStuck then Interp.render_presentation_event_at column traceLevel context event
          else ""
      | _ => Interp.render_presentation_event_at column traceLevel context event
    match event with
    | .callback _ bytes =>
      (← IO.getStdout).write ⟨(bytes.toList.map fun c => c.toNat.toUInt8).toArray⟩
    | _ => unless output.isEmpty do IO.print output
    column := Interp.presentation_column_after column event output

private inductive CStringReadStatus : Type where
  | complete
  | boundExceeded
  | invalid
  deriving Repr, DecidableEq

/-- Classify a bounded C-string read without extending the configured bound.
    Reaching zero after valid non-NUL bytes is resource exhaustion; an invalid
    load remains a semantic callback failure. -/
private def classifyCStringWith (fuel : Nat) (loadByte : Int → Option Nat)
    (start : Int) : CStringReadStatus :=
  let rec loop : Nat → Int → CStringReadStatus
    | 0, _ => .boundExceeded
    | fuel + 1, offset =>
        match loadByte offset with
        | none => .invalid
        | some byte =>
            if byte = 0 then
              .complete
            else if byte < 256 then
              loop fuel (offset + 1)
            else
              .invalid
  loop fuel start

private def classifyCString (fuel : Nat) (memory : Mem) (block : Block)
    (offset : Ptrofs) : CStringReadStatus :=
  classifyCStringWith fuel (fun position => do
    let value ← Mem.load .Mint8unsigned memory block position
    match value with
    | .Vint byte => some byte.toNat
    | _ => none) (POfs.unsigned offset)

private def formatStringBoundExceeded (maxStringBytes : Nat) (name : String)
    (arguments : List Val) (memory : Mem) : Bool :=
  -- Only the format pointer controls whether upstream's callback can run.
  -- A failed `%s` argument read intentionally renders `<bad string>` and the
  -- callback continues, so it is not a process-level limit completion.
  match name, arguments with
  | "printf", .Vptr block offset :: _ =>
      classifyCString maxStringBytes memory block offset == .boundExceeded
  | _, _ => false

private def externalFormatStringBoundExceeded (maxStringBytes : Nat)
    (externalFunction : ExternalFunction) (arguments : List Val)
    (memory : Mem) : Bool :=
  match externalFunction with
  | .EF_external name _ =>
      formatStringBoundExceeded maxStringBytes name arguments memory
  | .EF_builtin name signature | .EF_runtime name signature =>
      match lookup_builtin_function name signature with
      | some _ => false
      | none => formatStringBoundExceeded maxStringBytes name arguments memory
  | _ => false

mutual
  private def stringLimitExprFuel : Csyntax.expr → Nat
    | .Eval .. | .Evar .. | .Esizeof .. | .Ealignof .. | .Eloc .. => 1
    | .Efield expression _ _ | .Evalof expression _ | .Ederef expression _
    | .Eaddrof expression _ | .Eunop _ expression _ | .Ecast expression _
    | .Epostincr _ expression _ | .Eparen expression _ _ =>
        stringLimitExprFuel expression + 1
    | .Ebinop _ left right _ | .Eseqand left right _ | .Eseqor left right _
    | .Eassign left right _ | .Eassignop _ left right _ _
    | .Ecomma left right _ =>
        max (stringLimitExprFuel left) (stringLimitExprFuel right) + 1
    | .Econdition condition ifTrue ifFalse _ =>
        max (stringLimitExprFuel condition)
          (max (stringLimitExprFuel ifTrue) (stringLimitExprFuel ifFalse)) + 1
    | .Ecall function arguments _ =>
        max (stringLimitExprFuel function) (stringLimitListFuel arguments) + 1
    | .Ebuiltin _ _ arguments _ => stringLimitListFuel arguments + 1

  private def stringLimitListFuel : Csyntax.exprlist → Nat
    | .Enil => 1
    | .Econs first rest =>
        max (stringLimitExprFuel first) (stringLimitListFuel rest) + 1
end

mutual
  /-- Inspect the already-recorded stuck expression for a bounded `printf`
      redex.  This mirrors callback discovery but never executes a callback or
      semantic transition. -/
  private def expressionStoppedAtStringLimit (maxStringBytes : Nat)
      (memory : Mem) : Nat → Csem.kind → Csyntax.expr → Bool
    | 0, _, _ => false
    | fuel + 1, kind, expression =>
        match kind, expression with
        | .LV, .Ederef operand _ | .LV, .Efield operand _ _ =>
            expressionStoppedAtStringLimit maxStringBytes memory fuel .RV operand
        | .RV, .Evalof operand _ | .RV, .Eaddrof operand _
        | .RV, .Epostincr _ operand _ =>
            expressionStoppedAtStringLimit maxStringBytes memory fuel .LV operand
        | .RV, .Eunop _ operand _ | .RV, .Ecast operand _
        | .RV, .Eparen operand _ _ | .RV, .Econdition operand _ _ _
        | .RV, .Eseqand operand _ _ | .RV, .Eseqor operand _ _
        | .RV, .Ecomma operand _ _ =>
            expressionStoppedAtStringLimit maxStringBytes memory fuel .RV operand
        | .RV, .Ebinop _ left right _ =>
            expressionStoppedAtStringLimit maxStringBytes memory fuel .RV left ||
              expressionStoppedAtStringLimit maxStringBytes memory fuel .RV right
        | .RV, .Eassign left right _ | .RV, .Eassignop _ left right _ _ =>
            expressionStoppedAtStringLimit maxStringBytes memory fuel .LV left ||
              expressionStoppedAtStringLimit maxStringBytes memory fuel .RV right
        | .RV, .Ecall function arguments _ =>
            expressionStoppedAtStringLimit maxStringBytes memory fuel .RV function ||
              argumentStoppedAtStringLimit maxStringBytes memory fuel arguments
        | .RV, .Ebuiltin externalFunction argumentTypes arguments _ =>
            match Cexec.is_val_list arguments with
            | none =>
                argumentStoppedAtStringLimit maxStringBytes memory fuel arguments
            | some values =>
                match Cexec.sem_cast_arguments values argumentTypes memory with
                | none => false
                | some arguments =>
                    externalFormatStringBoundExceeded maxStringBytes
                      externalFunction arguments memory
        | _, _ => false

  private def argumentStoppedAtStringLimit (maxStringBytes : Nat)
      (memory : Mem) : Nat → Csyntax.exprlist → Bool
    | 0, _ | _ + 1, .Enil => false
    | fuel + 1, .Econs first rest =>
        expressionStoppedAtStringLimit maxStringBytes memory fuel .RV first ||
          argumentStoppedAtStringLimit maxStringBytes memory fuel rest
end

private def stoppedAtStringLimit (maxStringBytes : Nat) : Csem.state → Bool
  | .Callstate (.External externalFunction _ _ _) arguments _ memory =>
      externalFormatStringBoundExceeded maxStringBytes externalFunction arguments memory
  | .ExprState _ expression _ _ memory =>
      expressionStoppedAtStringLimit maxStringBytes memory
        (stringLimitExprFuel expression) .RV expression
  | _ => false

private def reportSingleCompletion (stringLimitExceeded : Bool)
    (report : Interp.ExecutionReport) : Completion :=
  match report.status with
  | .terminated code => .exited code
  | .stuck => if stringLimitExceeded then .stringLimitExceeded else .undefinedBehavior
  | .fuelExhausted => .limitExceeded
  | .unsupportedAllMode => .executionFailed .unsupportedAllMode
  | .selectionFailed => .executionFailed .selectionFailed

private def reportAllCompletion (stringLimitExceeded : Bool)
    (report : Interp.AllRuntimeReport) : Completion :=
  match report.status with
  | .completed => .allCompleted
  | .stuck => if stringLimitExceeded then .stringLimitExceeded else .undefinedBehavior
  | .fuelExhausted => .limitExceeded

private def randomIndex (seed time successorCount : Nat) : Nat :=
  (seed + time * 1103515245 + 12345) % successorCount

private def finishSingle (config : Config) (context : Interp.RenderContext)
    (ordered : Interp.OrderedExecutionReport) : IO Completion := do
  let stringLimitExceeded :=
    ordered.report.status == .stuck &&
      stoppedAtStringLimit config.maxStringBytes ordered.report.state
  let completion := reportSingleCompletion stringLimitExceeded ordered.report
  printPresentation config.trace context (!stringLimitExceeded) ordered.presentation
  match completion with
  | .limitExceeded =>
      IO.eprintln s!"ERROR: interpreter execution fuel exhausted after {config.executionFuel} transitions"
  | .stringLimitExceeded =>
      IO.eprintln s!"ERROR: interpreter C-string byte limit exhausted after {config.maxStringBytes} bytes"
  | .executionFailed error => IO.eprintln s!"ERROR: {executionFailureMessage error}"
  | _ => pure ()
  pure completion

private def finishAll (config : Config) (context : Interp.RenderContext)
    (report : Interp.AllRuntimeReport) : IO Completion := do
  let stringLimitExceeded :=
    match report.status, report.stuck with
    | .stuck, some stuck =>
        stoppedAtStringLimit config.maxStringBytes stuck.state
    | _, _ => false
  let completion := reportAllCompletion stringLimitExceeded report
  printPresentation config.trace context (!stringLimitExceeded) report.presentation
  match completion with
  | .limitExceeded =>
      IO.eprintln s!"ERROR: interpreter execution fuel exhausted after {config.executionFuel} frontier levels"
  | .stringLimitExceeded =>
      IO.eprintln s!"ERROR: interpreter C-string byte limit exhausted after {config.maxStringBytes} bytes"
  | _ => pure ()
  pure completion

/-- Execute one already-translated Csyntax program and retain its typed
    completion.  Trace 0 emits callback stdout and fatal diagnostics, as in
    `Interp.ml`.  Trace 1 also emits observable events and termination.  Trace 2 additionally
    renders semantic states and reduction arrows.  Higher levels are rejected
    before preparation. -/
def runDetailed (config : Config) (program : Csyntax.program)
    (atoms : Atoms.Table) : IO Result := do
  if config.trace > 2 then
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
        let context : Interp.RenderContext :=
          { atom := Atoms.extern_atom atoms
            program := initial.program
            ge := initial.ge }
        match config.mode with
        | .First | .Random =>
            finishSingle config context <|
              Interp.explore_one_fuel_ordered config.executionFuel config.mode
                initial.ge callbacks initial.state initial.world
        | .All =>
            finishAll config context <|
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
#guard Completion.exitStatus (.rejected (.unsupportedTrace 3)) == 1
#guard Completion.exitStatus .stringLimitExceeded == 1
#guard classifyCStringWith 2 (fun offset =>
    if offset = 0 then some 'A'.toNat
    else if offset = 1 then some 'B'.toNat
    else some 0) 0 == .boundExceeded
#guard classifyCStringWith 3 (fun offset =>
    if offset = 0 then some 'A'.toNat
    else if offset = 1 then some 'B'.toNat
    else some 0) 0 == .complete
#guard classifyCStringWith 3 (fun offset =>
    if offset = 0 then some 'A'.toNat else none) 0 == .invalid

end InterpRuntime
end LCC
