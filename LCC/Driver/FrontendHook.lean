/-
  LCC — Lean C Compiler
  UNVERIFIED GLUE.  A standalone adapter over the ported C parser,
  elaborator and C2C translator, consumed by `LCC.Pipeline.FrontEnd`.

  The computational front end is kept in `Diagnostics.Diag`.  Only the
  callback adapter performs `IO`: it emits the buffered diagnostics and
  turns `Diagnostics.Abort` into the sentinel
  `IO.userError` expected by the executable driver.
-/
import LCC.Driver.Clflags
import LCC.Cparser.Parse
import LCC.Cparser.Elab
import LCC.Cfrontend.C2C

namespace LCC.Driver.FrontendHook

/-- The pure result retained until the `IO` boundary.  Keeping both complete
    frontend states preserves elaboration/debug effects and makes C2C's
    per-unit tables available without reconstructing either one. -/
structure Translation : Type where
  cAst : LCC.C.program
  csyntax : Csyntax.program
  /-- The complete elaborator state, retained for driver-side debug adapters
      that need the effects accumulated while producing `cAst`, including
      Cleanup's declaration removals replayed into its debug collector. -/
  elabState : Cparser.Elab.ElabState
  /-- Ordered scope effects emitted by the mandatory Unblock pass and replayed
      into C2C's debug collector. -/
  unblockEvents : List Cparser.Unblock.DebugEvent
  c2cState : Cfrontend.C2C.State

/-- Driver inputs read by the standalone frontend adapter.  Keeping this
    narrow avoids a dependency cycle with `LCC.Driver.Pipeline`. -/
structure Options : Type where
  flags : Clflags := Clflags.defaultFlags
  diagnostics : Cparser.Diagnostics.DiagState := {}
  deriving Inhabited

/-- The callback result shape consumed by `Pipeline.FrontEnd.parse`. -/
abbrev CallbackOutput : Type :=
  Csyntax.program × Atoms.Table × LCC.C2C.AtomTable

/-- Project the callback result directly from the state used by C2C. -/
def Translation.toCallbackOutput (translation : Translation) : CallbackOutput :=
  (translation.csyntax, translation.c2cState.atoms, translation.c2cState.decl_atom)

/-- Explicit counterpart of the process-global `Env.set_builtins
    C2C.builtins` performed by OCaml `Frontend.init`.  The resulting initial
    environment is shared by Elab and C2C, and Elab starts from the exact
    gensym counter consumed while constructing it. -/
def initialEnvironment : Cparser.Env.Initial × Cparser.Env.Gensym :=
  Id.run (StateT.run
    (Cparser.Env.set_builtins (m := StateT Cparser.Env.Gensym Id)
      Cfrontend.C2C.builtins) {})

/-- A transformed C program together with the scope events produced by the
    Unblock pass. -/
structure TransformResult : Type where
  program : LCC.C.program
  unblockEvents : List Cparser.Unblock.DebugEvent

private def runTotalPass {α : Type} (pass : LCC.C.program → α)
    (program : LCC.C.program) : Cparser.Diagnostics.Diag α := do
  let transformed := pass program
  Cparser.Diagnostics.check_errors
  pure transformed

private def runSwitchPass (supportUnstructured : Bool)
    (program : LCC.C.program) : Cparser.Diagnostics.Diag LCC.C.program := do
  let transformed ← Cparser.SwitchNorm.program supportUnstructured program
  Cparser.Diagnostics.check_errors
  pure transformed

/-- Debug-preserving counterpart of the exact `Parse.transform_program`
    configuration selected by `Frontend.parse_c_file`: Unblock is mandatory,
    followed by switch normalization, optional packed-structure and
    structure-passing emulations, and final alpha-renaming.

    OCaml numbers the fresh identifiers of all these passes with one global
    counter (`Env.fresh_ident`). So the counter which Unblock leaves is given
    to the packed-structure pass, and the one which that pass leaves to the
    structure-passing pass. Switch normalization and renaming create no
    identifiers. If each pass started again from zero, a temporary such as
    `_res` could get the name and number of a variable of the program. -/
def transformWithDebug (flags : Clflags) (initial : Cparser.Env.Initial)
    (elabState : Cparser.Elab.ElabState) (program : LCC.C.program) :
    Cparser.Diagnostics.Diag TransformResult := do
  let ((program, unblockEvents), gensym) := Cparser.Unblock.programWithGensym
    { initial := Cparser.Env.initial initial
      initialGensym := elabState.gensym
      option_g := flags.option_g }
    program
  Cparser.Diagnostics.check_errors
  let program ← runSwitchPass flags.option_funstructured_switch program
  let (program, gensym) ← if flags.option_fpacked_structs then
      runTotalPass (Cparser.PackedStructs.programWithGensym {} gensym) program
    else pure (program, gensym)
  let program ← if flags.option_fstruct_passing then
      runTotalPass (Cparser.StructPassing.programWithConfig { initialGensym := gensym }) program
    else pure program
  let program ← runTotalPass Cparser.Rename.program program
  pure { program, unblockEvents }

/-- Apply the exact removal callbacks retained by Elab's single Cleanup run.
    Keeping the stream in `ElabState` makes this a state-only handoff: the
    discarded declarations are neither reconstructed nor cleaned a second
    time. -/
private def replayElabCleanupRemovals
    (elabState : Cparser.Elab.ElabState) : Cparser.Elab.ElabState :=
  { elabState with
    debugState := Cparser.Cleanup.replayRemovalEvents
      elabState.cleanupRemovalEvents elabState.debugState }

/-- Pure composition of `Parse.preprocessed_file` and `C2C.convertProgram`.

    This follows the OCaml ordering: reset diagnostics, check and parse the
    preprocessed text, initialize the debug collector under `-g`, elaborate,
    replay Elab's retained Cleanup removals, checkpoint diagnostics, run the
    configured C-to-C emulations with their own checkpoints, checkpoint once
    more, then invoke C2C with the pragma hook installed by
    `CPragmas.initialize` in the OCaml driver. -/
def translate (flags : Clflags) (sourcename text : String) :
    Cparser.Diagnostics.Diag Translation := do
  Cparser.Diagnostics.reset
  let text ← match Cparser.Parse.check_preprocessed sourcename text with
    | .ok checked => pure checked
    | .error message => Cparser.Diagnostics.fatal_error_raw (message ++ "\n")
  let ast ← match Cparser.Parse.parse_string sourcename text with
    | .ok ast => pure ast
    | .error message => Cparser.Diagnostics.fatal_error_raw (message ++ "\n")
  let (initial, gensym) := initialEnvironment
  let debugState :=
    if flags.option_g then
      LCC.Debug.DebugInformation.init sourcename
        (LCC.Debug.DebugInformation.initial_state
          { builtin_typedefs := Cfrontend.C2C.builtins.builtin_typedefs })
    else
      LCC.Debug.DebugInformation.initial_state
  let (cAst, elabState) ← StateT.run (Cparser.Elab.elab_file ast)
    { initial, gensym, debugEnabled := flags.option_g, debugState }
  let elabState := replayElabCleanupRemovals elabState
  Cparser.Diagnostics.check_errors
  let transformed ← transformWithDebug flags initial elabState cAst
  Cparser.Diagnostics.check_errors
  let (csyntax, c2cState) ← StateT.run
    (Cfrontend.C2C.convertProgramWithDebugEvents initial
      Cfrontend.C2C.process_pragma transformed.unblockEvents transformed.program)
    { flags, debugState := elabState.debugState,
      attributeRegistry := elabState.attributeRegistry }
  pure
    { cAst := transformed.program
      csyntax
      elabState
      unblockEvents := transformed.unblockEvents
      c2cState }

/-- Pure, fully materialized result of one front-end invocation.  Existing
    buffered messages are cleared so reusing a driver option value cannot
    print diagnostics from an earlier compilation unit.  Warning policy,
    formatting, error limits, and every other diagnostics option are retained. -/
abbrev RunResult : Type :=
  Except Cparser.Diagnostics.Abort
    (Translation × Cparser.Diagnostics.DiagState)

def run (opts : Options) (sourcename text : String) : RunResult :=
  Cparser.Diagnostics.Diag.run (translate opts.flags sourcename text)
    { opts.diagnostics with messages := #[] }

/-- Render all front-end output in emission order.  A diagnostic checkpoint
    has already recorded and reset its own error summary; a direct fatal abort
    still has a positive counter, so it receives the summary that OCaml's
    top-level `Driver.main` prints when catching `Diagnostics.Abort`. -/
def diagnosticLines (result : RunResult) : List String :=
  let lines := Cparser.Diagnostics.Diag.renderedMessages result
  match result with
  | .error abort =>
      if abort.state.num_errors > 0 then
        lines ++ [Cparser.Diagnostics.summary_line abort.state.num_errors]
      else
        lines
  | .ok _ => lines

/-- The only diagnostic effect in the hook. -/
def emitDiagnostics (result : RunResult) : IO Unit := do
  let stderr ← IO.getStderr
  for line in diagnosticLines result do
    stderr.putStrLn line

/-- Sentinel thrown after frontend diagnostics have already been emitted.
    The executable driver maps this exact text to CompCert's exit status 2. -/
def frontEndErrorMessage : String := "lcc: front-end errors (already reported)"

/-- Optional success-side effects such as `-dparse` / `-dc` dumps.  The full
    translation, including C2C's `decl_atom`, is supplied so an integration
    can implement current dump semantics without this standalone module
    depending on a particular `Pipeline.writeDumps` signature. -/
abbrev DumpCallback : Type :=
  Options → String → Translation → IO Unit

/-- The independent hook's default: no success-side dump effects. -/
def noDumps : DumpCallback := fun _ _ _ => pure ()

/-- Effectful callback retaining the complete frontend translation for the
    executable pipeline and later debug-aware backend adapters. -/
def parseTranslationWith (dump : DumpCallback) (opts : Options)
    (sourcename : String) (text : String) :
    IO Translation := do
  let result := run opts sourcename text
  emitDiagnostics result
  match result with
  | .error _ => throw (IO.userError frontEndErrorMessage)
  | .ok (translation, _) => do
      dump opts sourcename translation
      pure translation

/-- Compatibility callback with the original tuple result.  The executable
    Pipeline uses `parseTranslationWith` so it does not discard debug state. -/
def parseWith (dump : DumpCallback) (opts : Options)
    (sourcename : String) (text : String) :
    IO CallbackOutput := do
  return (← parseTranslationWith dump opts sourcename text).toCallbackOutput

/-- Default exact-shape callback, with diagnostics as its only `IO` effect. -/
def parse : (opts : Options) → (sourcename : String) → (text : String) →
    IO CallbackOutput :=
  parseWith noDumps

/-- The standalone callback shape consumed by the executable pipeline. -/
structure FrontEnd : Type where
  parse : (opts : Options) → (sourcename : String) → (text : String) →
    IO Translation

/-- Package a caller-selected dump callback in the standalone hook structure. -/
def frontEndWith (dump : DumpCallback) : FrontEnd :=
  { parse := parseTranslationWith dump }

/-- Standalone hook with diagnostics as its only `IO` effect. -/
def frontEnd : FrontEnd := frontEndWith noDumps

/-- Short alias for callers that prefer the module's noun. -/
def hook : FrontEnd := frontEnd

/-! ## Focused checks -/

private def staticObjectResult : RunResult :=
  run {} "frontend-hook.c"
    "static int answer = 42; int main(void) { return answer; }"

-- The callback projection uses the exact atom and `decl_atom` tables filled
-- by C2C: the source spelling resolves and retains its `static` attribute.
#guard match staticObjectResult with
  | .ok (translation, diagnostics) =>
      let (_, atoms, declAtom) := translation.toCallbackOutput
      diagnostics.num_errors == 0 &&
        translation.elabState.debugState.file_name == "" &&
        translation.elabState.debugState.all_files.isEmpty &&
        match Atoms.lookup atoms "answer" with
        | some id => LCC.C2C.atom_is_static declAtom id
        | none => false
  | .error _ => false

private def debugOptions : Options :=
  { flags := { option_g := true } }

private def debugResult : RunResult :=
  run debugOptions "frontend-hook-debug.c"
    "int f(int x) { int y = x; return y; }"

-- Elab declarations, ordered Unblock scope events, and the collector after
-- C2C atom/layout callbacks all survive the single frontend pass.
#guard match debugResult with
  | .ok (translation, diagnostics) =>
      diagnostics.num_errors == 0 &&
        translation.elabState.debugState.file_name == "frontend-hook-debug.c" &&
        translation.elabState.debugState.all_files == ["frontend-hook-debug.c"] &&
        !translation.elabState.debugState.definitions.isEmpty &&
        !translation.unblockEvents.isEmpty &&
        translation.c2cState.debugState.file_name == "frontend-hook-debug.c" &&
        translation.c2cState.debugState.all_files == ["frontend-hook-debug.c"] &&
        !translation.c2cState.debugState.definitions.isEmpty
  | .error _ => false

private def hasDebugDefinition (name : String)
    (state : LCC.Debug.DebugInformation.State) : Bool :=
  state.definitions.any fun entry =>
    match entry.2 with
    | .GlobalVariable information => information.gvar_name == name
    | .Function information => information.fun_name == name

private def cleanupDebugResult : RunResult :=
  run debugOptions "frontend-hook-cleanup.c"
    "static int discarded; int retained = 42; int main(void) { return retained; }"

-- Cleanup's real removal stream is replayed once before Unblock/C2C.  The
-- discarded static must be absent from both retained collectors, while live
-- declarations survive; the preceding guard pins the ordered Unblock handoff.
#guard match cleanupDebugResult with
  | .ok (translation, diagnostics) =>
      diagnostics.num_errors == 0 &&
        (match translation.elabState.cleanupRemovalEvents with
        | [.globalDeclaration hidden, .globalDeclaration discarded] =>
            hidden.name == "__func__" && discarded.name == "discarded"
        | _ => false) &&
        !hasDebugDefinition "discarded" translation.elabState.debugState &&
        hasDebugDefinition "retained" translation.elabState.debugState &&
        hasDebugDefinition "main" translation.elabState.debugState &&
        !hasDebugDefinition "discarded" translation.c2cState.debugState &&
        hasDebugDefinition "retained" translation.c2cState.debugState &&
        hasDebugDefinition "main" translation.c2cState.debugState
  | .error _ => false

private def warningAsErrorOptions : Options :=
  { diagnostics := Cparser.Diagnostics.DiagState.werror {} }

private def warningAsErrorResult : RunResult :=
  run warningAsErrorOptions "frontend-hook-werror.c"
    "int main(void) { char *p = 1; return p != 0; }"

-- The driver's warning policy reaches Elab unchanged, and the abort retains
-- both the promoted warning and the checkpoint summary.
#guard match warningAsErrorResult with
  | .error _ =>
      let lines := diagnosticLines warningAsErrorResult
      lines.any (fun line => line.contains "error:" &&
        line.contains "-Werror,-Wint-conversion") &&
      lines.any (fun line => line.contains "1 error detected.")
  | .ok _ => false

end LCC.Driver.FrontendHook
