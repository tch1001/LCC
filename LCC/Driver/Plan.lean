/-
  LCC — Lean C Compiler
  A bounded IO boundary for the pure schedule in `Driver.lean`.

  The callbacks deliberately receive resolved paths rather than raw
  `Artifact` values.  This keeps temporary-file allocation and the
  stdout/file distinction in one small runtime layer while leaving the
  compiler-specific callbacks pure from the driver's point of view.
-/
import LCC.Driver.Driver

namespace LCC.Driver

/-! ## Resolved callback paths -/

/-- A file artifact after the runtime has assigned its concrete path. -/
structure FileArtifact : Type where
  artifact : Artifact
  path : System.FilePath
deriving Repr

/-- Preprocessing may write to stdout; every later phase needs a file. -/
inductive PreprocessOutput : Type where
  | stdout
  | file (output : FileArtifact)
deriving Repr

/-- Link inputs after generated artifacts have been resolved to paths. -/
inductive LinkInputPath : Type where
  | artifact (file : FileArtifact)
  | argument (text : String)
deriving Repr

/-- Runtime callbacks for the five observable driver phases. -/
structure PlanExecutor : Type where
  preprocess : String → PreprocessOutput → IO Unit
  compileC : String → FileArtifact → FileArtifact → IO Unit
  interpret : String → FileArtifact → IO Unit
  assemble : FileArtifact → FileArtifact → IO Unit
  link : FileArtifact → List LinkInputPath → IO Unit

private def artifactDescription : Artifact → String
  | .stdout => "stdout"
  | .named path => s!"named '{path}'"
  | .temporary identity suffix => s!"temporary {identity} '{suffix}'"

private def fileArtifact (artifact : Artifact) (path : String) : FileArtifact :=
  { artifact := artifact, path := System.FilePath.mk path }

private def inputIsAvailable' (available : List Artifact) : Artifact → Bool
  | .stdout => false
  | .named _ => true
  | artifact@(.temporary _ _) => available.contains artifact

private def freshFileOutput (available : List Artifact) : Artifact → Bool
  | .stdout => false
  | artifact => !available.contains artifact

private def freshPreprocessOutput (available : List Artifact) : Artifact → Bool
  | .stdout => true
  | artifact => !available.contains artifact

private def linkInputIsAvailable (available : List Artifact) : LinkInput → Bool
  | .artifact artifact => inputIsAvailable' available artifact
  | .argument _ => true

private def orderedFrom (actions : List PlanAction) (available : List Artifact) : Bool :=
  match actions with
  | [] => true
  | .preprocess _ output :: rest =>
      freshPreprocessOutput available output &&
        orderedFrom rest (match output with
          | .stdout => available
          | artifact => artifact :: available)
  | .compileC _ input output :: rest =>
      inputIsAvailable' available input && freshFileOutput available output &&
        orderedFrom rest (output :: available)
  | .interpret _ _input :: rest =>
      inputIsAvailable' available _input && orderedFrom rest available
  | .assemble input output :: rest =>
      inputIsAvailable' available input && freshFileOutput available output &&
        orderedFrom rest (output :: available)
  | .link executable files :: rest =>
      rest.isEmpty && freshFileOutput available executable &&
        files.all (linkInputIsAvailable available)

/-- Kernel-reducible action-order check used before any IO is performed.

    Named artifacts are also allowed as external inputs. Temporary artifacts,
    by contrast, must have been produced by an earlier action. Each temporary
    carries a plan identity in addition to its allocation suffix, so separate
    source phases cannot alias one another. -/
def actions_are_well_ordered (actions : List PlanAction) : Bool :=
  orderedFrom actions []

/-! ## Runtime state and resolution -/

private structure RuntimeState : Type where
  outputs : List (Artifact × FileArtifact) := []
  produced : List Artifact := []
  temporaryFiles : List System.FilePath := []

private def lookupOutput (artifact : Artifact) : RuntimeState → Option FileArtifact
  | state => (state.outputs.find? (·.1 == artifact)).map (·.2)

private def runtimeError {α : Type} (message : String) : IO α :=
  throw (IO.userError message)

/-- Resolve a file input, checking an external named path at its first use. -/
private def resolveInput (artifact : Artifact) (state : RuntimeState) : IO FileArtifact :=
  match artifact with
  | .stdout => runtimeError "stdout cannot be consumed as a file artifact"
  | .temporary _ _ =>
      match lookupOutput artifact state with
      | some file => pure file
      | none => runtimeError s!"{artifactDescription artifact} has no preceding producer"
  | .named path =>
      match lookupOutput artifact state with
      | some file => pure file
      | none => do
          Driveraux.ensure_inputfile_exists path
          pure (fileArtifact artifact path)

private structure PreparedOutput : Type where
  output : FileArtifact
  state : RuntimeState

private def prepareFileOutput (artifact : Artifact) (state : RuntimeState) : IO PreparedOutput := do
  match artifact with
  | .stdout =>
      runtimeError "stdout is not a valid file output for this driver phase"
  | .named path =>
      if state.produced.contains artifact then
        runtimeError s!"{artifactDescription artifact} has more than one producer"
      else
        let output := fileArtifact artifact path
        pure { output, state :=
          { state with
            outputs := (artifact, output) :: state.outputs
            produced := artifact :: state.produced } }
  | .temporary _ suffix =>
      if state.produced.contains artifact then
        runtimeError s!"{artifactDescription artifact} has more than one producer"
      else
        let path ← Driveraux.tmp_file suffix
        let output := { artifact, path }
        pure { output, state :=
          { state with
            outputs := (artifact, output) :: state.outputs
            produced := artifact :: state.produced
            temporaryFiles := path :: state.temporaryFiles } }

private def preparePreprocessOutput (artifact : Artifact) (state : RuntimeState) :
    IO (PreprocessOutput × RuntimeState) := do
  match artifact with
  | .stdout => pure (.stdout, state)
  | _ =>
      let prepared ← prepareFileOutput artifact state
      pure (.file prepared.output, prepared.state)

private def resolveLinkInput (state : RuntimeState) : LinkInput → IO LinkInputPath
  | .artifact artifact =>
      .artifact <$> resolveInput artifact state
  | .argument text => pure (.argument text)

private def resolveLinkInputs (state : RuntimeState) : List LinkInput → IO (List LinkInputPath)
  | [] => pure []
  | input :: rest => do
      let resolved ← resolveLinkInput state input
      let resolvedRest ← resolveLinkInputs state rest
      pure (resolved :: resolvedRest)

private def cleanup (state : RuntimeState) : IO Unit :=
  state.temporaryFiles.forM Driveraux.safe_remove

private def runWithPreparedOutput (state : RuntimeState) (action : IO Unit) :
    IO RuntimeState := do
  try
    action
    pure state
  catch error =>
    cleanup state
    throw error

private def executeAction (executor : PlanExecutor) (action : PlanAction)
    (state : RuntimeState) : IO RuntimeState :=
  match action with
  | .preprocess source output => do
      Driveraux.ensure_inputfile_exists source
      let (resolved, next) ← preparePreprocessOutput output state
      runWithPreparedOutput next (executor.preprocess source resolved)
  | .compileC source preprocessed output => do
      let input ← resolveInput preprocessed state
      let prepared ← prepareFileOutput output state
      runWithPreparedOutput prepared.state
        (executor.compileC source input prepared.output)
  | .interpret source preprocessed => do
      let input ← resolveInput preprocessed state
      executor.interpret source input
      pure state
  | .assemble input output => do
      let input ← resolveInput input state
      let prepared ← prepareFileOutput output state
      runWithPreparedOutput prepared.state
        (executor.assemble input prepared.output)
  | .link executable files => do
      let resolvedFiles ← resolveLinkInputs state files
      let prepared ← prepareFileOutput executable state
      runWithPreparedOutput prepared.state
        (executor.link prepared.output resolvedFiles)

private def executeActions (executor : PlanExecutor) : List PlanAction → RuntimeState → IO RuntimeState
  | [], state => pure state
  | action :: rest, state => do
      try
        let next ← executeAction executor action state
        executeActions executor rest next
      catch error =>
        cleanup state
        throw error

/-- Execute a validated `CompilationPlan` in list order.

    Temporary outputs are allocated on first production and removed after the
    whole plan succeeds (or when an action fails). Named inputs may refer to
    files supplied from outside the plan; temporary inputs may not. External
    inputs are checked before the corresponding callback and output allocation,
    matching CompCert's source-action boundary. -/
def execute_plan (executor : PlanExecutor) (plan : CompilationPlan) : IO Unit := do
  if !actions_are_well_ordered plan.actions then
    runtimeError "compilation plan contains an invalid action order or artifact flow"
  let state ← executeActions executor plan.actions {}
  cleanup state

/-! ## Kernel-checked action-order contracts -/

private def guardedPlan : List PlanAction :=
  [ .preprocess "unit.c" (.temporary 0 ".i")
  , .compileC "unit.c" (.temporary 0 ".i") (.temporary 1 ".s")
  , .assemble (.temporary 1 ".s") (.temporary 2 ".o")
  , .link (.named "a.out") [.artifact (.temporary 2 ".o")] ]

#guard actions_are_well_ordered guardedPlan
#guard actions_are_well_ordered
  [ .preprocess "unit.c" .stdout
  , .compileC "unit.c" (.named "unit.i") (.named "unit.s") ]
#guard !actions_are_well_ordered
  [ .compileC "unit.c" (.temporary 0 ".i") (.temporary 1 ".s") ]
#guard !actions_are_well_ordered
  [ .preprocess "unit.c" .stdout
  , .assemble .stdout (.named "unit.o") ]
#guard !actions_are_well_ordered
  [ .preprocess "one.c" (.temporary 0 ".i")
  , .preprocess "two.c" (.temporary 0 ".i") ]

#guard actions_are_well_ordered
  [ .preprocess "one.c" (.temporary 0 ".i")
  , .compileC "one.c" (.temporary 0 ".i") (.temporary 1 ".s")
  , .assemble (.temporary 1 ".s") (.temporary 2 ".o")
  , .preprocess "two.c" (.temporary 3 ".i")
  , .compileC "two.c" (.temporary 3 ".i") (.temporary 4 ".s")
  , .assemble (.temporary 4 ".s") (.temporary 5 ".o")
  , .link (.named "a.out")
      [ .artifact (.temporary 2 ".o")
      , .artifact (.temporary 5 ".o") ] ]

end LCC.Driver
