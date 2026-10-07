/-
  LCC — Lean C Compiler
  Executable glue for CompCert's `export/ExportDriver.ml` (`clightgen`).

  The command-line contract and serializers live in `ExportDriver`.  This
  module supplies the effectful boundary: preprocessing, the C front end,
  Csyntax-to-Clight conversion, trace files, output writes, and temporary
  cleanup.  All compiler state remains explicit.
-/
import LCC.Export.ExportDriver
import LCC.Cfrontend.SimplExpr
import LCC.Cfrontend.SimplLocals
import LCC.Cfrontend.C2C
import LCC.Cfrontend.PrintCsyntax
import LCC.Cfrontend.PrintClight
import LCC.Cparser.Parse
import LCC.Cparser.Elab
import LCC.Cparser.Cprint
import LCC.Driver.Timing

namespace LCC
namespace Clightgen

open LCC.Cparser

/-- Initialize command-line state from the selected target configuration.
    Command-line options can subsequently override these two values. -/
def initialState (config : Configuration.Config) : ExportDriver.State :=
  { common :=
      { flags :=
          { Clflags.defaultFlags with
            stdlib_path := config.stdlibPath
            use_standard_headers := config.hasStandardHeaders } } }

/-! ## Atom modes

`Cfrontend.Atoms` is deliberately the short, sequential atom table used by
the compiler executable.  `clightgen`, however, defaults to Camlcoq's
canonical string encoding.  The first successful front-end run discovers
the complete finite set of names and unit-local literal cache.  Replaying
`C2C` from the same elaborated C tree with canonical atoms and that cache
gives the program the exact canonical identifiers; it is not merely a
printer substitution.
-/

/-- Add every discovered string to a Camlcoq canonical table. -/
def extendCanonicalAtomTable (base discovered : Atoms.Table) : Atoms.Table :=
  (Atoms.elements discovered).foldl (fun result entry =>
    let name := entry.2
    let atom := Camlcoq.posOfString name
    { result with
      atom_of_string := result.atom_of_string.insert name atom
      string_of_atom := PTree.set atom name result.string_of_atom }) base

/-- Re-key every discovered string by Camlcoq's canonical encoding. -/
def canonicalAtomTable (table : Atoms.Table) : Atoms.Table :=
  extendCanonicalAtomTable {} table

/-- Detect any name that a supposedly canonical replay had to allocate using
    the sequential fallback.  Such a mismatch is reported instead of silently
    emitting a mixed-mode AST. -/
def allAtomsCanonical (table : Atoms.Table) : Bool :=
  (Atoms.elements table).all fun entry => entry.1 == Camlcoq.posOfString entry.2

/-- Rebuild a table with compact identifiers while preserving its set of
    names.  The discovery pass only needs process-wide name occupancy; using
    compact identifiers prevents canonical positives from colliding with its
    sequential fallback allocations. -/
def compactAtomTable (table : Atoms.Table) : Atoms.Table :=
  (Atoms.elements table).foldl (fun result entry =>
    (Atoms.intern_string result entry.2).2) {}

private def canonicalIdentFrom (atoms : Atoms.Table) (id : Ident) : Ident :=
  match PTree.get id atoms.string_of_atom with
  | some name => Camlcoq.posOfString name
  | none => id

/-- Preserve the discovery pass's string-literal cache while replacing every
    cached identifier by its canonical encoding.  Reusing this cache during
    replay is essential: preloading `__stringlit_N` atoms and then asking C2C
    to generate them afresh makes its collision check choose different names. -/
private def canonicalStringTable (state : Cfrontend.C2C.State) :
    Std.HashMap String Ident :=
  state.stringTable.fold (init := ({} : Std.HashMap String Ident))
    fun result literal id =>
      result.insert literal (canonicalIdentFrom state.atoms id)

private def canonicalWideStringTable (state : Cfrontend.C2C.State) :
    Std.HashMap (List Int × C.ikind) Ident :=
  state.wstringTable.fold
      (init := ({} : Std.HashMap (List Int × C.ikind) Ident)) fun result literal id =>
    result.insert literal (canonicalIdentFrom state.atoms id)

/-- String-literal cache hits do not recreate their `decl_atom` metadata, so
    carry exactly those discovered entries into the canonical replay. -/
private def canonicalLiteralDeclAtoms (state : Cfrontend.C2C.State) :
    Cfrontend.C2C.AtomTable :=
  (Atoms.elements state.atoms).foldl (fun result entry =>
    match PTree.get entry.1 state.decl_atom with
    | some info =>
        if info.a_literal == .No_literal then result
        else PTree.set (Camlcoq.posOfString entry.2) info result
    | none => result) Cfrontend.C2C.emptyAtoms

private def canonicalReplayState (flags : Clflags)
    (attributeRegistry : Cparser.Cutil.attribute_registry) (base : Atoms.Table)
    (discovered : Cfrontend.C2C.State) : Cfrontend.C2C.State :=
  { flags := flags
    attributeRegistry := attributeRegistry
    atoms := extendCanonicalAtomTable base discovered.atoms
    decl_atom := canonicalLiteralDeclAtoms discovered
    stringNum := discovered.stringNum
    stringTable := canonicalStringTable discovered
    wstringTable := canonicalWideStringTable discovered }

/-- Identifier definitions are emitted in name order, as by
    `ExportBase.iter_hashtbl_sorted`. -/
def sortedIdentifiers (table : Atoms.Table) : List (Ident × String) :=
  (Atoms.elements table).mergeSort fun left right => decide (left.2 ≤ right.2)

/-- Export serializers need to distinguish an unknown generated temporary
    from a source atom.  Returning a deliberately non-sanitizable spelling
    makes `ExportBase.ident` use the positive-number fallback. -/
def exportAtom (table : Atoms.Table) (id : Ident) : String :=
  match PTree.get id table.string_of_atom with
  | some name => name
  | none => "#"

/-- Clight2 trace spelling: lifted source variables are `$name`; generated
    temporaries that have no atom-table entry are `$NNN`. -/
def traceTemporary (table : Atoms.Table) (id : Ident) : String :=
  match PTree.get id table.string_of_atom with
  | some name => "$" ++ name
  | none => "$" ++ toString id.toNat

/-- `defineIdentifiers` uses symbolic `$"name"` definitions.  That is the
    canonical representation.  In short mode, replace exactly those lines
    by the sequential positives while retaining readable symbolic uses. -/
def useShortIdentifierDefinitions (identifiers : List (Ident × String))
    (output : String) : String :=
  identifiers.foldl (fun text entry =>
    let (id, name) := entry
    match ExportBase.sanitize name with
    | none => text
    | some safe =>
        text.replace
          ("Definition " ++ safe ++ " : ident := $\"" ++ name ++ "\".\n")
          ("Definition " ++ safe ++ " : ident := " ++
            ExportBase.positive id ++ ".\n")) output

private def finishIdentifierMode (state : ExportDriver.State)
    (identifiers : List (Ident × String)) (output : String) : String :=
  match state.atomNaming with
  | .canonical => output
  | .short => useShortIdentifierDefinitions identifiers output

/-! ## Front end with real diagnostics -/

structure FrontEndUnit : Type where
  cAst : LCC.C.program
  csyntax : Csyntax.program
  state : Cfrontend.C2C.State
  gensym : Cparser.Env.Gensym

structure RuntimeState : Type where
  atoms : Atoms.Table := {}
  gensym : Cparser.Env.Gensym

/-- OCaml `Env.set_builtins C2C.builtins`, evaluated once at startup. -/
def initialEnv : Cparser.Env.Initial × Cparser.Env.Gensym :=
  Id.run (StateT.run
    (Cparser.Env.set_builtins (m := StateT Cparser.Env.Gensym Id)
      Cfrontend.C2C.builtins) {})

def errcodeToString (atoms : Atoms.Table) : Errcode → String
  | .MSG text => text
  | .CTX id => Atoms.extern_atom atoms id
  | .POS id => toString id.toNat

def errmsgToString (atoms : Atoms.Table) (message : Errmsg) : String :=
  String.join (message.map (errcodeToString atoms))

/-- Parsing, elaboration, source transformations, and the discovery C2C pass.
    The elaborator's stamp counter is returned so successive source files see
    the same process-wide state as the OCaml executable. -/
def discoverFrontEnd (flags : Clflags) (initial : Cparser.Env.Initial)
    (gensym : Cparser.Env.Gensym) (sourcename text : String) :
    Diagnostics.Diag
      (LCC.C.program × Csyntax.program × Cfrontend.C2C.State ×
        Cparser.Elab.ElabState) := do
  Diagnostics.reset
  let text ← match Cparser.Parse.check_preprocessed sourcename text with
    | .ok checked => pure checked
    | .error message => Diagnostics.fatal_error_raw (message ++ "\n")
  let ast ← match Cparser.Parse.parse_string sourcename text with
    | .ok parsed => pure parsed
    | .error message => Diagnostics.fatal_error_raw (message ++ "\n")
  let (program, elabState) ← StateT.run (Cparser.Elab.elab_file ast)
    { gensym := gensym, initial := initial }
  Diagnostics.check_errors
  let program ← Cparser.Parse.transform_program true
    (some flags.option_funstructured_switch)
    flags.option_fstruct_passing flags.option_fpacked_structs program
  Diagnostics.check_errors
  let (csyntax, c2cState) ← StateT.run
    (Cfrontend.C2C.convertProgram initial Cfrontend.C2C.process_pragma program)
    { flags := flags, attributeRegistry := elabState.attributeRegistry }
  pure (program, csyntax, c2cState, elabState)

private def printMessages
    (result : Except Diagnostics.Abort (α × Diagnostics.DiagState)) : IO Unit := do
  let stderr ← IO.getStderr
  for message in Diagnostics.Diag.renderedTerminalMessages result do
    stderr.putStrLn message

/-- Internal exception marker. Diagnostics have already been rendered. -/
def frontEndErrorMessage : String :=
  "clightgen: front-end errors (already reported)"

private def abortFrontEnd (_abort : Diagnostics.Abort) : IO α := do
  throw (IO.userError frontEndErrorMessage)

private def liftTimingIO (action : IO α) : Timing.TimingM α :=
  fun _ => action

private def requireFrontEndStage
    (result : Except Diagnostics.Abort (α × Diagnostics.DiagState)) :
    Timing.TimingM (α × Diagnostics.DiagState) := do
  match result with
  | .ok value => pure value
  | .error abort =>
      liftTimingIO (printMessages result)
      liftTimingIO (abortFrontEnd abort)

/-- The same front-end sequence as `discoverFrontEnd`, with the four timer
    names used by CompCert's `Parse.preprocessed_file` and `Frontend.parse_c_file`.
    The canonical replay is timed separately under the same C2C timer below,
    so the reported total includes all work performed by this runtime. -/
private def discoverFrontEndTimed (flags : Clflags) (atoms : Atoms.Table)
    (initial : Cparser.Env.Initial) (gensym : Cparser.Env.Gensym)
    (diagnostics : Diagnostics.DiagState) (sourcename text : String) :
    Timing.TimingM
      (LCC.C.program × Csyntax.program × Cfrontend.C2C.State ×
        Cparser.Elab.ElabState) := do
  let checked := Diagnostics.Diag.run (do
    Diagnostics.reset
    match Cparser.Parse.check_preprocessed sourcename text with
    | .ok source => pure source
    | .error message => Diagnostics.fatal_error_raw (message ++ "\n")) diagnostics
  let (text, diagnostics) ← requireFrontEndStage checked
  let parsed ← Timing.time flags "Parsing" (fun input =>
    let (text, diagnostics) := input
    Diagnostics.Diag.run (do
      match Cparser.Parse.parse_string sourcename text with
      | .ok ast => pure ast
      | .error message => Diagnostics.fatal_error_raw (message ++ "\n")) diagnostics)
    (text, diagnostics)
  let (ast, diagnostics) ← requireFrontEndStage parsed
  let elaborated ← Timing.time flags "Elaboration" (fun input =>
    let (ast, diagnostics) := input
    Diagnostics.Diag.run
      (StateT.run (Cparser.Elab.elab_file ast)
        { gensym := gensym, initial := initial }) diagnostics)
    (ast, diagnostics)
  let ((program, elabState), diagnostics) ← requireFrontEndStage elaborated
  let checkedElaboration := Diagnostics.Diag.run (do
    Diagnostics.check_errors
    pure ()) diagnostics
  let (_, diagnostics) ← requireFrontEndStage checkedElaboration
  let transformed ← Timing.time flags "Emulations" (fun input =>
    let (program, diagnostics) := input
    Diagnostics.Diag.run
      (Cparser.Parse.transform_program true
        (some flags.option_funstructured_switch)
        flags.option_fstruct_passing flags.option_fpacked_structs program)
      diagnostics) (program, diagnostics)
  let (program, diagnostics) ← requireFrontEndStage transformed
  let checkedTransform := Diagnostics.Diag.run (do
    Diagnostics.check_errors
    pure ()) diagnostics
  let (_, diagnostics) ← requireFrontEndStage checkedTransform
  let converted ← Timing.time flags "CompCert C generation" (fun input =>
    let (program, diagnostics) := input
    Diagnostics.Diag.run
      (StateT.run
        (Cfrontend.C2C.convertProgram initial Cfrontend.C2C.process_pragma program)
        { flags := flags, atoms := atoms,
          attributeRegistry := elabState.attributeRegistry }) diagnostics)
      (program, diagnostics)
  let ((csyntax, c2cState), diagnostics) ← requireFrontEndStage converted
  let result := (program, csyntax, c2cState, elabState)
  liftTimingIO (printMessages (.ok (result, diagnostics)))
  pure result

private def fatalCompilation (diagnostics : Diagnostics.DiagState)
    (source message : String) : IO α := do
  let result := Diagnostics.Diag.run
    (Diagnostics.fatal_error (Diagnostics.file_loc source) message :
      Diagnostics.Diag Unit)
    { diagnostics with messages := #[] }
  printMessages result
  match result with
  | .error abort => abortFrontEnd abort
  | .ok _ => throw (IO.userError frontEndErrorMessage)

/-- Write a generated artifact and remove a truncated result if the write
    fails.  Successful pre-existing outputs are replaced exactly as before. -/
private def writeGeneratedFile (filename contents : String) : IO Unit := do
  let path := System.FilePath.mk filename
  try
    IO.FS.writeFile path contents
  catch error =>
    Driveraux.safe_remove path
    throw error

private def writeDumps (state : ExportDriver.State) (sourcename : String)
    (unit : FrontEndUnit) : IO Unit := do
  if state.common.flags.option_dparse then
    writeGeneratedFile
      (Driveraux.output_filename state.common.flags false sourcename ".parsed.c")
      (Cparser.Cprint.print_if unit.cAst)
  if state.common.flags.option_dcmedium then
    let config : PrintCsyntax.PrintConfig :=
      { atom := Atoms.extern_atom unit.state.atoms
        atom_is_static := Cfrontend.C2C.atom_is_static unit.state.decl_atom
        atom_literal := fun id =>
          match Cfrontend.C2C.atom_literal unit.state.decl_atom id with
          | .String_literal => .String_literal
          | _ => .No_literal }
    writeGeneratedFile
      (Driveraux.output_filename state.common.flags false sourcename ".compcert.c")
      (PrintCsyntax.print_program_with config unit.csyntax)

/-- Run parsing, elaboration, and C2C.  Canonical mode replays C2C with a
    canonical table after the successful diagnostic-producing pass. -/
private def parseSourceTimed (state : ExportDriver.State)
    (initial : Cparser.Env.Initial)
    (runtime : RuntimeState)
    (sourcename text : String) : Timing.TimingM FrontEndUnit := do
  let diagnostics := { state.common.diagnostics with messages := #[] }
  let discoveryAtoms := match state.atomNaming with
    | .short => runtime.atoms
    | .canonical => compactAtomTable runtime.atoms
  let (cAst, _, discoveredState, elabState) ←
    discoverFrontEndTimed state.common.flags discoveryAtoms initial runtime.gensym
      diagnostics sourcename text
  -- Camlcoq's atom tables live for the whole process.  Replaying C2C from
  -- the accumulated table preserves that behavior across multiple input
  -- files in both naming modes.
  let replayState := match state.atomNaming with
    | .short =>
        { flags := state.common.flags, atoms := runtime.atoms,
          attributeRegistry := elabState.attributeRegistry }
    | .canonical =>
        canonicalReplayState state.common.flags elabState.attributeRegistry
          runtime.atoms discoveredState
  let replay ← Timing.time state.common.flags "CompCert C generation" (fun input =>
    let (cAst, diagnostics) := input
    let convert := match state.atomNaming with
      | .short =>
          Cfrontend.C2C.convertProgram initial Cfrontend.C2C.process_pragma cAst
      | .canonical =>
          Cfrontend.C2C.convertProgramWithLiteralCache initial
            Cfrontend.C2C.process_pragma cAst
    Diagnostics.Diag.run
        (StateT.run convert replayState)
        diagnostics) (cAst, diagnostics)
  let ((program, replayState), _) ← requireFrontEndStage replay
  if state.atomNaming == .canonical && !allAtomsCanonical replayState.atoms then
    liftTimingIO (fatalCompilation state.common.diagnostics sourcename
      "canonical atom discovery/replay mismatch")
  let unit := FrontEndUnit.mk cAst program replayState elabState.gensym
  liftTimingIO (writeDumps state sourcename unit)
  pure unit

/-- Untimed embedding retained for callers that use the runtime front end
    directly.  The executable enters through `run`, which owns and prints one
    process-wide timing scope. -/
def parseSource (state : ExportDriver.State) (initial : Cparser.Env.Initial)
    (runtime : RuntimeState) (sourcename text : String) : IO FrontEndUnit := do
  let (unit, _) ← Timing.run
    (parseSourceTimed state initial runtime sourcename text)
  pure unit

/-! ## Verified transformations and pure export -/

@[reducible] def freshIdentOracle (mode : ExportDriver.AtomNaming)
    (atoms : Atoms.Table) : SimplExpr.FreshIdentOracle where
  first_unused_ident _ :=
    match mode with
    | .canonical => Pos.ofNat 128
    | .short => Atoms.first_unused_ident atoms

def normalizationAtoms (mode : ExportDriver.AtomNaming)
    (atoms : Atoms.Table) : Camlcoq.AtomState :=
  { nextAtom := Atoms.first_unused_ident atoms
    useCanonicalAtoms := mode == .canonical }

/-- The verified `SimplExpr` then `SimplLocals` path used by clightgen,
    followed by optional pure Clight normalization. -/
def toClight (state : ExportDriver.State) (atoms : Atoms.Table)
    (program : Csyntax.program) : Except String Clight.program :=
  letI : CompilerOptions := Clflags.compilerOptions state.common.flags
  letI : SimplExpr.FreshIdentOracle := freshIdentOracle state.atomNaming atoms
  match SimplExpr.transl_program program with
  | .error message => .error (errmsgToString atoms message)
  | .ok simplified =>
      match SimplLocals.transf_program simplified with
      | .error message => .error (errmsgToString atoms message)
      | .ok clight =>
          if state.normalize then
            .ok (Clightnorm.normProgram
              (normalizationAtoms state.atomNaming atoms) clight)
          else
            .ok clight

def renderCsyntax (state : ExportDriver.State) (atoms : Atoms.Table)
    (source : String) (program : Csyntax.program) : String :=
  let identifiers := sortedIdentifiers atoms
  finishIdentifierMode state identifiers
    (ExportCsyntax.printProgram (exportAtom atoms) identifiers source program)

def renderClight (state : ExportDriver.State) (atoms : Atoms.Table)
    (source : String) (program : Clight.program) : String :=
  let identifiers := sortedIdentifiers atoms
  let firstUnused := (freshIdentOracle state.atomNaming atoms).first_unused_ident ()
  finishIdentifierMode state identifiers
    (ExportClight.printProgram (exportAtom atoms) identifiers source
      state.normalize program (firstUnused := some firstUnused))

private def writeClightDump (state : ExportDriver.State)
    (source : String) (unit : FrontEndUnit) (program : Clight.program) : IO Unit := do
  if state.common.flags.option_dclight then
    let destination := Driveraux.output_filename state.common.flags false
      source ".light.c"
    let config : PrintClight.PrintConfig :=
      { atom := Atoms.extern_atom unit.state.atoms
        temp := traceTemporary unit.state.atoms
        atom_is_static := Cfrontend.C2C.atom_is_static unit.state.decl_atom }
    writeGeneratedFile destination
      (PrintClight.print_program_with config .Clight2 program)

/-- Compile one already-preprocessed input and write its `.v` export. -/
private def compilePreprocessedTimed (state : ExportDriver.State)
    (initial : Cparser.Env.Initial) (runtime : RuntimeState)
    (sourcename input output : String) : Timing.TimingM RuntimeState := do
  let text ← liftTimingIO (IO.FS.readFile (System.FilePath.mk input))
  let unit ← parseSourceTimed state initial runtime sourcename text
  let rendered ← match state.mode with
    | .Csyntax => pure (renderCsyntax state unit.state.atoms sourcename unit.csyntax)
    | .Clight =>
        match toClight state unit.state.atoms unit.csyntax with
        | .error message =>
            liftTimingIO
              (fatalCompilation state.common.diagnostics sourcename message)
        | .ok program => do
            liftTimingIO (writeClightDump state sourcename unit program)
            pure (renderClight state unit.state.atoms sourcename program)
  liftTimingIO (writeGeneratedFile output rendered)
  pure { atoms := unit.state.atoms, gensym := unit.gensym }

def compilePreprocessed (state : ExportDriver.State)
    (initial : Cparser.Env.Initial) (runtime : RuntimeState)
    (sourcename input output : String) : IO RuntimeState := do
  let (runtime, _) ← Timing.run
    (compilePreprocessedTimed state initial runtime sourcename input output)
  pure runtime

/-! ## Plan execution and cleanup -/

private def processCFileTimed (state : ExportDriver.State)
    (config : Configuration.Config) (initial : Cparser.Env.Initial)
    (runtime : RuntimeState) (source : String) : Timing.TimingM RuntimeState := do
  liftTimingIO (Driveraux.ensure_inputfile_exists source)
  if state.common.flags.option_E then
    liftTimingIO (Frontend.preprocess source "-" state.common config)
    pure runtime
  else if state.common.flags.option_dprepro then
    let preprocessed := ExportDriver.intermediate_filename state.common.flags source ".i"
    liftTimingIO (Frontend.preprocess source preprocessed state.common config)
    compilePreprocessedTimed state initial runtime source preprocessed
      (ExportDriver.output_filename state.common.flags source)
  else
    let temporary ← liftTimingIO (Driveraux.tmp_file ".i")
    try
      liftTimingIO
        (Frontend.preprocess source temporary.toString state.common config)
      compilePreprocessedTimed state initial runtime source temporary.toString
        (ExportDriver.output_filename state.common.flags source)
    finally
      liftTimingIO (Driveraux.safe_remove temporary)

private def processPreprocessedFileTimed (state : ExportDriver.State)
    (initial : Cparser.Env.Initial) (runtime : RuntimeState)
    (source : String) : Timing.TimingM RuntimeState := do
  liftTimingIO (Driveraux.ensure_inputfile_exists source)
  compilePreprocessedTimed state initial runtime source source
    (ExportDriver.output_filename state.common.flags source)

private def processInputTimed (state : ExportDriver.State)
    (config : Configuration.Config)
    (initial : Cparser.Env.Initial) (runtime : RuntimeState)
    (input : ExportDriver.InputFile) : Timing.TimingM RuntimeState :=
  match input.kind with
  | .c => processCFileTimed state config initial runtime input.filename
  | .preprocessedC =>
      processPreprocessedFileTimed state initial runtime input.filename

def processInput (state : ExportDriver.State) (config : Configuration.Config)
    (initial : Cparser.Env.Initial) (runtime : RuntimeState)
    (input : ExportDriver.InputFile) : IO RuntimeState := do
  let (runtime, _) ← Timing.run
    (processInputTimed state config initial runtime input)
  pure runtime

private def runTimed (state : ExportDriver.State)
    (config : Configuration.Config) : Timing.TimingM Unit := do
  let state ← match ExportDriver.validate state with
    | .ok state => pure state
    | .error error => liftTimingIO (throw (IO.userError error.message))
  let (initial, gensym) := initialEnv
  let mut runtime : RuntimeState := { gensym := gensym }
  for input in ExportDriver.planned_inputs state do
    runtime ← processInputTimed state config initial runtime input

/-- Validate and execute all deferred source actions in command-line order. -/
def run (state : ExportDriver.State) (config : Configuration.Config) : IO Unit := do
  let _ ← Timing.runAndPrint state.common.flags (runTimed state config)
  pure ()

/-! ## Focused executable contracts -/

private def twoShortAtoms : Atoms.Table :=
  let (_, table) := Atoms.intern_string {} "z"
  let (_, table) := Atoms.intern_string table "a"
  table

#guard (sortedIdentifiers twoShortAtoms).map (·.2) == ["a", "z"]
#guard Atoms.lookup (canonicalAtomTable twoShortAtoms) "a" ==
  some (Camlcoq.posOfString "a")
#guard allAtomsCanonical (canonicalAtomTable twoShortAtoms)
#guard ExportBase.sanitize (exportAtom twoShortAtoms (Pos.ofNat 99)) == none
#guard traceTemporary twoShortAtoms (Pos.ofNat 99) == "$99"
#guard useShortIdentifierDefinitions [(Pos.ofNat 7, "main")]
    "Definition _main : ident := $\"main\".\n" ==
  "Definition _main : ident := 7%positive.\n"
#guard (freshIdentOracle .canonical twoShortAtoms).first_unused_ident () ==
  Pos.ofNat 128

private def customAttributeRegistry : Cparser.Cutil.attribute_registry :=
  Cparser.Cutil.declare_attribute Cparser.Cutil.frontend_attribute_registry
    "wave134_export" .Attr_name

#guard Cparser.Cutil.class_of_attribute_in
    (canonicalReplayState {} customAttributeRegistry {} {}).attributeRegistry
      (.Attr "wave134_export" []) == .Attr_name

end Clightgen
end LCC
