/-
  LCC — Lean C Compiler
  Port of CompCert `export/ExportDriver.ml`.

  The OCaml driver combines command-line refs, deferred preprocessing, and
  output-channel side effects.  This module keeps the same decisions in an
  explicit immutable state and exposes an IO-free plan.  The actual parser and
  Clight transformation can therefore be connected independently while the
  command-line contract and output naming remain checkable now.
-/
import LCC.Driver.Clflags
import LCC.Driver.CommonOptions
import LCC.Driver.Configuration
import LCC.Driver.Driveraux
import LCC.Driver.Frontend
import LCC.Driver.Version
import LCC.Lib.Commandline
import LCC.Cparser.Diagnostics
import LCC.Export.Clightnorm
import LCC.Export.ExportCsyntax
import LCC.Export.ExportClight

namespace LCC
namespace ExportDriver

open LCC.Commandline
open LCC.CommonOptions
open LCC.Cparser

/-! ## Export-specific state -/

def tool_name : String := "CompCert AST generator"

inductive ExportMode : Type where
  | Csyntax
  | Clight
  deriving Repr, DecidableEq, Inhabited

inductive AtomNaming : Type where
  | canonical
  | short
  deriving Repr, DecidableEq, Inhabited

inductive SourceKind : Type where
  | c
  | preprocessedC
  deriving Repr, DecidableEq, Inhabited

structure InputFile : Type where
  kind : SourceKind
  filename : String
  deriving Repr, DecidableEq, Inhabited

structure State : Type where
  common : CommonOptions.State := {}
  mode : ExportMode := .Clight
  normalize : Bool := false
  atomNaming : AtomNaming := .canonical
  pending : List InputFile := []
  helpRequested : Bool := false
  deriving Inhabited

def defaultState : State := {}

private def updateCommon (f : CommonOptions.State → CommonOptions.State)
    (state : State) : State :=
  { state with common := f state.common }

private def setFlag (f : Clflags → Clflags) (state : State) : State :=
  updateCommon (fun common => { common with flags := f common.flags }) state

private def liftCommonAction : action CommonOptions.State → action State
  | .Set f => .Set (updateCommon f)
  | .Unset f => .Unset (updateCommon f)
  | .Self f => .Self fun text state => updateCommon (f text) state
  | .String f => .String fun value state => updateCommon (f value) state
  | .Integer f => .Integer fun value state => updateCommon (f value) state
  | .SelfResult f => .SelfResult fun text state =>
      match f text state.common with
      | .ok common => .ok (updateCommon (fun _ => common) state)
      | .error error => .error error
  | .Ignore => .Ignore
  | .Unit f => .Unit (updateCommon f)

private def liftCommonSpec (spec : List (pattern × action CommonOptions.State)) :
    List (pattern × action State) :=
  spec.map fun (pattern, action) => (pattern, liftCommonAction action)

private def pushInput (kind : SourceKind) (filename : String) (state : State) : State :=
  { state with pending := { kind, filename } :: state.pending }

/-! ## Diagnostics and command-line actions -/

private def runDiag {α} (diagnostic : Diagnostics.Diag α)
    (state : Diagnostics.DiagState) : Diagnostics.DiagState :=
  match Diagnostics.Diag.run diagnostic state with
  | .ok (_, state') => state'
  | .error abort => abort.state

private def processDiagnosticOption (argument : String) (state : State) :
    Except CmdError State :=
  match Diagnostics.Diag.run (Diagnostics.process_option argument)
      state.common.diagnostics with
  | .ok (true, diagnostics) =>
      .ok { state with common := { state.common with diagnostics := diagnostics } }
  | .ok (false, _) =>
      .error (.invalid s!"Unknown option `{argument}'")
  | .error abort =>
      .ok { state with common := { state.common with diagnostics := abort.state } }

private def processMaxErrors (argument : String) (state : State) :
    Except CmdError State :=
  let value := (argument.drop "-fmax-errors=".length).toString
  match value.toInt? with
  | none => .error (.integerArgument "-fmax-errors" value)
  | some limit =>
      let maxError := if limit > 0 then limit.toNat else 0
      .ok { state with common := { state.common with diagnostics :=
        { state.common.diagnostics with max_error := maxError } } }

private def processDiagnosticFormat (argument : String) (state : State) :
    Except CmdError State :=
  let value := (argument.drop "-fdiagnostics-format=".length).toString
  match Diagnostics.parse_loc_format value with
  | some format =>
      .ok { state with common := { state.common with diagnostics :=
        { state.common.diagnostics with diagnostics_format := format } } }
  | none =>
      .error (.invalid s!"Invalid value '{value}' in '-fdiagnostics-format={value}'")

private def processWarningAsError (argument : String) (state : State) :
    Except CmdError State :=
  let warning := (argument.drop "-Werror=".length).toString
  match Diagnostics.warning_of_string warning with
  | some _ => processDiagnosticOption argument state
  | none =>
      let diagnostics := runDiag (Diagnostics.unknown_warning argument)
        state.common.diagnostics
      .ok { state with common := { state.common with diagnostics := diagnostics } }

private def diagnosticActions : List (pattern × action State) :=
  [ (.Exact "-Wfatal-errors", .SelfResult processDiagnosticOption)
  , (.Exact "-fdiagnostics-color", .SelfResult processDiagnosticOption)
  , (.Exact "-fno-diagnostics-color", .SelfResult processDiagnosticOption)
  , (.Exact "-Werror", .SelfResult processDiagnosticOption)
  , (.Exact "-Wall", .SelfResult processDiagnosticOption)
  , (.Exact "-w", .SelfResult processDiagnosticOption)
  , (.Exact "-fdiagnostics-show-option", .SelfResult processDiagnosticOption)
  , (.Exact "-fno-diagnostics-show-option", .SelfResult processDiagnosticOption)
  , (.Prefix "-fmax-errors=", .SelfResult processMaxErrors)
  , (.Regexp "-fdiagnostics-format=\\(ccomp\\|msvc\\|vi\\)",
      .SelfResult processDiagnosticFormat)
  , (.Exact "-Werror=", .SelfResult processWarningAsError)
  , (.Prefix "-Werror=", .SelfResult processWarningAsError)
  , (.Prefix "-Wno-error=", .SelfResult processDiagnosticOption)
  , (.Prefix "-Wno-", .SelfResult processDiagnosticOption)
  , (.Prefix "-W", .SelfResult processDiagnosticOption) ]

private def exportActions : List (pattern × action State) :=
  [ (.Exact "-help", .Unit fun state => { state with helpRequested := true })
  , (.Exact "--help", .Unit fun state => { state with helpRequested := true })
  , (.Exact "-csyntax", .Unit fun state => { state with mode := .Csyntax })
  , (.Exact "-clight", .Unit fun state => { state with mode := .Clight })
  , (.Exact "-E", .Set (setFlag (fun flags => { flags with option_E := true })))
  , (.Exact "-normalize", .Set fun state => { state with normalize := true })
  , (.Exact "-canonical-idents", .Set fun state =>
      { state with atomNaming := .canonical })
  , (.Exact "-short-idents", .Unset fun state =>
      { state with atomNaming := .short })
  , (.Exact "-o", .String fun value =>
      setFlag (fun flags => { flags with option_o := some value }))
  , (.Prefix "-o", .Self fun argument =>
      setFlag (fun flags => { flags with option_o := some (argument.drop 2).toString }))
  , (.Exact "-dprepro", .Set (setFlag (fun flags =>
      { flags with option_dprepro := true })))
  , (.Exact "-dparse", .Set (setFlag (fun flags =>
      { flags with option_dparse := true })))
  , (.Exact "-dc", .Set (setFlag (fun flags =>
      { flags with option_dcmedium := true })))
  , (.Exact "-dclight", .Set (setFlag (fun flags =>
      { flags with option_dclight := true })))
  , (.Exact "-dall", .Unit fun state =>
      setFlag (fun flags =>
        { flags with
          option_dprepro := true
          option_dparse := true
          option_dcmedium := true
          option_dclight := true }) state)
  , (.Prefix "-", .SelfResult fun argument _ =>
      .error (.invalid s!"Unknown option `{argument}'")) ]

private def inputActions : List (pattern × action State) :=
  [ (.Suffix ".c", .Self (pushInput .c))
  , (.Suffix ".i", .Self (pushInput .preprocessedC))
  , (.Suffix ".p", .Self (pushInput .preprocessedC)) ]

def actions (config : Configuration.Config := Configuration.defaultConfig) :
    List (pattern × action State) :=
  liftCommonSpec (CommonOptions.version_options tool_name) ++
  liftCommonSpec (CommonOptions.general_options ++ CommonOptions.language_support_options) ++
  liftCommonSpec (Frontend.prepro_actions_for config) ++
  diagnosticActions ++ exportActions ++ inputActions

def parse (argv : List String)
    (config : Configuration.Config := Configuration.defaultConfig)
    (state : State := {}) : Except CmdError State :=
  Commandline.parse_cmdline (actions config) argv state

def parseArray (argv : Array String)
    (config : Configuration.Config := Configuration.defaultConfig)
    (state : State := {}) : Except CmdError State :=
  parse argv.toList config state

def planned_inputs (state : State) : List InputFile := state.pending.reverse

/-! ## Pure output and pipeline planning -/

private def lastPosition (predicate : Char → Bool) : List Char → Nat → Option Nat
  | [], _ => none
  | c :: rest, position =>
      match lastPosition predicate rest (position + 1) with
      | some found => some found
      | none => if predicate c then some position else none

private def remove_extension (filename : String) : String :=
  let chars := filename.toList
  let lastSlash := (lastPosition (fun c => c == '/' || c == '\\') chars 0).getD 0
  match lastPosition (fun c => c == '.') chars 0 with
  | some dot => if dot > lastSlash then String.ofList (chars.take dot) else filename
  | none => filename

/-/ The `.v` output follows `ExportDriver.output_filename`: `-o` wins over
    the source-derived default, while the source extension is removed first. -/
def output_filename (flags : Clflags) (sourcename : String) : String :=
  Driveraux.output_filename_default flags (remove_extension sourcename ++ ".v")

def intermediate_filename (flags : Clflags) (sourcename suffix : String) : String :=
  Driveraux.output_filename flags false sourcename suffix

inductive PreprocessDestination : Type where
  | stdout
  | file (filename : String)
  | temporary (suffix : String)
  deriving Repr, DecidableEq, Inhabited

structure PreprocessPlan : Type where
  source : String
  destination : PreprocessDestination
  deriving Repr, DecidableEq, Inhabited

inductive CompileInput : Type where
  | original (filename : String)
  | generated (destination : PreprocessDestination)
  deriving Repr, DecidableEq, Inhabited

structure TraceOutputs : Type where
  preprocessed : Option String := none
  parsed : Option String := none
  cmedium : Option String := none
  clight : Option String := none
  deriving Repr, DecidableEq, Inhabited

structure ExportPlan : Type where
  input : InputFile
  preprocess : Option PreprocessPlan := none
  compileInput : Option CompileInput := none
  exportOutput : Option String := none
  mode : ExportMode := .Clight
  normalize : Bool := false
  atomNaming : AtomNaming := .canonical
  traces : TraceOutputs := {}
  deriving Repr, DecidableEq, Inhabited

private def traceOutputs (flags : Clflags) (source : String) : TraceOutputs :=
  { preprocessed :=
      if flags.option_dprepro then some (intermediate_filename flags source ".i") else none
    parsed :=
      if flags.option_dparse then some (intermediate_filename flags source ".parsed.c") else none
    cmedium :=
      if flags.option_dcmedium then some (intermediate_filename flags source ".compcert.c") else none
    clight :=
      if flags.option_dclight then some (intermediate_filename flags source ".light.c") else none }

def planInput (state : State) (input : InputFile) : ExportPlan :=
  let flags := state.common.flags
  let output := output_filename flags input.filename
  match input.kind with
  | .c =>
      if flags.option_E then
        { input := input
          preprocess := some { source := input.filename, destination := .stdout }
          mode := state.mode
          normalize := state.normalize
          atomNaming := state.atomNaming }
      else
        let destination :=
          if flags.option_dprepro then
            .file (intermediate_filename flags input.filename ".i")
          else
            .temporary ".i"
        { input := input
          preprocess := some { source := input.filename, destination := destination }
          compileInput := some (.generated destination)
          exportOutput := some output
          mode := state.mode
          normalize := state.normalize
          atomNaming := state.atomNaming
          traces := traceOutputs flags input.filename }
  | .preprocessedC =>
      { input := input
        compileInput := some (.original input.filename)
        exportOutput := some output
        mode := state.mode
        normalize := state.normalize
        atomNaming := state.atomNaming
        -- `process_i_file` calls `compile_c_file` directly: unlike the `.c`
        -- path, it never creates a preprocessor output even under `-dprepro`.
        traces := { traceOutputs flags input.filename with preprocessed := none } }

def plans (state : State) : List ExportPlan :=
  (planned_inputs state).map (planInput state)

/-! ## Validation and usage -/

def validate (state : State) : Except CmdError State :=
  let inputs := planned_inputs state
  if inputs.isEmpty then
    .error (.invalid "no input file")
  else if state.common.flags.option_o.isSome && inputs.length ≥ 2 then
    .error (.invalid "Ambiguous '-o' option (multiple source files)")
  else
    .ok state

def parseAndValidate (argv : List String)
    (config : Configuration.Config := Configuration.defaultConfig)
    (state : State := {}) : Except CmdError State := do
  validate (← parse argv config state)

def usage_string (config : Configuration.Config := Configuration.defaultConfig) : String :=
  CommonOptions.version_string tool_name ++
  "Usage: clightgen <mode> [options] <source files>\n" ++
  "Recognized source files:\n" ++
  "  .c             C source file\n" ++
  "  .i or .p      C source file that should not be preprocessed\n" ++
  "Processing options:\n" ++
  "  -clight        Produce Clight AST  [default]\n" ++
  "  -csyntax       Produce Csyntax AST\n" ++
  "  -normalize     Normalize the generated Clight code w.r.t. loads in expressions\n" ++
  "  -canonical-idents  Use canonical numbers to represent identifiers  (default)\n" ++
  "  -short-idents  Use small, non-canonical numbers to represent identifiers\n" ++
  "  -E             Preprocess only, send result to standard output\n" ++
  "  -o <file>      Generate output in <file>\n" ++
  Frontend.prepro_help config ++
  CommonOptions.language_support_help ++
  "Tracing options:\n" ++
  "  -dprepro       Save C file after preprocessing in <file>.i\n" ++
  "  -dparse        Save C file after parsing and elaboration in <file>.parsed.c\n" ++
  "  -dc            Save generated Compcert C in <file>.compcert.c\n" ++
  "  -dclight       Save generated Clight in <file>.light.c\n" ++
  "  -dall          Save all generated intermediate files in <file>.<ext>\n" ++
  CommonOptions.general_help ++
  Diagnostics.warning_help

/-! ## Pure serializer selection -/

inductive Program : Type where
  | csyntax (program : Csyntax.program)
  | clight (program : Clight.program)

def selectedAtom (state : State) (canonical short : Ident → String) : Ident → String :=
  match state.atomNaming with
  | .canonical => canonical
  | .short => short

/-- Select the already-verified pure serializer corresponding to the explicit
    export mode.  Clight's normalized bit is retained in the generated module
    metadata; the actual Csyntax-to-Clight transformation remains a separate
    verified frontend pass. -/
def renderProgram (state : State) (canonical short : Ident → String)
    (identifiers : List (Ident × String)) (sourceFile : String)
    (program : Program) (atoms : Camlcoq.AtomState := Camlcoq.emptyAtomState) :
    Except String String :=
  let atom := selectedAtom state canonical short
  match state.mode, program with
  | .Csyntax, .csyntax program =>
      .ok (ExportCsyntax.printProgram atom identifiers sourceFile program)
  | .Clight, .clight program =>
      let atoms :=
        { atoms with useCanonicalAtoms := state.atomNaming == .canonical }
      let program :=
        if state.normalize then Clightnorm.normProgram atoms program else program
      .ok (ExportClight.printProgram atom identifiers sourceFile state.normalize program
        (firstUnused := some (Camlcoq.firstUnusedIdent atoms)))
  | .Csyntax, .clight _ => .error "Csyntax export requested for a Clight program"
  | .Clight, .csyntax _ => .error "Clight export requested for a Csyntax program"

/-! ## Focused source-compatible contracts -/

private def parsed : State :=
  match parse ["clightgen", "-csyntax", "-normalize", "-short-idents", "-o", "out.v", "unit.c"] with
  | .ok state => state
  | .error _ => {}

#guard parsed.mode == .Csyntax
#guard parsed.normalize
#guard parsed.atomNaming == .short
#guard parsed.common.flags.option_o == some "out.v"
#guard planned_inputs parsed == [{ kind := .c, filename := "unit.c" }]
#guard (plans parsed).head?.map (·.exportOutput) == some (some "out.v")
#guard (plans parsed).head?.map (·.compileInput) ==
  some (some (.generated (.temporary ".i")))

private def preproOnly : State :=
  match parse ["clightgen", "-E", "unit.c"] with
  | .ok state => state
  | .error _ => {}

#guard (plans preproOnly).head?.map (·.preprocess) ==
  some (some { source := "unit.c", destination := .stdout })
#guard (plans preproOnly).head?.map (·.exportOutput) == some none

private def keptPrepro : State :=
  match parse ["clightgen", "-dprepro", "src/main.c"] with
  | .ok state => state
  | .error _ => {}

#guard (plans keptPrepro).head?.map (·.preprocess) ==
  some (some { source := "src/main.c", destination := .file "main.i" })

private def alreadyPreprocessed : State :=
  match parse ["clightgen", "-dprepro", "src/main.i"] with
  | .ok state => state
  | .error _ => {}

#guard (plans alreadyPreprocessed).head?.map (·.traces.preprocessed) == some none
#guard output_filename {} "src/main.c" == "src/main.v"
#guard output_filename { option_o := some "chosen.v" } "src/main.c" == "chosen.v"
#guard match parseAndValidate ["clightgen"] with
  | .ok _ => false
  | .error _ => true
#guard match parse ["clightgen", "-fmax-errors=bogus", "--version"] with
  | .error (.integerArgument "-fmax-errors" "bogus") => true
  | _ => false
#guard match parse ["clightgen", "-fdiagnostics-format=bogus", "--version"] with
  | .error (.invalid _) => true
  | _ => false
#guard match parse ["clightgen", "-fdiagnostics-format=ccompjunk", "--version"] with
  | .error (.invalid _) => true
  | _ => false
#guard match parse ["clightgen", "-fmax-errors=-1", "--version"] with
  | .ok state => state.common.diagnostics.max_error == 0
  | .error _ => false

private def temporaryRenderFunction : Clight.function :=
  { fn_return := Ctypes.type_int32s
    fn_callconv := cc_default
    fn_params := []
    fn_vars := []
    fn_temps := [(Pos.ofNat 128, Ctypes.type_int32s)]
    fn_body := .Sreturn (some (.Etempvar (Pos.ofNat 128) Ctypes.type_int32s)) }

private def renderAtom (id : Ident) : String :=
  if id == Pos.ofNat 1 then "main" else "#"

#guard match Ctypes.make_program (F := Clight.function) []
    [(Pos.ofNat 1, .Gfun (.Internal temporaryRenderFunction))]
    [Pos.ofNat 1] (Pos.ofNat 1) with
  | .ok program =>
      match renderProgram {} renderAtom renderAtom [(Pos.ofNat 1, "main")]
          "temps.c" (.clight program) with
      | .ok output =>
          output.contains "Definition _t'1 : ident := 128%positive." &&
            output.contains "fn_temps := ((_t'1, tint) :: nil);"
      | .error _ => false
  | .error _ => false

end ExportDriver
end LCC
