/-
  LCC — Lean C Compiler
  Port of the pure command-line and input-dispatch layer of
  `driver/Driver.ml`.

  CompCert's executable driver stores options, deferred actions, and counters
  in process-global refs.  This Lean port gathers them in `State`, composes
  the already-ported frontend/assembler/linker option specifications, and
  produces an explicit `CompilationPlan`.  External process execution and the
  still-integration-dependent C-to-assembly callback remain separate IO/runtime
  layers.
-/
import LCC.Driver.Clflags
import LCC.Driver.CommonOptions
import LCC.Driver.Configuration
import LCC.Driver.Driveraux
import LCC.Driver.Frontend
import LCC.Driver.Assembler
import LCC.Driver.Linker
import LCC.Driver.DebugInit
import LCC.Driver.Version
import LCC.Lib.Commandline
import LCC.Cparser.Diagnostics

namespace LCC.Driver

open LCC
open LCC.Commandline
open LCC.CommonOptions
open LCC.Cparser

/-! ## Driver state and input actions -/

def tool_name : String := "C verified compiler"

inductive InputKind : Type where
  | c
  | preprocessedC
  | asm
  | preprocessedAsm
  | header
  deriving Repr, DecidableEq, Inhabited

structure InputAction : Type where
  kind : InputKind
  filename : String
  deriving Repr, DecidableEq, Inhabited

/-- Command-line order of source inputs and deferred linker arguments.  The
    original OCaml driver stores both in one action list; keeping this small
    sum type lets the pure plan retain that observable ordering. -/
inductive OrderedInput : Type where
  | source (input : InputAction)
  | linker (argument : String)
  deriving Repr, DecidableEq, Inhabited

inductive InterpreterMode : Type where
  | First
  | Random
  | All
  deriving Repr, DecidableEq, Inhabited

structure State : Type where
  common : CommonOptions.State := {}
  linker : Driveraux.ActionState := {}
  pending : List InputAction := []
  inputOrder : List OrderedInput := []
  numSourceFiles : Nat := 0
  numInputFiles : Nat := 0
  helpRequested : Bool := false
  dumpMnemonics : Option String := none
  sdumpSuffix : String := ".json"
  sdumpFolder : Option String := none
  interpreterTrace : Nat := 1
  interpreterMode : InterpreterMode := .First
  interpreterFuel : Option Nat := none
  interpreterStringLimit : Option Nat := none
  deriving Inhabited

def defaultState : State := {}

/-- Successful actions that the OCaml driver performs immediately while
    walking the command line. -/
inductive ImmediateAction : Type where
  | help
  | version (toolName : String)
  deriving Repr, DecidableEq, Inhabited

/-- The immediate action requested by a partially parsed driver state. -/
def immediateAction (s : State) : Option ImmediateAction :=
  if s.helpRequested then some .help
  else s.common.versionRequest.map .version

private def updateCommon (f : CommonOptions.State → CommonOptions.State)
    (s : State) : State :=
  { s with common := f s.common }

private def liftCommonAction : action CommonOptions.State → action State
  | .Set f => .Set (updateCommon f)
  | .Unset f => .Unset (updateCommon f)
  | .Self f => .Self fun text s => updateCommon (f text) s
  | .String f => .String fun value s => updateCommon (f value) s
  | .Integer f => .Integer fun value s => updateCommon (f value) s
  | .SelfResult f => .SelfResult fun text s =>
      match f text s.common with
      | .ok s' => .ok (updateCommon (fun _ => s') s)
      | .error e => .error e
  | .Ignore => .Ignore
  | .Unit f => .Unit (updateCommon f)

private def liftCommonSpec (spec : List (pattern × action CommonOptions.State)) :
    List (pattern × action State) :=
  spec.map fun (p, a) => (p, liftCommonAction a)

private def assemblerView (s : State) : Assembler.State :=
  { flags := s.common.flags
    gnuToolchain := Configuration.defaultConfig.gnuToolchain }

private def updateAssembler (f : Assembler.State → Assembler.State) (s : State) : State :=
  let a := f (assemblerView s)
  { s with common := { s.common with flags := a.flags } }

private def liftAssemblerAction : action Assembler.State → action State
  | .Set f => .Set (updateAssembler f)
  | .Unset f => .Unset (updateAssembler f)
  | .Self f => .Self fun text s => updateAssembler (f text) s
  | .String f => .String fun value s => updateAssembler (f value) s
  | .Integer f => .Integer fun value s => updateAssembler (f value) s
  | .SelfResult f => .SelfResult fun text s =>
      match f text (assemblerView s) with
      | .ok s' => .ok (updateAssembler (fun _ => s') s)
      | .error e => .error e
  | .Ignore => .Ignore
  | .Unit f => .Unit (updateAssembler f)

private def liftAssemblerSpec (spec : List (pattern × action Assembler.State)) :
    List (pattern × action State) :=
  spec.map fun (p, a) => (p, liftAssemblerAction a)

private def updateLinkerWithOrder (before after : Driveraux.ActionState)
    (s : State) : State :=
  let added :=
    if before.actions.length ≤ after.actions.length then
      let count := after.actions.length - before.actions.length
      (after.actions.take count).reverse.map
        (fun action => .linker (action.transform action.argument))
    else
      []
  { s with linker := after, inputOrder := added.reverse ++ s.inputOrder }

private def updateLinker (f : Driveraux.ActionState → Driveraux.ActionState)
    (s : State) : State :=
  updateLinkerWithOrder s.linker (f s.linker) s

private def liftLinkerAction : action Driveraux.ActionState → action State
  | .Set f => .Set (updateLinker f)
  | .Unset f => .Unset (updateLinker f)
  | .Self f => .Self fun text s => updateLinker (f text) s
  | .String f => .String fun value s => updateLinker (f value) s
  | .Integer f => .Integer fun value s => updateLinker (f value) s
  | .SelfResult f => .SelfResult fun text s =>
      match f text s.linker with
      | .ok s' => .ok (updateLinker (fun _ => s') s)
      | .error e => .error e
  | .Ignore => .Ignore
  | .Unit f => .Unit (updateLinker f)

private def liftLinkerSpec (spec : List (pattern × action Driveraux.ActionState)) :
    List (pattern × action State) :=
  spec.map fun (p, a) => (p, liftLinkerAction a)

/-! ## Diagnostics and common driver mutations -/

private def runDiag (d : Diagnostics.Diag α) (state : Diagnostics.DiagState) :
    Diagnostics.DiagState :=
  match Diagnostics.Diag.run d state with
  | .ok (_, state') => state'
  | .error abort => abort.state

private def processDiagnosticOption (argument : String) (s : State) :
    Except CmdError State :=
  match Diagnostics.Diag.run (Diagnostics.process_option argument) s.common.diagnostics with
  | .ok (true, diagnostics) =>
      .ok { s with common := { s.common with diagnostics := diagnostics } }
  | .ok (false, _) =>
      .error (.invalid s!"Unknown option `{argument}'")
  | .error abort =>
      .ok { s with common := { s.common with diagnostics := abort.state } }

private def processMaxErrors (argument : String) (s : State) : Except CmdError State :=
  let value := (argument.drop "-fmax-errors=".length).toString
  match value.toInt? with
  | none => .error (.integerArgument "-fmax-errors" value)
  | some limit =>
      let maxError := if limit > 0 then limit.toNat else 0
      .ok { s with common := { s.common with diagnostics :=
        { s.common.diagnostics with max_error := maxError } } }

private def processDiagnosticFormat (argument : String) (s : State) : Except CmdError State :=
  let value := (argument.drop "-fdiagnostics-format=".length).toString
  match Diagnostics.parse_loc_format value with
  | some format =>
      .ok { s with common := { s.common with diagnostics :=
        { s.common.diagnostics with diagnostics_format := format } } }
  | none =>
      .error (.invalid s!"Invalid value '{value}' in '-fdiagnostics-format={value}'")

private def processWarningAsError (argument : String) (s : State) : Except CmdError State :=
  let warning := (argument.drop "-Werror=".length).toString
  match Diagnostics.warning_of_string warning with
  | some _ => processDiagnosticOption argument s
  | none =>
      let diagnostics := runDiag (Diagnostics.unknown_warning argument) s.common.diagnostics
      .ok { s with common := { s.common with diagnostics := diagnostics } }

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
  , (.Exact "-W", .SelfResult processDiagnosticOption)
  , (.Prefix "-W", .SelfResult processDiagnosticOption) ]

private def setFlag (f : Clflags → Clflags) (s : State) : State :=
  updateCommon (fun c => { c with flags := f c.flags }) s

private def liftFlagsAction : action Clflags → action State
  | .Set f => .Set (setFlag f)
  | .Unset f => .Unset (setFlag f)
  | .Self f => .Self fun text s => setFlag (f text) s
  | .String f => .String fun value s => setFlag (f value) s
  | .Integer f => .Integer fun value s => setFlag (f value) s
  | .SelfResult f => .SelfResult fun text s =>
      match f text s.common.flags with
      | .ok flags => .ok (setFlag (fun _ => flags) s)
      | .error e => .error e
  | .Ignore => .Ignore
  | .Unit f => .Unit (setFlag f)

private def liftFlagsSpec (spec : List (pattern × action Clflags)) :
    List (pattern × action State) :=
  spec.map fun (p, a) => (p, liftFlagsAction a)

private def setBool (f : Bool → Clflags → Clflags) (value : Bool) : State → State :=
  setFlag (f value)

private def fOpt (name : String) (f : Bool → Clflags → Clflags) :
    List (pattern × action State) :=
  [ (.Exact ("-f" ++ name), .Set (setBool f true))
  , (.Exact ("-fno-" ++ name), .Set (setBool f false)) ]

private def unsupportedPicOption (optionName : String) (s : State) : State :=
  let diagnostics := runDiag
    (Diagnostics.warning Diagnostics.no_loc .Unnamed
      s!"option {optionName} not supported on this platform, ignored")
    s.common.diagnostics
  { s with common := { s.common with diagnostics := diagnostics } }

private def setPic (config : Configuration.Config) (value : Bool) (s : State) : State :=
  if config.picSupported then
    setBool (fun x flags => { flags with option_fpic := x }) value s
  else unsupportedPicOption "-fpic" s

private def setPie (config : Configuration.Config) (value : Bool) (s : State) : State :=
  if config.picSupported then
    setBool (fun x flags => { flags with option_fpie := x }) value s
  else unsupportedPicOption "-fpie" s

private def unsetPic (s : State) : State :=
  setBool (fun x flags => { flags with option_fpic := x }) false s

private def unsetPie (s : State) : State :=
  setBool (fun x flags => { flags with option_fpie := x }) false s

private def alignmentError (_optionName value : String) (s : State) : State :=
  let diagnostics := runDiag
    (Diagnostics.error Diagnostics.no_loc
      s!"requested alignment {value} is not a power of 2") s.common.diagnostics
  { s with common := { s.common with diagnostics := diagnostics } }

private def isPowerOfTwo (n : Int) : Bool :=
  n > 0 && n.toNat &&& (n.toNat - 1) == 0

private def setFunctionAlignment (n : Int) (s : State) : State :=
  if isPowerOfTwo n then
    setFlag (fun flags => { flags with option_falignfunctions := some n.toNat }) s
  else alignmentError "-falign-functions" (toString n) s

private def setBranchAlignment (n : Int) (s : State) : State :=
  if isPowerOfTwo n then
    setFlag (fun flags => { flags with option_falignbranchtargets := n.toNat }) s
  else alignmentError "-falign-branch-targets" (toString n) s

private def setConditionalAlignment (n : Int) (s : State) : State :=
  if isPowerOfTwo n then
    setFlag (fun flags => { flags with option_faligncondbranchs := n.toNat }) s
  else alignmentError "-falign-cond-branches" (toString n) s

private def setAllOptimizations (value : Bool) (s : State) : State :=
  setFlag (fun flags =>
    { flags with
      option_ftailcalls := value
      option_fifconversion := value
      option_fconstprop := value
      option_fcse := value
      option_fredundancy := value
      option_finline := value
      option_finline_functions_called_once := value }) s

private def setLanguageFlags (value : Bool) (s : State) : State :=
  updateCommon (fun c =>
    { c with flags :=
      { c.flags with
        option_flongdouble := value
        option_fstruct_passing := value
        option_fvararg_calls := value
        option_funprototyped := value
        option_fpacked_structs := value
        option_finline_asm := value
        option_funstructured_switch := value } }) s

private def setMain (name : String) (s : State) :=
  setFlag (fun flags => { flags with main_function_name := name }) s

/-! ## Input and linker action recording -/

private def pushInput (kind : InputKind) (filename : String) (s : State) : State :=
  { s with
    pending := { kind, filename } :: s.pending
    inputOrder := .source { kind, filename } :: s.inputOrder
    numSourceFiles := s.numSourceFiles + 1
    numInputFiles := s.numInputFiles + 1 }

private def pushLinkerInput (filename : String) (s : State) : State :=
  { s with
    linker := Driveraux.push_linker_arg filename s.linker
    inputOrder := .linker filename :: s.inputOrder
    numInputFiles := s.numInputFiles + 1 }

private def pushSdumpFolder (folder : String) (s : State) : State :=
  { s with sdumpFolder := some folder }

private def addToolchainOption (value : String) (s : State) : State :=
  { s with
    common :=
      { s.common with
        flags :=
          { s.common.flags with
            prepro_options := value :: "-t" :: s.common.flags.prepro_options
            assembler_options := value :: "-t" :: s.common.flags.assembler_options } }
    linker := Driveraux.push_linker_arg value
      (Driveraux.push_linker_arg "-t" s.linker)
    inputOrder := .linker value :: .linker "-t" :: s.inputOrder }

private def targetActions (config : Configuration.Config) : List (pattern × action State) :=
  let processorActions :=
    if config.arch == "arm" then
      if config.model == "armv6" then
        [(.Exact "-marm", .Ignore)]
      else
        [ (.Exact "-mthumb", .Set
            (setBool (fun value flags => { flags with option_mthumb := value }) true))
        , (.Exact "-marm", .Unset
            (setBool (fun value flags => { flags with option_mthumb := value }) false)) ]
    else
      []
  let toolchainActions :=
    if config.gnuToolchain then []
    else [(.Exact "-t", .String addToolchainOption)]
  processorActions ++ toolchainActions

private def inputActions : List (pattern × action State) :=
  [ (.Suffix ".c", .Self (pushInput .c))
  , (.Suffix ".i", .Self (pushInput .preprocessedC))
  , (.Suffix ".p", .Self (pushInput .preprocessedC))
  , (.Suffix ".s", .Self (pushInput .asm))
  , (.Suffix ".S", .Self (pushInput .preprocessedAsm))
  , (.Suffix ".sx", .Self (pushInput .preprocessedAsm))
  , (.Suffix ".h", .Self (pushInput .header))
  , (.Suffix ".o", .Self pushLinkerInput)
  , (.Suffix ".a", .Self pushLinkerInput)
  , (.Regexp ".*\\.o\\.", .Self pushLinkerInput)
  , (.Suffix ".so", .Self pushLinkerInput) ]

/-! ## Full driver specification -/

private def driverSpecificActions (config : Configuration.Config) :
    List (pattern × action State) :=
  [ (.Exact "-help", .Unit fun s => { s with helpRequested := true })
  , (.Exact "--help", .Unit fun s => { s with helpRequested := true })
  , (.Exact "-c", .Set (setBool (fun x f => { f with option_c := x }) true))
  , (.Exact "-E", .Set (setBool (fun x f => { f with option_E := x }) true))
  , (.Exact "-S", .Set (setBool (fun x f => { f with option_S := x }) true))
  , (.Exact "-o", .String fun value s => setFlag (fun f => { f with option_o := some value }) s)
  , (.Prefix "-o", .Self fun argument s =>
      setFlag (fun f => { f with option_o := some (argument.drop 2).toString }) s)
  , (.Exact "-O0", .Unit (setAllOptimizations false))
  , (.Exact "-O", .Unit (setAllOptimizations true))
  , (.Regexp "-O[123]$", .Unit (setAllOptimizations true))
  , (.Exact "-Os", .Set (setBool (fun x f => { f with option_Osize := x }) true))
  , (.Exact "-Obranchless", .Set (setBool (fun x f => { f with option_Obranchless := x }) true))
  , (.Exact "-ffloat-const-prop", .Integer fun n s =>
      setFlag (fun f => { f with option_ffloatconstprop := n.toNat }) s)
  , (.Exact "-fsmall-data", .Integer fun n s =>
      setFlag (fun f => { f with option_small_data := n.toNat }) s)
  , (.Exact "-fsmall-const", .Integer fun n s =>
      setFlag (fun f => { f with option_small_const := n.toNat }) s)
  , (.Exact "-falign-functions", .Integer setFunctionAlignment)
  , (.Exact "-falign-branch-targets", .Integer setBranchAlignment)
  , (.Exact "-falign-cond-branches", .Integer setConditionalAlignment)
  , (.Exact "-fpic", .Unit (setPic config true))
  , (.Exact "-fPIC", .Unit (setPic config true))
  , (.Exact "-fno-pic", .Unit unsetPic)
  , (.Exact "-fno-PIC", .Unit unsetPic)
  , (.Exact "-fpie", .Unit (setPie config true))
  , (.Exact "-fPIE", .Unit (setPie config true))
  , (.Exact "-fno-pie", .Unit unsetPie)
  , (.Exact "-fno-PIE", .Unit unsetPie)
  , (.Exact "-dprepro", .Set (setBool (fun x f => { f with option_dprepro := x }) true))
  , (.Exact "-dparse", .Set (setBool (fun x f => { f with option_dparse := x }) true))
  , (.Exact "-dc", .Set (setBool (fun x f => { f with option_dcmedium := x }) true))
  , (.Exact "-dclight", .Set (setBool (fun x f => { f with option_dclight := x }) true))
  , (.Exact "-dcminor", .Set (setBool (fun x f => { f with option_dcminor := x }) true))
  , (.Exact "-drtl", .Set (setBool (fun x f => { f with option_drtl := x }) true))
  , (.Exact "-dltl", .Set (setBool (fun x f => { f with option_dltl := x }) true))
  , (.Exact "-dalloctrace", .Set (setBool (fun x f => { f with option_dalloctrace := x }) true))
  , (.Exact "-dmach", .Set (setBool (fun x f => { f with option_dmach := x }) true))
  , (.Exact "-dasm", .Set (setBool (fun x f => { f with option_dasm := x }) true))
  , (.Exact "-dall", .Unit fun s =>
      setFlag (fun f =>
        { f with
          option_dprepro := true
          option_dparse := true
          option_dcmedium := true
          option_dclight := true
          option_dcminor := true
          option_drtl := true
          option_dltl := true
          option_dalloctrace := true
          option_dmach := true
          option_dasm := true }) s)
  , (.Exact "-sdump", .Set (setBool (fun x f => { f with option_sdump := x }) true))
  , (.Exact "-sdump-suffix", .String fun value s =>
      { setFlag (fun f => { f with option_sdump := true }) s with sdumpSuffix := value })
  , (.Exact "-sdump-folder", .String fun value s => pushSdumpFolder value s)
  , (.Exact "-interp", .Set (setBool (fun x f => { f with option_interp := x }) true))
  , (.Exact "-interp-fuel", .Integer fun value s =>
      { s with interpreterFuel := some value.toNat })
  , (.Exact "-interp-string-limit", .Integer fun value s =>
      { s with interpreterStringLimit := some value.toNat })
  , (.Exact "-quiet", .Unit fun s => { s with interpreterTrace := 0 })
  , (.Exact "-trace", .Unit fun s => { s with interpreterTrace := 2 })
  , (.Exact "-random", .Unit fun s => { s with interpreterMode := .Random })
  , (.Exact "-all", .Unit fun s => { s with interpreterMode := .All })
  , (.Exact "-main", .String setMain)
  , (.Prefix "-", .SelfResult fun argument _ =>
      .error (.invalid s!"Unknown option `{argument}'")) ] ++
  fOpt "common" (fun value f => { f with option_fcommon := value }) ++
  fOpt "tailcalls" (fun value f => { f with option_ftailcalls := value }) ++
  fOpt "if-conversion" (fun value f => { f with option_fifconversion := value }) ++
  fOpt "const-prop" (fun value f => { f with option_fconstprop := value }) ++
  fOpt "cse" (fun value f => { f with option_fcse := value }) ++
  fOpt "redundancy" (fun value f => { f with option_fredundancy := value }) ++
  fOpt "inline" (fun value f => { f with option_finline := value }) ++
  fOpt "inline-functions-called-once"
    (fun value f => { f with option_finline_functions_called_once := value }) ++
  fOpt "fpu" (fun value f => { f with option_ffpu := value }) ++
  -- GCC/CompCert compatibility alias retained by `driver/Driver.ml`.
  fOpt "sse" (fun value f => { f with option_ffpu := value })

def actions (config : Configuration.Config := Configuration.defaultConfig) :
    List (pattern × action State) :=
  liftCommonSpec (version_options tool_name) ++
  liftCommonSpec (CommonOptions.general_options ++ CommonOptions.language_support_options) ++
  liftCommonSpec (Frontend.prepro_actions_for config) ++
  liftAssemblerSpec (Assembler.assembler_actions_for config.gnuToolchain) ++
  liftLinkerSpec (Linker.linker_actions_for config) ++
  liftFlagsSpec (DebugInit.debugging_actions_for config.gnuToolchain) ++
  diagnosticActions ++ targetActions config ++
  (if Version.buildnr != "" then
    [(.Exact "-dump-mnemonics", .String fun value s =>
      { s with dumpMnemonics := some value })]
   else []) ++
  driverSpecificActions config ++ inputActions

/-! ## Parsing and validation -/

private def parseArguments (spec : List (pattern × action State)) :
    List String → State → Except CmdError State
  | [], state => .ok state
  | argument :: rest, state =>
      if (immediateAction state).isSome then
        .ok state
      else
        match Commandline.find_action argument spec with
        | none => .error (.unknown argument)
        | some (.Set update) => parseArguments spec rest (update state)
        | some (.Unset update) => parseArguments spec rest (update state)
        | some (.Self update) => parseArguments spec rest (update argument state)
        | some (.SelfResult update) =>
            match update argument state with
            | .ok state => parseArguments spec rest state
            | .error error => .error error
        | some (.String update) =>
            match rest with
            | value :: remaining => parseArguments spec remaining (update value state)
            | [] => .error (.expectsArgument argument)
        | some (.Integer update) =>
            match rest with
            | value :: remaining =>
                match value.toInt? with
                | some number => parseArguments spec remaining (update number state)
                | none => .error (.integerArgument argument value)
            | [] => .error (.expectsArgument argument)
        | some .Ignore =>
            match rest with
            | _ :: remaining => parseArguments spec remaining state
            | [] => .error (.expectsArgument argument)
        | some (.Unit update) => parseArguments spec rest (update state)

/-- Parse in command-line order and stop as soon as help or version requests
    immediate successful exit.  This mirrors the source actions, which call
    `exit 0` from inside `Commandline.parse_cmdline`. -/
def parse (argv : List String) (config : Configuration.Config := Configuration.defaultConfig)
    (state : State := {}) : Except CmdError State :=
  if argv.isEmpty then .ok state
  else parseArguments (actions config) (argv.drop 1) state

def parseArray (argv : Array String) (config : Configuration.Config := Configuration.defaultConfig)
    (state : State := {}) : Except CmdError State :=
  parse argv.toList config state

def nolink (flags : Clflags) : Bool :=
  flags.option_c || flags.option_S || flags.option_E || flags.option_interp

inductive ObjectTarget : Type where
  | named (filename : String)
  | temporary
  deriving Repr, DecidableEq, Inhabited

def object_filename (s : State) (source : String) : ObjectTarget :=
  if nolink s.common.flags then
    .named (Driveraux.output_filename s.common.flags s.common.flags.option_c source ".o")
  else .temporary

def planned_inputs (s : State) : List InputAction := s.pending.reverse

def linker_arguments (s : State) : List String := Driveraux.perform_actions s.linker

private def planned_order (s : State) : List OrderedInput :=
  if s.inputOrder.isEmpty then
    (planned_inputs s).map .source ++ (linker_arguments s).map .linker
  else
    s.inputOrder.reverse

/-! ## Explicit compilation schedule

CompCert's driver executes source actions while parsing the command line, then
passes the resulting object names to the linker.  The executable Lean driver
is not yet allowed to hide those effects behind process-global references, so
we expose the same schedule as a typed pure plan.  The eventual runtime owns
the filesystem and process steps; the compiler frontend supplies the
`compileC` callback at the `Cabs → Csyntax` boundary. -/

/-- A file produced by a planned phase.  Temporary files carry a stable plan
    identity as well as their suffix, so two source files cannot alias one
    another.  The suffix is retained for `Driveraux.tmp_file`. -/
inductive Artifact : Type where
  | stdout
  | named (path : String)
  | temporary (identity : Nat) (suffix : String)
  deriving Repr, DecidableEq, Inhabited

/-- A linker input is either a generated artifact or an explicit command-line
    argument such as `-lfoo` or `-Ldir`. -/
inductive LinkInput : Type where
  | artifact (file : Artifact)
  | argument (text : String)
  deriving Repr, DecidableEq, Inhabited

/-- One observable phase in the pure driver schedule. -/
inductive PlanAction : Type where
  | preprocess (source : String) (output : Artifact)
  | compileC (source : String) (preprocessed : Artifact) (output : Artifact)
  | interpret (source : String) (preprocessed : Artifact)
  | assemble (input : Artifact) (output : Artifact)
  | link (executable : Artifact) (files : List LinkInput)
  deriving Repr, DecidableEq, Inhabited

/-- The complete phase schedule and generated object artifacts. -/
structure CompilationPlan : Type where
  actions : List PlanAction
  sourceOutputs : List Artifact := []
  deriving Repr, Inhabited

private def outputArtifact (path : String) : Artifact :=
  if path == "-" then .stdout else .named path

private def temporaryIdentity (sourceIndex phase : Nat) : Nat :=
  sourceIndex * 3 + phase

private def temporaryArtifact (sourceIndex phase : Nat) (suffix : String) : Artifact :=
  .temporary (temporaryIdentity sourceIndex phase) suffix

private def objectArtifact (s : State) (source : String) (sourceIndex : Nat) : Artifact :=
  match object_filename s source with
  | .named filename => .named filename
  | .temporary => temporaryArtifact sourceIndex 2 ".o"

private def preprocessedArtifact (s : State) (source : String) (sourceIndex : Nat) : Artifact :=
  if s.common.flags.option_dprepro then
    .named (Driveraux.output_filename s.common.flags false source ".i")
  else
    temporaryArtifact sourceIndex 0 ".i"

private def compileObjectPlan (s : State) (source : String) (sourceIndex : Nat)
    (input : Artifact) :
    List PlanAction × Artifact :=
  let asm :=
    if s.common.flags.option_dasm then
      .named (Driveraux.output_filename s.common.flags false source ".s")
    else
      temporaryArtifact sourceIndex 1 ".s"
  let obj := objectArtifact s source sourceIndex
  ([.compileC source input asm, .assemble asm obj], obj)

private def planC (s : State) (source : String) (sourceIndex : Nat) :
    List PlanAction × Option Artifact :=
  if s.common.flags.option_E then
    ([.preprocess source
        (outputArtifact (Driveraux.output_filename_default s.common.flags "-"))], none)
  else
    let pre := preprocessedArtifact s source sourceIndex
    let prep := .preprocess source pre
    if s.common.flags.option_interp then
      ([prep, .interpret source pre], none)
    else if s.common.flags.option_S then
      let asm := .named (Driveraux.output_filename s.common.flags true source ".s")
      ([prep, .compileC source pre asm], none)
    else
      let (rest, obj) := compileObjectPlan s source sourceIndex pre
      (prep :: rest, some obj)

private def planPreprocessedC (s : State) (source : String) (sourceIndex : Nat) :
    List PlanAction × Option Artifact :=
  let input := .named source
  if s.common.flags.option_interp then
    ([.interpret source input], none)
  else if s.common.flags.option_S then
    let asm := .named (Driveraux.output_filename s.common.flags true source ".s")
    ([.compileC source input asm], none)
  else
    let (actions, obj) := compileObjectPlan s source sourceIndex input
    (actions, some obj)

private def planAssembly (s : State) (source : String) (sourceIndex : Nat) :
    List PlanAction × Option Artifact :=
  let obj := objectArtifact s source sourceIndex
  ([.assemble (.named source) obj], some obj)

private def planPreprocessedAssembly (s : State) (source : String) (sourceIndex : Nat) :
    List PlanAction × Option Artifact :=
  if s.common.flags.option_E then
    ([.preprocess source
        (outputArtifact (Driveraux.output_filename_default s.common.flags "-"))], none)
  else
    let pre := temporaryArtifact sourceIndex 0 ".s"
    let obj := objectArtifact s source sourceIndex
    ([.preprocess source pre, .assemble pre obj], some obj)

private def planHeader (s : State) (source : String) : Except CmdError (List PlanAction × Option Artifact) :=
  if s.common.flags.option_E then
    .ok ([.preprocess source
      (outputArtifact (Driveraux.output_filename_default s.common.flags "-"))], none)
  else
    .error (.invalid s!"input file {source} ignored (not in -E mode)")

private def planInput (s : State) (input : InputAction) (sourceIndex : Nat) :
    Except CmdError (List PlanAction × Option Artifact) :=
  match input.kind with
  | .c => .ok (planC s input.filename sourceIndex)
  | .preprocessedC => .ok (planPreprocessedC s input.filename sourceIndex)
  | .asm => .ok (planAssembly s input.filename sourceIndex)
  | .preprocessedAsm => .ok (planPreprocessedAssembly s input.filename sourceIndex)
  | .header => planHeader s input.filename

/-- Construct the pure phase schedule for a validated command line. -/
def validate (s : State) : Except CmdError State :=
  if s.numInputFiles = 0 then
    .error (.invalid "no input file")
  else if !s.common.flags.option_E &&
      s.pending.any (·.kind == .header) then
    let filename := s.pending.find? (·.kind == .header) |>.map (·.filename) |>.getD ""
    .error (.invalid s!"input file {filename} ignored (not in -E mode)")
  else if nolink s.common.flags && s.common.flags.option_o.isSome && s.numSourceFiles ≥ 2 then
    .error (.invalid "ambiguous '-o' option (multiple source files)")
  else if !s.common.flags.option_interp && s.common.flags.main_function_name != "main" then
    .error (.invalid "option '-main' requires option '-interp'")
  else if s.interpreterFuel == some 0 then
    .error (.invalid "argument to option '-interp-fuel' must be a positive integer")
  else if s.interpreterStringLimit == some 0 then
    .error (.invalid "argument to option '-interp-string-limit' must be a positive integer")
  else if s.common.flags.option_interp && s.interpreterFuel.isNone then
    .error (.invalid "option '-interp' requires a positive '-interp-fuel N' limit")
  else if s.common.flags.option_interp && s.interpreterStringLimit.isNone then
    .error (.invalid "option '-interp' requires a positive '-interp-string-limit N' limit")
  else if !s.common.flags.option_interp && s.interpreterFuel.isSome then
    .error (.invalid "option '-interp-fuel' is only valid with option '-interp'")
  else if !s.common.flags.option_interp && s.interpreterStringLimit.isSome then
    .error (.invalid "option '-interp-string-limit' is only valid with option '-interp'")
  else .ok s

private abbrev PlanState := List PlanAction × List Artifact × List LinkInput × Nat

/-- The original fold step, named so the scheduling invariant can be stated
    independently of the command-line parser. -/
private def scheduleStep (s : State) (acc : PlanState) (event : OrderedInput) :
    Except CmdError PlanState := do
  let (actionsSoFar, outputsSoFar, linkInputsSoFar, sourceIndex) := acc
  match event with
  | .linker argument =>
    pure (actionsSoFar, outputsSoFar, linkInputsSoFar ++ [.argument argument], sourceIndex)
  | .source input =>
    let (actions, output) ← planInput s input sourceIndex
    let (newOutputs, newLinkInputs) := match output with
      | some artifact =>
        ([artifact], [.artifact artifact])
      | none => ([], [])
    pure (actionsSoFar ++ actions, outputsSoFar ++ newOutputs,
      linkInputsSoFar ++ newLinkInputs, sourceIndex + 1)

/-- Construct the pure phase schedule for a validated command line. -/
def compilation_plan (s : State) : Except CmdError CompilationPlan := do
  let s ← validate s
  let (phaseActions, outputs, linkInputs, _) ←
    (planned_order s).foldlM (scheduleStep s) ([], [], [], 0)
  let linkActions :=
    if nolink s.common.flags || linkInputs.isEmpty then []
    else [.link (.named (Driveraux.output_filename_default s.common.flags "a.out")) linkInputs]
  pure { actions := phaseActions ++ linkActions, sourceOutputs := outputs }

/-! ## Compiler input coverage for non-interpreter plans -/

/-- The input projected to its source name when a C translation is requested.
    As in `planPreprocessedC`, explicitly preprocessed units take the C
    compiler path even when `-E` is present. -/
private def requestedUnit (s : State) : OrderedInput → Option String
  | .source ⟨.c, name⟩ => if s.common.flags.option_E then none else some name
  | .source ⟨.preprocessedC, name⟩ => some name
  | _ => none

/-- Translation requests in command-line order, retaining duplicates. -/
def requestedUnits (s : State) : List String :=
  (planned_order s).filterMap (requestedUnit s)

/-- Project a schedule to its file-compilation calls, omitting tool calls. -/
def PlanAction.compiledSource : PlanAction → Option String
  | .compileC name _ _ => some name
  | _ => none

private def Covers (actions : List PlanAction) (units : List String) : Prop :=
  (∀ n i, PlanAction.interpret n i ∉ actions) ∧
  actions.filterMap PlanAction.compiledSource = units

private theorem Covers.append {as bs : List PlanAction} {xs ys : List String}
    (a : Covers as xs) (b : Covers bs ys) : Covers (as ++ bs) (xs ++ ys) := by
  refine ⟨?_, by rw [List.filterMap_append, a.2, b.2]⟩
  intro n i h
  exact (List.mem_append.mp h).elim (a.1 n i) (b.1 n i)

private theorem input_covered {s : State} (normal : s.common.flags.option_interp = false)
    (input : InputAction) {index : Nat} {actions : List PlanAction} {out : Option Artifact}
    (h : planInput s input index = .ok (actions, out)) :
    Covers actions (requestedUnit s (.source input)).toList := by
  rcases input with ⟨kind, name⟩
  cases kind <;> cases he : s.common.flags.option_E <;> cases hs : s.common.flags.option_S <;>
    simp only [planInput, planC, planPreprocessedC, planAssembly, planPreprocessedAssembly,
      planHeader, he, hs, normal, Bool.false_eq_true, if_false, if_true, compileObjectPlan] at h <;>
    cases h <;> simp [Covers, requestedUnit, PlanAction.compiledSource, he]

private theorem step_covered {s : State} (normal : s.common.flags.option_interp = false)
    {acc acc' : PlanState} {units : List String} (inv : Covers acc.1 units)
    {event : OrderedInput} (h : scheduleStep s acc event = .ok acc') :
    Covers acc'.1 (units ++ (requestedUnit s event).toList) := by
  rcases acc with ⟨actions, outputs, links, index⟩
  cases event with
  | linker arg =>
    cases h
    simpa only [requestedUnit, Option.toList_none, List.append_nil] using inv
  | source input =>
    simp only [scheduleStep] at h
    cases hi : planInput s input index with
    | error e => rw [hi] at h; contradiction
    | ok pair =>
      rcases pair with ⟨next, out⟩
      rw [hi] at h
      have hi' := input_covered normal input hi
      cases out <;> cases h <;> exact inv.append hi'

private theorem fold_covered {s : State} (normal : s.common.flags.option_interp = false)
    (events : List OrderedInput) {acc acc' : PlanState} {units : List String}
    (inv : Covers acc.1 units)
    (h : events.foldlM (scheduleStep s) acc = .ok acc') :
    Covers acc'.1 (units ++ events.filterMap (requestedUnit s)) := by
  induction events generalizing acc units with
  | nil =>
    cases h
    simpa using inv
  | cons event rest ih =>
    rw [List.foldlM_cons] at h
    cases he : scheduleStep s acc event with
    | error e => rw [he] at h; contradiction
    | ok next =>
      rw [he] at h
      have hc := ih (step_covered normal inv he) h
      cases hu : requestedUnit s event <;>
        simpa [List.filterMap_cons, hu, List.append_assoc] using hc

private theorem validated_state {s t : State} (h : validate s = .ok t) : t = s := by
  unfold validate at h
  repeat' first | split at h | contradiction
  exact (Except.ok.inj h).symm

/-- Exact order and multiplicities of all C source requests retained by
    planning. No interpreted action can cause an early return in this mode. -/
theorem compilation_plan_sources {s : State} {plan : CompilationPlan}
    (normal : s.common.flags.option_interp = false) (h : compilation_plan s = .ok plan) :
    (∀ n i, PlanAction.interpret n i ∉ plan.actions) ∧
    plan.actions.filterMap PlanAction.compiledSource = requestedUnits s := by
  unfold compilation_plan at h
  cases hs : validate s with
  | error e => rw [hs] at h; contradiction
  | ok s' =>
    have eq := validated_state hs
    subst s'
    simp only [hs, bind, Except.bind] at h
    cases hf : (planned_order s).foldlM (scheduleStep s) ([], [], [], 0) with
    | error e => rw [hf] at h; contradiction
    | ok acc =>
      rcases acc with ⟨actions, outputs, links, index⟩
      have hc := fold_covered normal (planned_order s) (units := []) (by simp [Covers]) hf
      rw [hf] at h
      cases h
      simp only [List.nil_append] at hc
      change Covers (actions ++ _) (requestedUnits s)
      rw [← List.append_nil (requestedUnits s)]
      apply Covers.append hc
      split <;> simp [Covers, PlanAction.compiledSource]

def parseAndValidate (argv : List String)
    (config : Configuration.Config := Configuration.defaultConfig)
    (state : State := {}) : Except CmdError State := do
  let state ← parse argv config state
  if (immediateAction state).isSome then pure state else validate state

def target_help (config : Configuration.Config := Configuration.defaultConfig) : String :=
  if config.arch == "arm" && config.model != "armv6" then
    "Target processor options:\n" ++
    "  -mthumb        Use Thumb2 instruction encoding\n" ++
    "  -marm          Use classic ARM instruction encoding\n"
  else
    ""

def optimization_help : String :=
  "Optimization options: (use -fno-<opt> to turn off -f<opt>)\n" ++
  "  -O             Optimize the compiled code [on by default]\n" ++
  "  -O0            Do not optimize the compiled code\n" ++
  "  -O1 -O2 -O3    Synonymous for -O\n" ++
  "  -Os            Optimize for code size in preference to code speed\n" ++
  "  -Obranchless   Prefer branch-free instruction sequences\n" ++
  "  -ftailcalls    Optimize function calls in tail position [on]\n" ++
  "  -fconst-prop   Perform global constant propagation [on]\n" ++
  "  -ffloat-const-prop <n>  Control float constant propagation\n" ++
  "                 (0: none, 1: limited, 2: full; default is full)\n" ++
  "  -fcse          Perform common subexpression elimination [on]\n" ++
  "  -fredundancy   Perform redundancy elimination [on]\n" ++
  "  -finline       Perform inlining of functions [on]\n" ++
  "  -finline-functions-called-once  Integrate functions used by one caller [on]\n" ++
  "  -fif-conversion  Generate conditional moves where profitable [on]\n"

def code_generation_help (config : Configuration.Config := Configuration.defaultConfig) : String :=
  let picHelp :=
    if config.picSupported then
      "  -fpic / -fPIC  Generate position-independent code [off]\n" ++
      "  -fpie / -fPIE  Generate position-independent executables [on]\n"
    else
      "  -fpic / -fPIC  Unsupported by this configuration; ignored with a warning\n" ++
      "  -fpie / -fPIE  Unsupported by this configuration; ignored with a warning\n"
  "Code generation options: (use -fno-<opt> to turn off -f<opt>)\n" ++
  picHelp ++
  "  -fcommon       Put uninitialized globals in the common section [on]\n" ++
  "  -falign-functions <n>  Align function entry points to <n> bytes\n" ++
  "  -fsmall-data <n>  Compatibility option; no effect on x86-64\n" ++
  "  -fsmall-const <n>  Compatibility option; no effect on x86-64\n" ++
  "  -falign-branch-targets <n>  PowerPC-only compatibility option; no effect on x86-64\n" ++
  "  -falign-cond-branches <n>  PowerPC-only compatibility option; no effect on x86-64\n" ++
  "  -ffpu / -fsse  Compatibility options; no effect on x86-64\n"

def tracing_help : String :=
  "Tracing options:\n" ++
  "  -dprepro       Save preprocessed C in <file>.i\n" ++
  "  -dparse        Save parsed and elaborated C in <file>.parsed.c\n" ++
  "  -dc            Save generated CompCert C in <file>.compcert.c\n" ++
  "  -dclight       Save generated Clight in <file>.light.c\n" ++
  "  -dcminor       Save generated Cminor in <file>.cm\n" ++
  "  -drtl          Save RTL stages in <file>.rtl.<n>\n" ++
  "  -dltl          Save LTL after register allocation in <file>.ltl\n" ++
  "  -dalloctrace   Save register-allocation trace in <file>.alloctrace\n" ++
  "  -dmach         Save generated Mach code in <file>.mach\n" ++
  "  -dasm          Save generated assembly in <file>.s\n" ++
  "  -dall          Enable all -d dump options above\n" ++
  "  -sdump         Unsupported on x86-64; accepted as a compatibility no-op\n" ++
  "  -sdump-suffix <suffix>  Configure the unsupported x86-64 JSON dump\n" ++
  "  -sdump-folder <dir>  Configure the unsupported x86-64 JSON dump\n"

def usage_string (config : Configuration.Config := Configuration.defaultConfig) : String :=
  CommonOptions.version_string tool_name ++
  "Usage: ccomp [options] <source files>\n" ++
  "Recognized source files: .c .i .p .s .S .sx .o .a .h\n" ++
  "  -c             Compile to object file only\n" ++
  "  -E             Preprocess only\n" ++
  "  -S             Compile to assembler only\n" ++
  "  -o <file>      Generate output in <file>\n" ++
  Frontend.prepro_help config ++
  CommonOptions.language_support_help ++
  DebugInit.debugging_help config.gnuToolchain ++
  optimization_help ++
  code_generation_help config ++
  target_help config ++
  Assembler.assembler_help ++
  Linker.linker_help config ++
  tracing_help ++
  CommonOptions.general_help ++
  Diagnostics.warning_help ++
  "Interpreter mode:\n" ++
  "  -interp        Execute given .c files using the reference interpreter\n" ++
  "  -interp-fuel <n>  Stop after <n> transitions (frontier levels with -all); <n> must be positive\n" ++
  "  -interp-string-limit <n>  Limit interpreted C-string reads to <n> bytes; <n> must be positive\n" ++
  "  -quiet         Suppress diagnostic messages for the interpreter\n" ++
  "  -trace         Have the interpreter produce a detailed trace of reductions\n" ++
  "  -random        Randomize execution order\n" ++
  "  -all           Simulate all possible execution orders\n" ++
  "  -main <name>   Start executing at function <name> instead of main()\n"

/-! ## Focused source-compatible contracts -/

private def parsed : State :=
  match parse ["ccomp", "-O0", "-I", "inc", "-c", "-o", "out.o", "unit.c"] with
  | .ok state => state
  | .error _ => {}

#guard parsed.common.flags.option_ftailcalls == false
#guard parsed.common.flags.prepro_options == ["inc", "-I"]
#guard parsed.common.flags.option_c == true
#guard parsed.common.flags.option_o == some "out.o"
#guard planned_inputs parsed == [{ kind := .c, filename := "unit.c" }]
#guard object_filename parsed "unit.c" == .named "out.o"
#guard nolink parsed.common.flags == true
#guard match compilation_plan parsed with
  | .ok plan => plan.actions.length == 3 && plan.sourceOutputs == [.named "out.o"]
  | .error _ => false
#guard match parse ["ccomp", "unit.c"] with
  | .ok state => match compilation_plan state with
      | .ok plan => plan.actions.length == 4
      | .error _ => false
  | .error _ => false
#guard match parse ["ccomp", "one.c", "lib.o", "-lfoo", "two.c"] with
  | .ok state => match compilation_plan state with
      | .ok plan =>
        plan.sourceOutputs == [.temporary 2 ".o", .temporary 5 ".o"] &&
        plan.actions ==
          [ .preprocess "one.c" (.temporary 0 ".i")
          , .compileC "one.c" (.temporary 0 ".i") (.temporary 1 ".s")
          , .assemble (.temporary 1 ".s") (.temporary 2 ".o")
          , .preprocess "two.c" (.temporary 3 ".i")
          , .compileC "two.c" (.temporary 3 ".i") (.temporary 4 ".s")
          , .assemble (.temporary 4 ".s") (.temporary 5 ".o")
          , .link (.named "a.out")
              [ .artifact (.temporary 2 ".o")
              , .argument "lib.o"
              , .argument "-lfoo"
              , .artifact (.temporary 5 ".o") ] ]
      | .error _ => false
  | .error _ => false
#guard match parse ["ccomp", "-g2", "unit.c"] with
  | .ok s => s.common.flags.option_g && s.common.flags.option_gdepth == 2
  | .error _ => false
#guard usage_string.contains "-gdwarf-3"
#guard match parseAndValidate ["ccomp", "header.h"] with
  | .ok _ => false
  | .error _ => true
#guard match parse ["ccomp", "-t", "tof", "unit.c"]
    { Configuration.defaultConfig with gnuToolchain := false } with
  | .ok s => s.common.flags.prepro_options == ["tof", "-t"] &&
      linker_arguments s == ["-t", "tof"]
  | .error _ => false
#guard match parse ["ccomp", "-fsse", "unit.c"] with
  | .ok s => s.common.flags.option_ffpu
  | .error _ => false
#guard match parse ["ccomp", "-fno-sse", "unit.c"] with
  | .ok s => !s.common.flags.option_ffpu
  | .error _ => false
#guard match parse ["ccomp", "-mthumb", "unit.c"]
    { Configuration.defaultConfig with arch := "arm", model := "armv7" } with
  | .ok s => s.common.flags.option_mthumb
  | .error _ => false
#guard match parse ["ccomp", "-mthumb", "-marm", "unit.c"]
    { Configuration.defaultConfig with arch := "arm", model := "armv7" } with
  | .ok s => !s.common.flags.option_mthumb
  | .error _ => false
#guard match parse ["ccomp", "-mthumb", "unit.c"] with
  | .ok _ => false
  | .error _ => true
#guard (target_help
  { Configuration.defaultConfig with arch := "arm", model := "armv7" }).contains "-mthumb"
#guard match parseAndValidate
    ["ccomp", "-interp", "-interp-fuel", "100", "-interp-string-limit", "4096", "unit.c"] with
  | .ok s => s.interpreterFuel == some 100 && s.interpreterStringLimit == some 4096
  | .error _ => false
#guard match parseAndValidate
    ["ccomp", "-interp", "-interp-fuel", "0", "-interp-string-limit", "4096", "unit.c"] with
  | .error (.invalid message) => message.contains "positive integer"
  | _ => false
#guard match parseAndValidate
    ["ccomp", "-interp", "-interp-fuel", "many", "-interp-string-limit", "4096", "unit.c"] with
  | .error (.integerArgument "-interp-fuel" "many") => true
  | _ => false
#guard match parseAndValidate ["ccomp", "-interp", "unit.c"] with
  | .error (.invalid message) => message.contains "-interp-fuel N"
  | _ => false
#guard match parseAndValidate
    ["ccomp", "-interp-fuel", "100", "-interp-string-limit", "4096", "unit.c"] with
  | .error (.invalid message) => message.contains "only valid"
  | _ => false
#guard usage_string.contains "-interp-string-limit <n>"
#guard match parse ["ccomp", "-help", "-unknown"] with
  | .ok state => immediateAction state == some .help
  | .error _ => false
#guard match parse ["ccomp", "--version", "-help"] with
  | .ok state => immediateAction state == some (.version tool_name)
  | .error _ => false
#guard match parse ["ccomp", "-unknown", "-help"] with
  | .error (.invalid _) => true
  | _ => false
#guard match parse ["ccomp", "-o", "-help"] with
  | .ok state => immediateAction state == none && state.common.flags.option_o == some "-help"
  | .error _ => false
#guard match parse ["ccomp", "-fmax-errors=abc", "-version"] with
  | .error (.integerArgument "-fmax-errors" "abc") => true
  | _ => false
#guard match parse ["ccomp", "-fmax-errors=-1", "-version"] with
  | .ok state => state.common.diagnostics.max_error == 0 &&
      immediateAction state == some (.version tool_name)
  | .error _ => false
#guard match parse ["ccomp", "-fdiagnostics-format=bogus", "-version"] with
  | .error (.invalid message) => message.contains "Unknown option"
  | _ => false
#guard match parse ["ccomp", "-Werror=bogus", "unit.c"] with
  | .ok state => state.common.diagnostics.messages.size == 1
  | .error _ => false

end LCC.Driver
