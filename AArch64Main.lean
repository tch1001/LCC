/-
  Entry point of `lcc-aarch64`, the C compiler for AArch64 Linux and macOS.

  The command line, the schedule of phases and the calls of the external
  tools are those of the `lcc` driver. Preprocessing, compilation and the
  configuration are specific to the target. The translation from CompCert C
  to assembly is the one of LCC.AArch64.Compiler; the front end, the printer
  and this driver are not verified.

  Not available: -g and -dalloctrace.
-/
import LCC.AArch64.Dumps
import LCC.AArch64.InterpRuntime
import LCC.AArch64.Pipeline
import LCC.Driver.Pipeline
import LCC.Lib.Responsefile

namespace LCC.AArch64.Main
open LCC.Driver

/-- Without a configuration file: cross compilation for Linux by clang. -/
def defaultConfig : Configuration.Config :=
  { Configuration.defaultConfig with
    arch := "aarch64", model := "default"
    prepro := ["clang", "--target=aarch64-linux-gnu", "-U__GNUC__", "-U__clang__",
      "-U__clang_major__", "-U__clang_minor__", "-U__SIZEOF_INT128__", "-E"]
    asm := ["clang", "--target=aarch64-linux-gnu", "-c"]
    linker := ["clang", "--target=aarch64-linux-gnu", "-fuse-ld=lld", "-no-pie"] }

def abiOf (c : Configuration.Config) : Except String Archi.AbiKind :=
  match c.arch, c.abi, c.system, c.isBigEndian with
  | "aarch64", "standard", "linux", false => .ok .AAPCS64
  | "aarch64", "apple", "macos", false => .ok .Apple
  | _, _, _, _ => .error "lcc-aarch64 supports only aarch64-linux and aarch64-macos"

def loadConfiguration (argv : List String) : IO Configuration.Config := do
  let dir := ((← IO.appPath).parent.getD ".").toString
  let env ← IO.getEnv "COMPCERT_CONFIG"
  let args := argv.toArray
  match ← Configuration.locateConfigFile args env (← IO.currentDir).toString dir with
  | some file => match ← Configuration.loadFile file with
    | .ok config => return config
    | .error e => throw (.userError e.message)
  | none =>
    if (Configuration.search_argv "-conf" args).isSome || env.isSome ||
        (Configuration.search_argv "-target" args).isSome then
      throw (.userError "cannot find the configuration file")
    return defaultConfig

/-- `Frontend.preprocess_command` with the ABI macros of the target. -/
def preprocessCommand (abi : Archi.AbiKind) (config : Configuration.Config) (flags : Clflags)
    (source : String) : List String :=
  letI : ABI := ⟨abi⟩
  let wchar := LCC.Cparser.Cprint.name_of_ikind (Cparser.Cutil.wchar_ikind ())
  (Frontend.preprocess_command config flags source).map fun a =>
    if a.startsWith "-D__COMPCERT_WCHAR_TYPE__=" then "-D__COMPCERT_WCHAR_TYPE__=" ++ wchar else a

def preprocess (abi : Archi.AbiKind) (s : Pipeline.Session) (source output : String) : IO Unit := do
  Driveraux.ensure_inputfile_exists source
  let style := match s.config.responseFileStyle with
    | .Gnu => .Gnu
    | .Diab => .Diab
    | .Unsupported => .Unsupported
  let status ← Driveraux.command (preprocessCommand abi s.config s.flags source)
    (stdout := if output = "-" then none else some ⟨output⟩)
    (cfg := { verbose := s.flags.option_v, responseFileStyle := style })
  if status ≠ 0 then
    if output ≠ "-" then Driveraux.safe_remove ⟨output⟩
    throw (.userError s!"preprocessing of {source} failed")

def options (abi : Archi.AbiKind) (s : Pipeline.Session) : AArch64.Pipeline.Options :=
  { abi, flags := s.flags, diagnostics := s.state.common.diagnostics, argv := s.argv }

def write (files : List (String × String)) : IO Unit :=
  files.forM fun (file, text) => IO.FS.writeFile ⟨file⟩ text

/-- The C front end on a preprocessed file, with the files of -dparse and
    -dc. -/
def parse (abi : Archi.AbiKind) (s : Pipeline.Session) (source input : String) :
    IO AArch64.Pipeline.Source := do
  let stderr ← IO.getStderr
  let text ← Pipeline.readPreprocessed input
  match AArch64.Pipeline.parse (options abi s) source text with
  | .error lines =>
    lines.forM stderr.putStrLn
    throw (.userError Pipeline.frontEndErrorMessage)
  | .ok (unit, warnings) =>
    warnings.forM stderr.putStrLn
    write (AArch64.Dumps.frontEnd (options abi s) source text)
    return unit

/-- The assembly file is that of `Pipeline.assembly`, with or without the
    files of -dclight, -dcminor, -drtl, -dltl and -dmach. -/
def compile (abi : Archi.AbiKind) (s : Pipeline.Session) (source input output : String) :
    IO Unit := do
  let unit ← parse abi s source input
  write (AArch64.Dumps.backend (options abi s) source unit)
  match AArch64.Pipeline.assembly (options abi s) unit with
  | .error e => throw (.userError s!"{source}: {e}")
  | .ok text => Pipeline.emitAssembly output text

/-- The reference interpreter, whose steps are those of `Csem` for the
    target by `Cexec.do_step_sound` and `do_step_complete`. -/
def interpret (abi : Archi.AbiKind) (s : Pipeline.Session) (source input : String) :
    IO (Option UInt32) := do
  let some executionFuel := s.state.interpreterFuel
    | throw (.userError "-interp requires -interp-fuel N")
  let some maxStringBytes := s.state.interpreterStringLimit
    | throw (.userError "-interp requires -interp-string-limit N")
  let unit ← parse abi s source input
  let _ : ABI := ⟨abi⟩
  let mode : AArch64.Interp.Mode := match s.state.interpreterMode with
    | .First => .First
    | .Random => .Random
    | .All => .All
  let result ← AArch64.InterpRuntime.runDetailed
    { executionFuel, maxStringBytes, mode, trace := s.state.interpreterTrace }
    unit.program unit.atoms
  match result.completion with
  | .allCompleted => return none
  | completion => return some completion.exitStatus

def run (abi : Archi.AbiKind) (s : Pipeline.Session) : PlanAction → IO (Option UInt32)
  | .preprocess source output => do
    preprocess abi s source (← s.artifactPath output)
    return none
  | .compileC source input output => do
    compile abi s source (← s.artifactPath input) (← s.artifactPath output)
    return none
  | .interpret source input => do interpret abi s source (← s.artifactPath input)
  | action => Pipeline.runAction s action

def unavailable (f : Clflags) : List String :=
  [("-g", f.option_g), ("-dalloctrace", f.option_dalloctrace)].filterMap fun (name, used) =>
    if used then some name else none

def fail (message : String) : IO UInt32 := do
  IO.eprintln s!"lcc-aarch64: error: {message}"
  return 2

def driver (argv : List String) : IO UInt32 := do
  let argv ← match ← Responsefile.expandArgs argv with
    | .ok argv => pure argv
    | .error e => throw (.userError e.message)
  let commandLine := "lcc-aarch64" :: argv
  let config ← loadConfiguration commandLine
  let abi ← IO.ofExcept (abiOf config)
  let initial : Driver.State := { common := { flags := { Clflags.defaultFlags with
    stdlib_path := config.stdlibPath
    use_standard_headers := config.hasStandardHeaders
    option_fpie := config.picSupported } } }
  match Driver.parse commandLine config (← Pipeline.initializeDiagnosticsColor initial) with
  | .error e => fail e.message
  | .ok state =>
    if state.helpRequested then
      IO.print (Driver.usage_string config)
      return 0
    if let some tool := state.common.versionRequest then
      IO.print (CommonOptions.version_string tool)
      return 0
    let diagnostics := state.common.diagnostics
    for m in diagnostics.messages do IO.eprintln (m.render diagnostics.diagnostics_format)
    if diagnostics.num_errors > 0 then return 2
    let state := { state with common := { state.common with
      diagnostics := { diagnostics with messages := #[] } } }
    if let options@(_ :: _) := unavailable state.common.flags then
      return ← fail s!"not available for AArch64: {" ".intercalate options}"
    match Driver.compilation_plan state with
    | .error e => fail e.message
    | .ok plan =>
      let session : Pipeline.Session :=
        { temporaries := ← IO.mkRef {}, timers := ← IO.mkRef {}
          frontEnd := Pipeline.defaultFrontEnd, state, config, argv }
      try
        for action in plan.actions do
          if let some status ← run abi session action then return status
        return 0
      finally session.cleanup

def main (argv : List String) : IO UInt32 := do
  try driver argv catch e =>
    if toString e = Pipeline.frontEndErrorMessage then return 2 else fail (toString e)

end LCC.AArch64.Main

def main := LCC.AArch64.Main.main
