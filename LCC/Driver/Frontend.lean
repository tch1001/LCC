/-
  LCC — Lean C Compiler
  Port of the preprocessing part of CompCert `driver/Frontend.ml`.

  The command-line layer is pure over `CommonOptions.State`; only execution
  of the configured preprocessor and output-file cleanup use `IO`.  Parsing
  and C-AST conversion are kept as a separate slice because their lexer,
  pre-parser, and elaborator are being completed independently.
-/
import LCC.Driver.Clflags
import LCC.Driver.CommonOptions
import LCC.Driver.Configuration
import LCC.Driver.Driveraux
import LCC.Driver.Version
import LCC.Lib.Commandline
import LCC.Cparser.Cprint
import LCC.Cparser.Cutil
import LCC.Cparser.Diagnostics

namespace LCC.Frontend

open LCC
open LCC.Commandline
open LCC.CommonOptions
open LCC.Cparser

/-! ## Predefined preprocessor macros -/

private def decimalPrefix (chars : List Char) (value : Nat) : Nat × List Char :=
  match chars with
  | c :: rest =>
      if c.isDigit then
        decimalPrefix rest (value * 10 + (c.toNat - '0'.toNat))
      else
        (value, chars)
  | [] => (value, [])

private def versionParts : Nat × Nat :=
  let (major, rest) := decimalPrefix Version.version.toList 0
  match rest with
  | '.' :: minorChars => decimalPrefix minorChars 0 |>.1 |> (·, major)
  | _ => (major, 0)

private def vMajor : Nat := versionParts.2
private def vMinor : Nat := versionParts.1

private def vNumber : Nat :=
  if vMinor < 100 then 100 * vMajor + vMinor else 100 * vMajor

private def basePredefinedMacros : List String :=
  [ "-D__COMPCERT__"
  , s!"-D__COMPCERT_MAJOR__={vMajor}"
  , s!"-D__COMPCERT_MINOR__={vMinor}"
  , s!"-D__COMPCERT_VERSION__={vNumber}"
  , "-U__STDC_IEC_559_COMPLEX__"
  , "-D__STDC_NO_ATOMICS__"
  , "-D__STDC_NO_COMPLEX__"
  , "-D__STDC_NO_THREADS__"
  , "-D__STDC_NO_VLA__" ]

/-- CompCert's predefined C preprocessor macros. -/
def predefined_macros : List String :=
  if Version.buildnr == "" then basePredefinedMacros
  else s!"-D__COMPCERT_BUILDNR__={Version.buildnr}" :: basePredefinedMacros

/-- ABI-dependent macro definitions (`Frontend.abi_macros`). -/
def abi_macros : List String :=
  [s!"-D__COMPCERT_WCHAR_TYPE__={Cprint.name_of_ikind (Cutil.wchar_ikind ())}"]

/-! ## Preprocessor command construction -/

private def includePath (stdlib : String) : String :=
  if stdlib.endsWith "/" then stdlib ++ "include" else stdlib ++ "/include"

private def addPrepro (value : String) (state : CommonOptions.State) : CommonOptions.State :=
  { state with flags :=
      { state.flags with prepro_options := value :: state.flags.prepro_options } }

private def addPreproPair (key value : String) (state : CommonOptions.State) :
    CommonOptions.State :=
  addPrepro value (addPrepro key state)

private def addPreproAndAssembler (key value : String) (state : CommonOptions.State) :
    CommonOptions.State :=
  { state with flags :=
      { state.flags with
        prepro_options := value :: key :: state.flags.prepro_options
        assembler_options := value :: key :: state.flags.assembler_options } }

private def addPreproAndAssemblerValue (value : String) (state : CommonOptions.State) :
    CommonOptions.State :=
  { state with flags :=
      { state.flags with
        prepro_options := value :: state.flags.prepro_options
        assembler_options := value :: state.flags.assembler_options } }

private def addPreproList (values : List String) (state : CommonOptions.State) :
    CommonOptions.State :=
  { state with flags :=
      { state.flags with prepro_options := values.reverse ++ state.flags.prepro_options } }

private def gnuPreproActions : List (pattern × action CommonOptions.State) :=
  [ (.Exact "-M", .Self fun argument state =>
      { addPrepro argument state with flags.option_E := true })
  , (.Exact "-MM", .Self fun argument state =>
      { addPrepro argument state with flags.option_E := true })
  , (.Exact "-MF", .String (addPreproPair "-MF"))
  , (.Exact "-MG", .Self addPrepro)
  , (.Exact "-MP", .Self addPrepro)
  , (.Exact "-MT", .String (addPreproPair "-MT"))
  , (.Exact "-MQ", .String (addPreproPair "-MQ"))
  , (.Exact "-MD", .Self addPrepro)
  , (.Exact "-MMD", .Self addPrepro)
  , (.Exact "-nostdinc", .Self fun argument state =>
      { addPrepro argument state with flags.use_standard_headers := false })
  , (.Exact "-imacros", .String (addPreproPair "-imacros"))
  , (.Exact "-idirafter", .String (addPreproPair "-idirafter"))
  , (.Exact "-isystem", .String (addPreproPair "-isystem"))
  , (.Exact "-iquote", .String (addPreproPair "-iquote"))
  , (.Exact "-P", .Self addPrepro)
  , (.Exact "-C", .Self addPrepro)
  , (.Exact "-CC", .Self addPrepro)
  , (.Prefix "-finput-charset=", .Self addPrepro) ]

/-- Preprocessor-affecting command-line actions for a target configuration. -/
def prepro_actions_for (config : Configuration.Config) :
    List (pattern × action CommonOptions.State) :=
  [ (.Exact "-I", .String (addPreproAndAssembler "-I"))
  , (.Prefix "-I", .Self addPreproAndAssemblerValue)
  , (.Exact "-D", .String (addPreproPair "-D"))
  , (.Prefix "-D", .Self addPrepro)
  , (.Exact "-U", .String (addPreproPair "-U"))
  , (.Prefix "-U", .Self addPrepro)
  , (.Prefix "-Wp,", .Self fun argument state =>
      addPreproList (Driveraux.explode_comma_option argument) state)
  , (.Exact "-Xpreprocessor", .String (fun value => addPrepro value))
  , (.Exact "-include", .String (addPreproPair "-include")) ] ++
  (if config.gnuToolchain then gnuPreproActions else [])

/-- Default-target preprocessor actions. -/
def prepro_actions : List (pattern × action CommonOptions.State) :=
  prepro_actions_for Configuration.defaultConfig

/-- Pure command vector corresponding to `Frontend.preprocess`. -/
def preprocess_command (config : Configuration.Config) (flags : Clflags)
    (ifile : String) : List String :=
  config.prepro ++
  (if config.gnuToolchain then ["-std=" ++ flags.option_std] else []) ++
  predefined_macros ++
  abi_macros ++
  (if flags.use_standard_headers then ["-I" ++ includePath flags.stdlib_path] else []) ++
  flags.prepro_options.reverse ++
  [ifile]

private def driverConfig (config : Configuration.Config) (flags : Clflags) :
    Driveraux.Config :=
  { verbose := flags.option_v
    responseFileStyle := match config.responseFileStyle with
      | .Gnu => .Gnu
      | .Diab => .Diab
      | .Unsupported => .Unsupported }

private def preprocessingAbortMessage : String :=
  -- Keep this equal to `Pipeline.frontEndErrorMessage`.  Importing Pipeline
  -- here would create a cycle because Pipeline executes `Frontend.preprocess`.
  "lcc: front-end errors (already reported)"

/-- CompCert's `Frontend.preprocess` calls `Diagnostics.raise_on_errors`
    before starting an external process.  Diagnostics are buffered in Lean,
    so render them here before translating the abort to the IO boundary. -/
private def raiseOnErrorsBeforePreprocessing (state : CommonOptions.State) : IO Unit := do
  match Diagnostics.Diag.run Diagnostics.raise_on_errors state.diagnostics with
  | .ok _ => pure ()
  | .error abort =>
      let stderr ← IO.getStderr
      for message in abort.state.messages do
        stderr.putStrLn (message.render abort.state.diagnostics_format)
      stderr.putStrLn (Diagnostics.summary_line abort.state.num_errors)
      throw (IO.userError preprocessingAbortMessage)

/-- Execute the configured preprocessor.  A `"-"` output name means stdout;
    nonzero exits remove a named output before reporting the failure. -/
def preprocess (ifile ofile : String) (state : CommonOptions.State := {})
    (config : Configuration.Config := Configuration.defaultConfig) : IO Unit := do
  raiseOnErrorsBeforePreprocessing state
  let output := if ofile == "-" then none else some (System.FilePath.mk ofile)
  let exitCode ← Driveraux.command (preprocess_command config state.flags ifile)
    (stdout := output) (cfg := driverConfig config state.flags)
  if exitCode != 0 then
    if ofile != "-" then Driveraux.safe_remove (System.FilePath.mk ofile)
    Driveraux.command_error "preprocessor" exitCode

def gnu_prepro_help : String :=
  "  -M            Output a rule suitable for make describing the\n" ++
  "                 dependencies of the main source file\n" ++
  "  -MM            Like -M but do not mention system header files\n" ++
  "  -MD            Like -M but writes output to a .d file as a side-\n" ++
  "                 effect of compilation\n" ++
  "  -MMD           Like -MD but do not mention system header files\n" ++
  "  -MF <file>     Specifies file <file> as output file for -M or -MM\n" ++
  "  -MG            Assumes missing header files are generated for -M\n" ++
  "  -MP            Add a phony target for each dependency other than the\n" ++
  "                 main file\n" ++
  "  -MT <target>   Change the target of the rule emitted by -M or -MM\n" ++
  "  -MQ <target>   Like -MT but quotes <target>\n" ++
  "  -nostdinc      Do not search the standard system directories for\n" ++
  "                 header files\n" ++
  "  -imacros <file> Like -include but throws output produced by\n" ++
  "                 preprocessing of <file> away\n" ++
  "  -idirafter <dir> Search <dir> for headers after standard directories\n" ++
  "  -isystem <dir>  Search <dir> before standard directories\n" ++
  "  -iquote <dir>   Search <dir> for quoted includes\n" ++
  "  -P              Do not generate linemarkers\n" ++
  "  -C              Do not discard comments\n" ++
  "  -CC             Do not discard comments during macro expansion\n" ++
  "  -finput-charset=<charset> Set the input character set\n"

def prepro_help (config : Configuration.Config := Configuration.defaultConfig) : String :=
  "Preprocessing options:\n" ++
  "  -I<dir>        Add <dir> to search path for #include files\n" ++
  "  -include <file> Process <file> as if #include appears first\n" ++
  "  -D<symb>=<val> Define preprocessor symbol\n" ++
  "  -U<symb>       Undefine preprocessor symbol\n" ++
  "  -Wp,<opt>      Pass option <opt> to the preprocessor\n" ++
  "  -Xpreprocessor <opt> Pass <opt> to the preprocessor\n" ++
  (if config.gnuToolchain then gnu_prepro_help else "")

/-! ## Small kernel-checked command-line examples -/

private def exampleParsed : CommonOptions.State :=
  match Commandline.parse_args prepro_actions
      ["-I", "inc", "-DDEBUG", "-Wp,a,b", "-include", "header.h"] {} with
  | .ok state => state
  | .error _ => {}

#guard exampleParsed.flags.prepro_options =
    ["header.h", "-include", "b", "a", "-DDEBUG", "inc", "-I"]

#guard exampleParsed.flags.assembler_options = ["inc", "-I"]

private def examplePrefixInclude : CommonOptions.State :=
  match Commandline.parse_args prepro_actions ["-Iinc"] {} with
  | .ok state => state
  | .error _ => {}

#guard examplePrefixInclude.flags.prepro_options = ["-Iinc"]
#guard examplePrefixInclude.flags.assembler_options = ["-Iinc"]

#guard (preprocess_command Configuration.defaultConfig Clflags.defaultFlags "input.c") =
    Configuration.defaultConfig.prepro ++
      ["-std=c99"] ++ predefined_macros ++ abi_macros ++
      ["-I/usr/local/lib/compcert/include", "input.c"]

end LCC.Frontend
