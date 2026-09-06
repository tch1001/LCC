/-
  LCC — Lean C Compiler
  Port of CompCert `driver/CommonOptions.ml`.

  CompCert installs these options as closures over global refs.  The Lean
  rendering keeps the same command-line patterns but threads Clflags and the
  diagnostic warning state through an explicit `State`.
-/
import LCC.Driver.Clflags
import LCC.Driver.Version
import LCC.Lib.Commandline
import LCC.Cparser.Diagnostics

namespace LCC.CommonOptions

open LCC
open LCC.Commandline
open LCC.Cparser

structure State : Type where
  flags : Clflags := Clflags.defaultFlags
  diagnostics : Diagnostics.DiagState := {}
  versionRequest : Option String := none
deriving Repr, Inhabited

def defaultState : State := {}

private def updateFlags (update : Clflags → Clflags) (state : State) : State :=
  { state with flags := update state.flags }

private def lowerAsciiChar (c : Char) : Char :=
  if 'A' ≤ c && c ≤ 'Z' then Char.ofNat (c.toNat + ('a'.toNat - 'A'.toNat)) else c

private def lowerAscii (text : String) : String :=
  String.ofList (text.toList.map lowerAsciiChar)

private def setStd (text : String) (state : State) : Except CmdError State :=
  let standard := lowerAscii text
  match standard with
  | "c99" =>
      pure { state with
        flags := { state.flags with option_std := standard }
        diagnostics := state.diagnostics.activate_warning .Celeven_extension }
  | "c11" | "c18" =>
      pure { state with
        flags := { state.flags with option_std := standard }
        diagnostics := state.diagnostics.deactivate_warning .Celeven_extension }
  | _ =>
      .error (.invalid s!"wrong -std option: unknown standard '{standard}'")

private def languageFieldSetters : List (Bool → Clflags → Clflags) :=
  [ (fun value flags => { flags with option_flongdouble := value })
  , (fun value flags => { flags with option_fstruct_passing := value })
  , (fun value flags => { flags with option_fvararg_calls := value })
  , (fun value flags => { flags with option_funprototyped := value })
  , (fun value flags => { flags with option_fpacked_structs := value })
  , (fun value flags => { flags with option_finline_asm := value })
  , (fun value flags => { flags with option_funstructured_switch := value })
  ]

private def setLanguageFlags (value : Bool) (state : State) : State :=
  { state with flags :=
      languageFieldSetters.foldl (fun flags setter => setter value flags) state.flags }

private def fOpt (name : String) (setter : Bool → Clflags → Clflags) :
    List (pattern × action State) :=
  [ (.Exact ("-f" ++ name),
      .Set (updateFlags (setter true)))
  , (.Exact ("-fno-" ++ name),
      .Set (updateFlags (setter false)))
  ]

private def stdAction : action State :=
  .SelfResult fun argument state =>
    let value := (argument.drop ("-std=".length)).toString
    setStd value state

/-- Options affecting language support and the C front end. -/
def language_support_options : List (pattern × action State) :=
  [ (.Prefix "-std=", stdAction)
  , (.Exact "-fall", .Unit (setLanguageFlags true))
  , (.Exact "-fnone", .Unit (setLanguageFlags false))
  , (.Exact "-fbitfields", .Unit id)
  ] ++
  fOpt "longdouble" (fun value flags => { flags with option_flongdouble := value }) ++
  fOpt "struct-passing" (fun value flags => { flags with option_fstruct_passing := value }) ++
  fOpt "vararg-calls" (fun value flags => { flags with option_fvararg_calls := value }) ++
  fOpt "unprototyped" (fun value flags => { flags with option_funprototyped := value }) ++
  fOpt "unstructured-switch"
    (fun value flags => { flags with option_funstructured_switch := value }) ++
  fOpt "packed-structs" (fun value flags => { flags with option_fpacked_structs := value }) ++
  fOpt "inline-asm" (fun value flags => { flags with option_finline_asm := value })

/-- A pure version string matching CompCert's `CommonOptions.version_string`. -/
def version_string (toolName : String) : String :=
  if Version.buildnr != "" && Version.tag != "" && Version.branch != "" then
    s!"The CompCert {toolName}, Release: {Version.version}, Build: {Version.buildnr}, Tag: {Version.tag}, Branch: {Version.branch}\n"
  else
    s!"The CompCert {toolName}, version {Version.version}\n"

/-- Version flags record an explicit request for the eventual executable
    driver to print and exit; they do not perform process termination here. -/
def version_options (toolName : String) : List (pattern × action State) :=
  [ (.Exact "-version", .Unit fun state => { state with versionRequest := some toolName })
  , (.Exact "--version", .Unit fun state => { state with versionRequest := some toolName })
  ]

/-- General driver options shared by the compiler, assembler, and linker. -/
def general_options : List (pattern × action State) :=
  [ (.Exact "-conf", .Ignore)
  , (.Exact "-target", .Ignore)
  , (.Exact "-v", .Set (updateFlags fun flags => { flags with option_v := true }))
  , (.Exact "-stdlib", .String (fun value state =>
      { state with flags := { state.flags with stdlib_path := value } }))
  , (.Exact "-timings", .Set (updateFlags fun flags => { flags with option_timings := true }))
  ]

def language_support_help : String :=
  "Language support options (use -fno-<opt> to turn off -f<opt>) :\n" ++
  "  -std=c99  or  -std=c11  or  -std=c18\n" ++
  "                 Choose the ISO C language standard used: C99, C11 or C18.\n" ++
  "  -flongdouble   Treat 'long double' as 'double' [off]\n" ++
  "  -fstruct-passing  Support passing structs and unions by value as function\n" ++
  "                    results or function arguments [off]\n" ++
  "  -fvararg-calls Support calls to variable-argument functions [on]\n" ++
  "  -funprototyped Support calls to old-style functions without prototypes [on]\n" ++
  "  -funstructured-switch Support non-structured 'switch' statements [off]\n" ++
  "  -fpacked-structs  Emulate packed structs [off]\n" ++
  "  -finline-asm   Support inline 'asm' statements [off]\n" ++
  "  -fall          Activate all language support options above\n" ++
  "  -fnone         Turn off all language support options above\n" ++
  "  -fbitfields    Ignored (bit fields are now implemented natively)\n"

def general_help : String :=
  "General options:\n" ++
  "  -stdlib <dir>  Set the path of the Compcert run-time library\n" ++
  "  -v             Print external commands before invoking them\n" ++
  "  -timings       Show the time spent in various compiler passes\n" ++
  "  -version       Print the version string and exit\n" ++
  "  -target <value> Generate code for the given target\n" ++
  "  -conf <file>   Read configuration from file\n" ++
  "  @<file>        Read command line options from <file>\n"

end LCC.CommonOptions
