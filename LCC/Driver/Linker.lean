/-
  LCC — Lean C Compiler
  Port of CompCert `driver/Linker.ml`.

  Linker argument actions and final command construction are pure over an
  explicit deferred-action state; process invocation is isolated in `IO`.
-/
import LCC.Driver.Clflags
import LCC.Driver.Configuration
import LCC.Driver.Driveraux
import LCC.Lib.Commandline

namespace LCC.Linker

open LCC
open LCC.Commandline

private def push (argument : String) (state : Driveraux.ActionState) :
    Driveraux.ActionState :=
  Driveraux.push_linker_arg argument state

private def pushAll (arguments : List String) (state : Driveraux.ActionState) :
    Driveraux.ActionState :=
  arguments.foldl (fun current argument => push argument current) state

def linker_actions_for (config : Configuration.Config) :
    List (pattern × action Driveraux.ActionState) :=
  [ (.Prefix "-l", .Self push)
  , (.Prefix "-L", .Self push)
  , (.Exact "-nostartfiles", .Self fun argument state =>
      if config.gnuToolchain then push argument state else push "-Ws" state)
  ] ++
  (if config.gnuToolchain then
    [ (.Exact "-nodefaultlibs", .Self push)
    , (.Exact "-nostdlib", .Self push)
    , (.Exact "-pie", .Self push)
    , (.Exact "-no-pie", .Self push)
    , (.Exact "-shared", .Self push)
    ]
   else []) ++
  [ (.Exact "-s", .Self push)
  , (.Exact "-static", .Self push)
  , (.Exact "-T", .String fun value state =>
      if config.gnuToolchain then push value (push "-T" state)
      else push ("-Wm" ++ value) state)
  , (.Exact "-Xlinker", .String fun value state =>
      if config.system == "diab" then push ("-Wl," ++ value) state
      else push value state)
  , (.Prefix "-Wl,", .Self push)
  , (.Prefix "-WUl,", .Self fun argument state =>
      pushAll (Driveraux.explode_comma_option argument) state)
  , (.Exact "-u", .String fun value state => push value (push "-u" state))
  ]

def linker_actions : List (pattern × action Driveraux.ActionState) :=
  linker_actions_for Configuration.defaultConfig

/-- Pure command construction corresponding to `Linker.linker`. -/
def linker_command (config : Configuration.Config) (flags : Clflags)
    (executable : String) (files : List String) : List String :=
  config.linker ++ ["-o", executable] ++ files ++
    if config.hasRuntimeLib then
      ["-L" ++ flags.stdlib_path, "-lcompcert"]
    else
      []

private def driverConfig (config : Configuration.Config) (flags : Clflags) :
    Driveraux.Config :=
  { verbose := flags.option_v
    responseFileStyle := match config.responseFileStyle with
      | .Gnu => .Gnu
      | .Diab => .Diab
      | .Unsupported => .Unsupported }

/-- Execute a linker command and report a nonzero exit code as an IO error. -/
def linker (executable : String) (files : List String) (flags : Clflags := {})
    (config : Configuration.Config := Configuration.defaultConfig) : IO Unit := do
  let exitCode ← Driveraux.command (linker_command config flags executable files)
    (cfg := driverConfig config flags)
  if exitCode != 0 then
    Driveraux.command_error "linker" exitCode

def gnu_linker_help : String :=
  "  -nodefaultlibs Do not use the standard system libraries when\n" ++
  "                 linking\n" ++
  "  -nostdlib      Do not use the standard system startup files or\n" ++
  "                 libraries when linking\n" ++
  "  -no-pie        Do not produce a position-independent executable\n" ++
  "  -pie           Produce a position-independent executable\n" ++
  "  -shared        Produce a shared library instead of an executable\n"

def linker_help (config : Configuration.Config := Configuration.defaultConfig) : String :=
  "Linking options:\n" ++
  "  -l<lib>        Link library <lib>\n" ++
  "  -L<dir>        Add <dir> to search path for libraries\n" ++
  "  -nostartfiles  Do not use the standard system startup files when\n" ++
  "                 linking\n" ++
  (if config.gnuToolchain then gnu_linker_help else "") ++
  "  -s             Remove all symbol table and relocation information from the\n" ++
  "                 executable\n" ++
  "  -static        Prevent linking with the shared libraries\n" ++
  "  -T <file>      Use <file> as linker command file\n" ++
  "  -Wl,<opt>      Pass option <opt> to the linker\n" ++
  "  -WUl,<opt>     Pass option <opt> to the gcc or dcc used for linking\n" ++
  "  -Xlinker <opt> Pass <opt> as an option to the linker\n" ++
  "  -u <symb>      Pretend the symbol <symb> is undefined to force linking of\n" ++
  "                 library modules to define it.\n"

private def commonLinkerHelpPrefix : String :=
  "Linking options:\n" ++
  "  -l<lib>        Link library <lib>\n" ++
  "  -L<dir>        Add <dir> to search path for libraries\n" ++
  "  -nostartfiles  Do not use the standard system startup files when\n" ++
  "                 linking\n"

private def commonLinkerHelpSuffix : String :=
  "  -s             Remove all symbol table and relocation information from the\n" ++
  "                 executable\n" ++
  "  -static        Prevent linking with the shared libraries\n" ++
  "  -T <file>      Use <file> as linker command file\n" ++
  "  -Wl,<opt>      Pass option <opt> to the linker\n" ++
  "  -WUl,<opt>     Pass option <opt> to the gcc or dcc used for linking\n" ++
  "  -Xlinker <opt> Pass <opt> as an option to the linker\n" ++
  "  -u <symb>      Pretend the symbol <symb> is undefined to force linking of\n" ++
  "                 library modules to define it.\n"

#guard linker_help {} == commonLinkerHelpPrefix ++ gnu_linker_help ++ commonLinkerHelpSuffix
#guard linker_help { gnuToolchain := false } == commonLinkerHelpPrefix ++ commonLinkerHelpSuffix

end LCC.Linker
