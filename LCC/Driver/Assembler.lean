/-
  LCC — Lean C Compiler
  Port of CompCert `driver/Assembler.ml`.

  Command construction is pure; only the external assembler invocation and
  failed-output cleanup use `IO`.
-/
import LCC.Driver.Clflags
import LCC.Driver.Configuration
import LCC.Driver.Driveraux
import LCC.Lib.Commandline

namespace LCC.Assembler

open LCC
open LCC.Commandline

structure State : Type where
  flags : Clflags := Clflags.defaultFlags
  gnuToolchain : Bool := Configuration.gnu_toolchain
deriving Repr, Inhabited

def defaultState : State := {}

private def addAssemblerOption (value : String) (state : State) : State :=
  { state with flags :=
      { state.flags with assembler_options := value :: state.flags.assembler_options } }

private def addDiabOptions (value : String) (state : State) : State :=
  let options := (Driveraux.explode_comma_option value).reverse ++
    state.flags.assembler_options
  { state with flags := { state.flags with assembler_options := options } }

private def addXassembler (gnuToolchain : Bool) (value : String) (state : State) : State :=
  if gnuToolchain then
    { state with flags :=
        { state.flags with assembler_options :=
            value :: "-Xassembler" :: state.flags.assembler_options } }
  else
    addAssemblerOption value state

def assembler_actions_for (gnuToolchain : Bool) : List (pattern × action State) :=
  [ (.Prefix "-Wa,", .Self fun argument state =>
      if gnuToolchain then addAssemblerOption argument state
      else addDiabOptions argument state)
  , (.Exact "-Xassembler", .String (addXassembler gnuToolchain))
  ]

def assembler_actions : List (pattern × action State) :=
  assembler_actions_for Configuration.gnu_toolchain

/-- Pure command construction corresponding to `Assembler.assemble`. -/
def assemble_command (config : Configuration.Config) (flags : Clflags)
    (ifile ofile : String) : List String :=
  config.asm ++ ["-o", ofile] ++ flags.assembler_options.reverse ++ [ifile]

private def driverConfig (config : Configuration.Config) (flags : Clflags) :
    Driveraux.Config :=
  { verbose := flags.option_v
    responseFileStyle := match config.responseFileStyle with
      | .Gnu => .Gnu
      | .Diab => .Diab
      | .Unsupported => .Unsupported }

/-- Execute an assembler command and remove its output on failure. -/
def assemble (ifile ofile : String) (flags : Clflags := {})
    (config : Configuration.Config := Configuration.defaultConfig) : IO Unit := do
  let exitCode ← Driveraux.command (assemble_command config flags ifile ofile)
    (cfg := driverConfig config flags)
  if exitCode != 0 then
    Driveraux.safe_remove (System.FilePath.mk ofile)
    Driveraux.command_error "assembler" exitCode

def assembler_help : String :=
  "Assembling options:\n" ++
  "  -Wa,<opt>      Pass option <opt> to the assembler\n" ++
  "  -Xassembler <opt> Pass <opt> as an option to the assembler\n"

#guard match parse_args (assembler_actions_for false) ["-Xassembler", "-tPPC85XX"]
    { defaultState with gnuToolchain := true } with
  | .ok state => state.flags.assembler_options == ["-tPPC85XX"]
  | .error _ => false

#guard match parse_args (assembler_actions_for true) ["-Xassembler", "--fatal-warnings"]
    { defaultState with gnuToolchain := false } with
  | .ok state =>
      state.flags.assembler_options == ["--fatal-warnings", "-Xassembler"]
  | .error _ => false

end LCC.Assembler
