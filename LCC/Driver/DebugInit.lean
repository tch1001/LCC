/-
  LCC — Lean C Compiler
  Port of `debug/DebugInit.ml`'s command-line and implementation-selection
  layer.

  The actual DWARF generators are target/debug backends; this module keeps
  their selection explicit and leaves callback installation to the debug
  runtime.  The flag behavior and help text are complete.
-/
import LCC.Driver.Clflags
import LCC.Driver.Configuration
import LCC.Lib.Commandline

namespace LCC.DebugInit

open LCC
open LCC.Commandline

inductive Implementation : Type where
  | none
  | gnu
  | diab
  deriving Repr, DecidableEq, Inhabited

/-- Select the enabled debug backend.  This is the pure counterpart of
    `DebugInit.init_debug` installing a callback record in `Debug.implem`. -/
def init_debug (gnuToolchain : Bool := Configuration.gnu_toolchain) : Implementation :=
  if gnuToolchain then .gnu else .diab

/-- Select CompCert's all-no-op debug implementation. -/
def init_none : Implementation := .none

/-- Select the debug implementation after command-line parsing. -/
def init (flags : Clflags)
    (gnuToolchain : Bool := Configuration.gnu_toolchain) : Implementation :=
  if flags.option_g then init_debug gnuToolchain else init_none

/-- Descriptive alias retained for callers of the original pure port. -/
def implementation (flags : Clflags)
    (gnuToolchain : Bool := Configuration.gnu_toolchain) : Implementation :=
  init flags gnuToolchain

private def setDepth (depth : Nat) (flags : Clflags) : Clflags :=
  { flags with option_g := true, option_gdepth := depth }

def gnu_debugging_help : String :=
  "  -gdwarf-2     Generate debug information in DWARF v2 format\n" ++
  "  -gdwarf-3     Generate debug information in DWARF v3 format\n"

def debugging_help (gnuToolchain : Bool := Configuration.gnu_toolchain) : String :=
  "Debugging options:\n" ++
  "  -g             Generate debugging information\n" ++
  "  -g<n>          Control generation of debugging information\n" ++
  "                 (<n>=0: none, <n>=1: only globals,\n" ++
  "                  <n>=2: globals + locals without locations, <n>=3: full)\n" ++
  if gnuToolchain then gnu_debugging_help else ""

def gnu_debugging_actions : List (pattern × action Clflags) :=
  [ (.Exact "-gdwarf-2", .Unit fun flags => { flags with option_g := true, option_gdwarf := 2 })
  , (.Exact "-gdwarf-3", .Unit fun flags => { flags with option_g := true, option_gdwarf := 3 }) ]

def debugging_actions_for (gnuToolchain : Bool) : List (pattern × action Clflags) :=
  [ (.Exact "-g", .Unit (setDepth 3))
  , (.Exact "-g0", .Unset (fun flags => { flags with option_g := false }))
  , (.Exact "-g1", .Unit (setDepth 1))
  , (.Exact "-g2", .Unit (setDepth 2))
  , (.Exact "-g3", .Unit (setDepth 3)) ] ++
  if gnuToolchain then gnu_debugging_actions else []

def debugging_actions : List (pattern × action Clflags) :=
  debugging_actions_for Configuration.gnu_toolchain

private def parseDebugging (gnuToolchain : Bool) (arguments : List String)
    (flags : Clflags := {}) : Except CmdError Clflags :=
  parse_args (debugging_actions_for gnuToolchain) arguments flags

private def enablesDepth (argument : String) (depth : Nat) : Bool :=
  match parseDebugging false [argument] { option_gdepth := 99 } with
  | .ok flags => flags.option_g && flags.option_gdepth == depth
  | .error _ => false

private def selectsDwarf (argument : String) (version : Nat) : Bool :=
  match parseDebugging true [argument] { option_gdepth := 1 } with
  | .ok flags =>
      flags.option_g && flags.option_gdwarf == version && flags.option_gdepth == 1
  | .error _ => false

#guard init_debug true == .gnu
#guard init_debug false == .diab
#guard init_none == .none
#guard (init { option_g := true } true) == .gnu
#guard (init { option_g := true } false) == .diab
#guard (init {} true) == .none
#guard (implementation { option_g := true } true) == init { option_g := true } true
#guard enablesDepth "-g" 3
#guard enablesDepth "-g1" 1
#guard enablesDepth "-g2" 2
#guard enablesDepth "-g3" 3
#guard
  match parseDebugging true ["-g0"]
      { option_g := true, option_gdwarf := 2, option_gdepth := 1 } with
  | .ok flags =>
      !flags.option_g && flags.option_gdwarf == 2 && flags.option_gdepth == 1
  | .error _ => false
#guard selectsDwarf "-gdwarf-2" 2
#guard selectsDwarf "-gdwarf-3" 3
#guard
  match parseDebugging false ["-gdwarf-2"] with
  | .error (.unknown "-gdwarf-2") => true
  | _ => false
#guard (debugging_actions_for true).length == 7
#guard (debugging_actions_for false).length == 5
#guard debugging_help false ==
  "Debugging options:\n" ++
  "  -g             Generate debugging information\n" ++
  "  -g<n>          Control generation of debugging information\n" ++
  "                 (<n>=0: none, <n>=1: only globals,\n" ++
  "                  <n>=2: globals + locals without locations, <n>=3: full)\n"
#guard debugging_help true == debugging_help false ++ gnu_debugging_help

end LCC.DebugInit
