/-
  LCC — Lean C Compiler
  Port of `debug/DebugInit.ml`'s command-line and implementation-selection
  layer.

  The actual DWARF generators are target/debug backends; this module keeps
  their selection explicit and leaves the callback installation to the
  eventual debug runtime.  The flag behavior and help text are complete.
-/
import LCC.Driver.Clflags
import LCC.Lib.Commandline

namespace LCC.DebugInit

open LCC
open LCC.Commandline

inductive Implementation : Type where
  | none
  | gnu
  | diab
  deriving Repr, DecidableEq, Inhabited

def implementation (flags : Clflags) (gnuToolchain : Bool) : Implementation :=
  if flags.option_g then
    if gnuToolchain then .gnu else .diab
  else .none

def init (flags : Clflags) (gnuToolchain : Bool) : Implementation :=
  implementation flags gnuToolchain

private def setDepth (depth : Nat) (flags : Clflags) : Clflags :=
  { flags with option_g := true, option_gdepth := depth }

def gnu_debugging_help : String :=
  "  -gdwarf-2     Generate debug information in DWARF v2 format\n" ++
  "  -gdwarf-3     Generate debug information in DWARF v3 format\n"

def debugging_help (gnuToolchain : Bool := true) : String :=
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
  debugging_actions_for true

#guard (implementation { option_g := true } true) == .gnu
#guard (implementation { option_g := true } false) == .diab
#guard (implementation {} true) == .none
#guard (debugging_actions_for true).length == 7

end LCC.DebugInit
