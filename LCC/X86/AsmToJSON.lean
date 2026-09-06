/-
  LCC — Lean C Compiler
  Port of `x86/AsmToJSON.ml` (OCaml, unverified glue).

  The x86 CompCert target deliberately implements this module as a no-op:
  JSON assembly dumps are produced only by targets that provide a real
  serializer.  We preserve that contract while making the command-line
  mutable references explicit in a small state record.
-/
import LCC.X86.Asm

namespace LCC
namespace AsmToJSON

/-- State corresponding to the OCaml `destination` and `sdump_folder` refs. -/
structure State where
  destination : Option String := none
  sdump_folder : String := ""
deriving Repr, Inhabited

/-- Fresh x86 JSON-dump state. -/
def defaultState : State := {}

/-- The OCaml `destination := ...` update, in pure form. -/
def setDestination (destination : Option String) (state : State := {}) : State :=
  { state with destination }

/-- The OCaml `sdump_folder := ...` update, in pure form. -/
def setSdumpFolder (folder : String) (state : State := {}) : State :=
  { state with sdump_folder := folder }

/-- `AsmToJSON.print_if`: x86 has no JSON serializer, so it emits nothing. -/
def print_if (_state : State) (_prog : Asm.program) (_sourcename : String) : State :=
  _state

/-- `AsmToJSON.pp_mnemonics`: the x86 stub emits no mnemonic list. -/
def pp_mnemonics : String := ""

#guard decide (defaultState.destination = none)
#guard decide ((setDestination (some "x.json")).destination = some "x.json")
#guard decide ((setSdumpFolder "/tmp").sdump_folder = "/tmp")
#guard decide (pp_mnemonics = "")

end AsmToJSON
end LCC
