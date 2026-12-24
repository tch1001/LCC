import LCC.Cparser.ElabObjectComplete
import LCC.Cparser.ObjectConsole
import LCC.Cparser.ObjectBuiltin
import LCC.Driver.FrontendHook

/-!
  The text that preprocessed programs print, by the source semantics with
  the console functions. For each file after the budget, a verdict is
  printed. A unit with a value gets a file FILE.out with the printed text
  and a line `exit STATUS`. With the budget 0 nothing is run.
  Best compiled with tests/lean-native.sh.
-/

open LCC LCC.Cparser LCC.Cparser.ElabProof.Objects
open CSemantics.Objects.Console (library printed)

def model : CSemantics.Objects.Model := library.builtins.model

def shown (r : LCC.Int32) (t : Trace) : ByteArray :=
  ⟨((printed t).map Nat.toUInt8).toArray⟩ ++ s!"exit {r.toNat % 256}\n".toUTF8

def verdict (budget : Nat) (path : String) : IO String := do
  let text ← IO.FS.readFile path
  let .ok src := Parse.parse_string path text | return "syntax"
  let (initial, gensym) := Driver.FrontendHook.initialEnvironment
  let .ok ((p, _), ds) := Diagnostics.Diag.run (StateT.run (Elab.elab_file src) {initial, gensym}) {}
    | return "elab"
  unless (Diagnostics.Diag.run Diagnostics.check_errors ds).isOk do return "elab"
  if (table src true).isNone then return "outside"
  unless validateTemps src p do return "refused"
  if budget == 0 then return "valid"
  match behave model budget src true with
  | none => return "novalue"
  | some (r, t) => do IO.FS.writeBinFile (path ++ ".out") (shown r t); return "value"

def main : List String → IO Unit
  | budget :: files => do
      let some n := budget.toNat? | throw (IO.userError "usage: ElabObjectOutput.lean BUDGET FILE...")
      for path in files do IO.println s!"{path} {← verdict n path}"
  | [] => throw (IO.userError "usage: ElabObjectOutput.lean BUDGET FILE...")
