import LCC.Cparser.ElabObjectComplete
import LCC.Cparser.ObjectBuiltin
import LCC.Cparser.ObjectConsole
import LCC.Driver.FrontendHook

/-!
  What preprocessed programs print, by the source semantics and by the typed
  semantics, with typed's model of the C library. For each file the text and
  the exit value go to `DIR/NAME.out`, if the validator accepts the unit and
  both sides have this behavior.
-/

open LCC LCC.Cparser LCC.Cparser.ElabProof.Objects
open CSemantics.Objects.Console (library printed)

/-- Console functions and builtin functions. -/
def model : CSemantics.Objects.Model := library.builtins.model

def result (o : LCC.Int32 × Trace) : ByteArray :=
  ⟨((printed o.2).map Nat.toUInt8).toArray⟩ ++ s!"exit {o.1.toInt}\n".toUTF8

def outcome (n : Nat) (path text : String) : Except String ByteArray := do
  let .ok src := Parse.parse_string path text | throw "syntax"
  let (initial, gensym) := Driver.FrontendHook.initialEnvironment
  let .ok ((p, _), ds) :=
      Diagnostics.Diag.run (StateT.run (Elab.elab_file src) {initial, gensym}) {}
    | throw "elab"
  unless (Diagnostics.Diag.run Diagnostics.check_errors ds).isOk do throw "elab"
  unless validate src p do throw "refused"
  let some a := behave model n src | throw "no value"
  let some b := CSemantics.Objects.runLinked model n p | throw "no typed value"
  let (a, b) := (result a, result b)
  if a.data == b.data then return a else throw "different"

def main (args : List String) : IO Unit := do
  let n :: dir :: files := args
    | throw (IO.userError "usage: ElabObjectOutput.lean BUDGET DIR FILE...")
  for f in files do
    let name := (f.splitOn "/").getLast!
    match outcome n.toNat! name (← IO.FS.readFile f) with
    | .ok bytes => IO.FS.writeBinFile s!"{dir}/{name}.out" bytes; IO.println s!"{name} valid"
    | .error e => IO.println s!"{name} {e}"
