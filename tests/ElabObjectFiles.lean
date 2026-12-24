import LCC.Cparser.ElabObjectComplete
import LCC.Driver.FrontendHook

/-!
  The source semantics of objects and its validator on preprocessed files.
  Prints a line `file verdict value value` for each argument after the
  budget, with the values of the source and of the typed program. With the
  option `temps`, expressions can make objects: results of functions and
  compound literals.
-/

open LCC LCC.Cparser LCC.Cparser.ElabProof.Objects

def shown : Option LCC.Int32 → String
  | some v => toString (v.toInt)
  | none => "-"

def verdict (temps : Bool) (n : Nat) (path text : String) : String := Id.run do
  let .ok src := Parse.parse_string path text | return "syntax - -"
  let (initial, gensym) := Driver.FrontendHook.initialEnvironment
  let .ok ((p, _), ds) :=
      Diagnostics.Diag.run (StateT.run (Elab.elab_file src) {initial, gensym}) {}
    | return "elab - -"
  unless (Diagnostics.Diag.run Diagnostics.check_errors ds).isOk do return "elab - -"
  if (table src temps).isNone then return "outside - -"
  unless (if temps then validateTemps src p else validate src p) do return "refused - -"
  let typed := if temps then (CSemantics.Objects.Temp.runLinked .none n p).map Prod.fst
    else CSemantics.Objects.runProgram n p
  return s!"valid {shown (evalProgram n src temps)} {shown typed}"

def main (args : List String) : IO Unit := do
  let (temps, args) := match args with
    | "temps" :: args => (true, args)
    | args => (false, args)
  let n :: files := args | throw (IO.userError "usage: ElabObjectFiles.lean [temps] BUDGET FILE...")
  for f in files do
    let name := (f.splitOn "/").getLast!
    IO.println s!"{name} {verdict temps n.toNat! name (← IO.FS.readFile f)}"
