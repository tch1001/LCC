/-
  Integration test. Invoke the real driver command on a fixed fixture
  with and without -P. No source or candidate is executed.
-/
import LCC.Driver.PreprocessComplete
import LCC.Driver.Frontend

open LCC
open LCC.Cparser.Preprocess

#print axioms validate_sound
#print axioms Driver.Preprocess.validatedRun_sound
#print axioms Driver.Preprocess.validatedRun_checked
#print axioms validated_iff
#print axioms validate_iff_of_run
#print axioms Driver.Preprocess.checkedRun_complete
#print axioms Driver.Preprocess.validatedRun_complete

private def source : String := "#define N 42\nint n = N;\n"

#guard validate {} source "# 1 \"input.c\" 1 3 4\nint n=42;\n" == some "int n = 42 ;\n"
#guard validate {} source "int n = 41;\n" == none
#guard validate {} source "int n = 4 2;\n" == none
#guard validate {} source "int n = 4\\\n2;\n" == none
#guard validate {} source "int n = 42;\n#pragma pack(1)\n" == none
#guard validate {} source "# 1 \"x.c\" 5\nint n = 42;\n" == none
#guard validate {} source "#define N 42\nint n=42;\n" == none
#guard validate {} source "int n = 42;\nint x;\n" == none
#guard validate {} source "int n=42" == none
#guard validate {} source "int n=42;/*\n" == none
#guard validate {} "int x = a + + b;\n" "int x=a++b;\n" == none

def main : IO Unit := do
  let src := "tests/preprocess/check.c"
  let input ← IO.FS.readFile src
  let headerText ← IO.FS.readFile "tests/preprocess/constants.h"
  let env : Env :=
    { headers := [("\"constants.h\"", headerText)]
      predefined := [("__COMPCERT__", 1)] }
  for markers in [true, false] do
    let flags : Clflags :=
      { option_std := "c11", use_standard_headers := false
        prepro_options := if markers then ["-nostdinc"] else ["-P", "-nostdinc"] }
    let cmd :: args := Frontend.preprocess_command Configuration.defaultConfig flags src
      | throw (IO.userError "empty preprocessing command")
    let output ← IO.Process.output { cmd, args := args.toArray }
    unless output.exitCode == 0 do throw (IO.userError output.stderr)
    let candidate := output.stdout
    unless (candidate.contains "#") == markers do
      throw (IO.userError "unexpected marker mode")
    let some (.ok (translation, diagnostics)) :=
      Driver.Preprocess.validatedRun env { flags } src input candidate
      | throw (IO.userError s!"candidate did not validate and compile\n{candidate}")
    let (_, atoms, declAtom) := translation.toCallbackOutput
    let some id := Atoms.lookup atoms "answer" | throw (IO.userError "missing answer")
    unless diagnostics.num_errors == 0 && C2C.atom_is_static declAtom id do
      throw (IO.userError "unexpected translation")
    let edited := candidate.replace "40" "41"
    unless edited != candidate && (validate env input edited).isNone do
      throw (IO.userError "altered output was accepted")
    unless (validate env (input.replace "return NAME" "return 0") candidate).isNone do
      throw (IO.userError "output accepted against an altered source")
    let other := { env with headers := [("\"constants.h\"", headerText.replace "40" "41")] }
    unless (validate other input candidate).isNone do
      throw (IO.userError "output accepted against an altered header")
    IO.println s!"checked {cmd} -E with markers={markers}, rejected all three mutations"
