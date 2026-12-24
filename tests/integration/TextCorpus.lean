/-
  Unedited programs of tests/c from their raw text to the expanded Asm, with
  what they print. `compileText` is the function of the theorem about the
  raw text and the expanded Asm. For each program the text and the exit value
  that it proves go to `DIR/NAME.c.out`. The headers for stdio and stdlib are
  small test files, as in tests/PreprocessCorpus.lean. Best compiled with
  tests/lean-native.sh.
  usage: TextCorpus.lean SOURCE-BUDGET ASM-BUDGET DIR NAME...
-/
import LCC.Driver.Integration.ObjectImage
import LCC.Driver.Preprocess

#print axioms LCC.Integration.Source.compileText_correct
#print axioms LCC.Integration.Source.compileConsoleText_correct

open LCC LCC.Integration
open Cparser.CSemantics.Objects.Console (printed)

def result (r : LCC.Int32) (t : Trace) : ByteArray :=
  ⟨((printed t).map Nat.toUInt8).toArray⟩ ++ s!"exit {r.toInt}\n".toUTF8

def say (s : String) : IO Unit := do (← IO.getStdout).putStrLn s

def main (args : List String) : IO Unit := do
  let steps :: budget :: dir :: names := args
    | throw (IO.userError "usage: TextCorpus.lean SOURCE-BUDGET ASM-BUDGET DIR NAME...")
  let runtime := (← IO.getEnv "CCOMP_INCLUDE").getD "../runtime/include"
  let fixtures := "tests/preprocess/include"
  let headers ← [("stdarg.h", runtime), ("stddef.h", runtime), ("stdio.h", fixtures),
      ("stdlib.h", fixtures)].mapM fun (name, dir) => do
    return ("<" ++ name ++ ">", ← IO.FS.readFile (dir ++ "/" ++ name))
  let env : Cparser.Preprocess.Env :=
    { headers, predefined := [("__STDC__", 1), ("__STDC_HOSTED__", 1),
        ("__STDC_VERSION__", 201112), ("__COMPCERT__", 1), ("WAVE_LEVEL", 4)]
      aliases := [("__COMPCERT_WCHAR_TYPE__", "int"), ("WAVE_NAME", "sol")] }
  for name in names do
    let path := "tests/c/" ++ name ++ ".c"
    let source ← IO.FS.readFile path
    let flags : Clflags :=
      { use_standard_headers := false, option_std := "c11"
        prepro_options := ["-nostdinc", "-I" ++ fixtures, "-I" ++ runtime, "-DWAVE_LEVEL=4",
          "-DWAVE_NAME=sol"].reverse
        option_fstruct_passing := source.startsWith "// FLAGS: -fstruct-passing\n"
        option_funstructured_switch := source.startsWith "// FLAGS: -funstructured-switch\n" }
    let cmd :: gcc := Frontend.preprocess_command Configuration.defaultConfig flags path
      | throw (IO.userError "empty preprocessing command")
    let candidate := (← IO.Process.output {cmd, args := gcc.toArray}).stdout
    match Source.compileText console { flags } steps.toNat! budget.toNat! env path source candidate
        flags.option_fstruct_passing with
    | none => say s!"{name} refused"
    | some (_, r, t, _, _) =>
        IO.FS.writeBinFile s!"{dir}/{name}.c.out" (result r t)
        say s!"{name} valid"
