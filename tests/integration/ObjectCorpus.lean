/-
  Unedited programs of tests/c from their raw text to a checked result. The
  checked preprocessor reads the text with an explicit header environment
  and validates the output of gcc. The headers for stdio and stdlib are
  small test files, as in tests/PreprocessCorpus.lean.
-/
import LCC.Driver.Integration.ObjectLanguage
import LCC.Driver.Integration.SourceInput
import LCC.Driver.Preprocess

open LCC LCC.Integration

/-- Programs without output, with the exit value of gcc's code. -/
def programs : List (String × Int) :=
  [("01_return42", 42), ("02_arith", 30), ("03_if_while", 83), ("04_for_break_continue", 100),
   ("05_switch", 83), ("06_goto", 85), ("07_args", 82), ("08_recursion", 85), ("09_arrays", 90),
   ("10_pointers", 26), ("12_struct_ptr", 42), ("13_globals_init", 68), ("16_longlong", 34),
   ("17_unsigned", 84), ("18_float", 99), ("20_sizeof_casts", 12), ("23_static_extern", 52),
   ("24_const_typedef_enum", 32), ("25_sieve", 46), ("26_bubblesort", 22),
   ("29_nested_struct_union", 7), ("31_func_ptr_table", 35), ("32_shift_promote", 71),
   ("33_array2d", 20), ("34_ternary_comma", 72), ("35_logic_shortcircuit", 36)]

def main : IO Unit := do
  let runtime := (← IO.getEnv "CCOMP_INCLUDE").getD "../runtime/include"
  let fixtures := "tests/preprocess/include"
  let headers ← [("stdarg.h", runtime), ("stddef.h", runtime), ("stdio.h", fixtures),
      ("stdlib.h", fixtures)].mapM fun (name, dir) => do
    return ("<" ++ name ++ ">", ← IO.FS.readFile (dir ++ "/" ++ name))
  let env : Cparser.Preprocess.Env :=
    { headers, predefined := [("__STDC__", 1), ("__STDC_HOSTED__", 1),
        ("__STDC_VERSION__", 201112), ("__COMPCERT__", 1)]
      aliases := [("__COMPCERT_WCHAR_TYPE__", "int")] }
  let flags : Clflags :=
    { use_standard_headers := false, option_std := "c11"
      prepro_options := ["-nostdinc", "-I" ++ fixtures, "-I" ++ runtime].reverse }
  for (name, expected) in programs do
    let path := "tests/c/" ++ name ++ ".c"
    let source ← IO.FS.readFile path
    let cmd :: args := Frontend.preprocess_command Configuration.defaultConfig flags path
      | throw (IO.userError "empty preprocessing command")
    let candidate ← IO.Process.output {cmd, args := args.toArray}
    let some (_, r) := Source.read Source.objects { flags } 256 env path source candidate.stdout
      | throw (IO.userError s!"{name}: not accepted")
    unless r.toInt == expected do throw (IO.userError s!"{name}: {r.toInt}")
    IO.println s!"{name}: {r.toInt}"
