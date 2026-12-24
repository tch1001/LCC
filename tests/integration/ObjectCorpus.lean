/-
  Unedited programs of tests/c from their raw text to checked Asm. The
  checked preprocessor reads the text with an explicit header environment
  and validates the output of gcc. The headers for stdio and stdlib are
  small test files, as in tests/PreprocessCorpus.lean. `compileObjects` and
  `compileLinked` are the functions of the theorems that speak about the raw
  text and the Asm program.
-/
import LCC.Driver.Integration.ObjectPipeline
import LCC.Driver.Preprocess

#print axioms LCC.Integration.Source.compileObjects_correct
#print axioms LCC.Integration.Source.compileLinked_correct
#print axioms LCC.Integration.Source.compileConsole_correct

open LCC LCC.Integration

/-- Programs without output, with the exit value of gcc's code. The machine
    run of 08 is too long for the interpreter. -/
def programs : List (String × Int) :=
  [("01_return42", 42), ("02_arith", 30), ("03_if_while", 83), ("04_for_break_continue", 100),
   ("05_switch", 83), ("06_goto", 85), ("07_args", 82), ("09_arrays", 90),
   ("10_pointers", 26), ("12_struct_ptr", 42), ("13_globals_init", 68), ("16_longlong", 34),
   ("17_unsigned", 84), ("18_float", 99), ("20_sizeof_casts", 12), ("23_static_extern", 52),
   ("24_const_typedef_enum", 32), ("25_sieve", 46), ("26_bubblesort", 22),
   ("29_nested_struct_union", 7), ("31_func_ptr_table", 35), ("32_shift_promote", 71),
   ("33_array2d", 20), ("34_ternary_comma", 72), ("35_logic_shortcircuit", 36)]

/-- Programs that print with `write`. -/
def printing : List (String × Int × String) :=
  [("14_strings_write", 0, "hello, world\nsecond line\n"), ("27_strreverse", 106, "jihgfedcba\n"),
   ("30_string_ops", 20, "-12345 0 2147483647\n")]

def shown (t : Trace) : String :=
  String.ofList ((Cparser.CSemantics.Objects.Console.printed t).map Char.ofNat)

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
  let load (name : String) : IO (String × String × String) := do
    let path := "tests/c/" ++ name ++ ".c"
    let cmd :: args := Frontend.preprocess_command Configuration.defaultConfig flags path
      | throw (IO.userError "empty preprocessing command")
    return (path, ← IO.FS.readFile path, (← IO.Process.output {cmd, args := args.toArray}).stdout)
  for (name, expected) in programs do
    let (path, source, candidate) ← load name
    let some (_, _, r) := Source.compileObjects { flags } 256 100000 env path source candidate
      | throw (IO.userError s!"{name}: not accepted")
    unless r.toInt == expected do throw (IO.userError s!"{name}: {r.toInt}")
    IO.println s!"{name}: {r.toInt}"
  for (name, expected, text) in printing do
    let (path, source, candidate) ← load name
    let some (_, _, r, t) := Source.compileLinked Cparser.CSemantics.Objects.Console.model { flags }
        256 env path source candidate
      | throw (IO.userError s!"{name}: not accepted")
    unless r.toInt == expected && shown t == text do throw (IO.userError s!"{name}: {r.toInt} {shown t}")
    IO.println s!"{name}: {r.toInt}, printed {text.length} bytes"
