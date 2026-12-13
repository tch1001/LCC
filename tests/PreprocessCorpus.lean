/-
  Differential test over unedited tests/c sources and an explicit header
  environment. The test-only stdio/stdlib declarations are deliberately
  small. The actual CompCert stdarg/stddef headers are read from disk.
  No compilation of generated output or execution of C is needed.
-/
import LCC.Driver.Frontend
import LCC.Cparser.Preprocess.Validate

open LCC
open LCC.Cparser.Preprocess

private def unsupported : List String :=
  ["48_vm.c", "65_macros.c", "83_preprocessor_rescan.c", "84_preprocessor_conditionals.c"]

private def loadHeaders (runtime fixtures : String) : IO Headers := do
  [("stdarg.h", runtime), ("stddef.h", runtime), ("stdio.h", fixtures), ("stdlib.h", fixtures)].mapM
    fun (name, dir) => do
      let source ← IO.FS.readFile (dir ++ "/" ++ name)
      return ("<" ++ name ++ ">", source)

def main : IO Unit := do
  let runtime := (← IO.getEnv "CCOMP_INCLUDE").getD "../runtime/include"
  let fixtures := "tests/preprocess/include"
  let headers ← loadHeaders runtime fixtures
  let env : Env :=
    { headers, predefined := [("__STDC__", 1), ("__STDC_HOSTED__", 1),
        ("__STDC_VERSION__", 201112), ("__COMPCERT__", 1), ("WAVE_LEVEL", 4)]
      aliases := [("__COMPCERT_WCHAR_TYPE__", "int"), ("WAVE_NAME", "sol")] }
  let flags : Clflags :=
    { use_standard_headers := false, option_std := "c11"
      prepro_options :=
        ["-nostdinc", "-I" ++ fixtures, "-I" ++ runtime, "-DWAVE_LEVEL=4", "-DWAVE_NAME=sol"].reverse }
  let entries ← (System.FilePath.readDir "tests/c")
  let names := (entries.toList.map (·.fileName)).filter (·.endsWith ".c") |>.mergeSort
  let mut checked := 0
  let mut rejected := 0
  for name in names do
    let path := "tests/c/" ++ name
    let source ← IO.FS.readFile path
    let cmd :: args := Frontend.preprocess_command Configuration.defaultConfig flags path
      | throw (IO.userError "empty preprocessing command")
    let result ← IO.Process.output {cmd, args := args.toArray}
    unless result.exitCode == 0 do throw (IO.userError s!"{name}: {result.stderr}")
    let direct := run env source
    let verified := validate env source result.stdout
    if unsupported.contains name then
      unless direct.isNone && verified.isNone do
        throw (IO.userError s!"{name}: unexpectedly accepted")
      rejected := rejected + 1
    else
      unless direct.isSome do throw (IO.userError s!"{name}: rejected by direct path")
      unless verified == direct do throw (IO.userError s!"{name}: candidate disagreement")
      checked := checked + 1
  unless checked == 80 && rejected == 4 do throw (IO.userError "unexpected corpus counts")
  IO.println s!"{checked} GCC candidates validated, {rejected} expected rejections with explicit headers"
