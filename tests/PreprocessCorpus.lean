/-
  Differential test over unedited tests/c sources and an explicit header
  environment. The test-only stdio/stdlib declarations are deliberately
  small. The actual CompCert stdarg/stddef headers are read from disk.
  No compilation of generated output or execution of C is needed.
-/
import LCC.Driver.Frontend
import LCC.Driver.Preprocess

open LCC
open LCC.Cparser.Preprocess

private def loadHeaders (runtime fixtures : String) : IO Headers := do
  [("stdarg.h", runtime), ("stddef.h", runtime), ("stdio.h", fixtures), ("stdlib.h", fixtures)].mapM
    fun (name, dir) => do
      let source ← IO.FS.readFile (dir ++ "/" ++ name)
      return ("<" ++ name ++ ">", source)

/-- Restore the frontend feature switches used by the relevant corpus
    cases. Source comments are data, never unrestricted driver arguments. -/
private def frontendFlags (flags : Clflags) (source : String) : Clflags :=
  { flags with
    option_fstruct_passing := source.startsWith "// FLAGS: -fstruct-passing\n"
    option_fpacked_structs := source.startsWith "// FLAGS: -fpacked-structs\n"
    option_funstructured_switch := source.startsWith "// FLAGS: -funstructured-switch\n" }

def main (opts : List String) : IO Unit := do
  unless opts == [] || opts == ["--frontend"] do throw (IO.userError "expected [--frontend]")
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
  for name in names do
    let path := "tests/c/" ++ name
    let source ← IO.FS.readFile path
    let cmd :: args := Frontend.preprocess_command Configuration.defaultConfig flags path
      | throw (IO.userError "empty preprocessing command")
    let result ← IO.Process.output {cmd, args := args.toArray}
    unless result.exitCode == 0 do throw (IO.userError s!"{name}: {result.stderr}")
    let direct := run env source
    let verified := validate env source result.stdout
    unless direct.isSome do throw (IO.userError s!"{name}: rejected by direct path")
    unless verified == direct do throw (IO.userError s!"{name}: candidate disagreement")
    if opts == ["--frontend"] then
      let flags := frontendFlags flags source
      let some front := Driver.Preprocess.validatedRun env { flags } path source result.stdout
        | throw (IO.userError s!"{name}: adapter rejected a checked candidate")
      match front with
      | .ok (_, diagnostics) =>
        unless diagnostics.num_errors == 0 do throw (IO.userError s!"{name}: frontend errors")
      | .error _ =>
        let messages := String.intercalate "\n" (Driver.FrontendHook.diagnosticLines front)
        throw (IO.userError s!"{name}: {messages}")
    checked := checked + 1
  unless checked == 84 do throw (IO.userError "unexpected corpus count")
  IO.println s!"{checked} GCC candidates validated with explicit headers"
  if opts == ["--frontend"] then IO.println s!"{checked} validated frontend translations"
