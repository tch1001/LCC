/-
  Which stage of `translateText` refuses a C file, for the choice of what to
  extend next. Best compiled with tests/lean-native.sh.
  With SYSTEM_HEADERS=1 the headers are those of the installed system.
  usage: TextStages.lean FILE.c...
  Stages: preprocessor, parser, driver, typing (the source semantics and the
  tree of the elaborator), transformations (the driver's C passes), conversion
  (to Csyntax), compiler, and the static checks of the Asm.
-/
import LCC.Driver.Integration.HeapText
import LCC.Driver.PreprocessEnv

open LCC LCC.Integration
open AsmexpandProof.Static (coveredProgram coveredFunction properProgram internalMain boundedStack stackLimit)

def say (s : String) : IO Unit := do
  let out ← IO.getStdout
  out.putStrLn s
  out.flush

/-- The first stage that refuses. Units that call `malloc` have other checks (`heap`). -/
def stage (opts : Pipeline.Options) (env : Cparser.Preprocess.Env) (path source candidate : String)
    (temps heap : Bool) : String := Id.run do
  let L := Source.linked Cparser.CSemantics.Objects.Model.none temps
  let some text := Cparser.Preprocess.validate env source candidate | return "preprocessor"
  let .ok _ := Cparser.Parse.parse_string path text | return "parser"
  let some c := capture opts path candidate | return "driver"
  let some _ := Source.scan L opts env path source candidate | return "typing"
  unless unitPasses temps opts path c (!heap) do return "transformations"
  let xs := importsOf c.tr
  let tr := withImports c.tr xs
  unless Cfrontend.C2CProof.Objects.wideUnit c.tr.c2cState c.tr.cAst xs tr.csyntax do return "conversion"
  let some (p, _) := compileWide opts path c temps (!heap) | return "compiler"
  unless internalMain p do return "main"
  unless coveredProgram p do
    let bad := p.prog_defs.filterMap fun
      | (i, .Gfun (.Internal f)) =>
          if coveredFunction f then none else some (Binary.names tr.c2cState.atoms i)
      | _ => none
    return "code of " ++ String.intercalate " " bad
  unless properProgram p heap do return "calls"
  let accepted := if heap then "accepted with malloc" else "accepted"
  let some _ := (if heap then compileCodeHeap opts path c temps else compileCodeRaw opts path c temps) | return "expansion"
  unless boundedStack p stackLimit do return accepted ++ " without a bound on the stack"
  return accepted

def main (args : List String) : IO Unit := do
  let runtime := (← IO.getEnv "CCOMP_INCLUDE").getD "../runtime/include"
  let fixtures := "tests/preprocess/include"
  let headers ← [("stdarg.h", runtime), ("stddef.h", runtime), ("stdio.h", fixtures),
      ("stdlib.h", fixtures)].mapM fun (name, dir) => do
    return ("<" ++ name ++ ">", ← IO.FS.readFile (dir ++ "/" ++ name))
  let system := (← IO.getEnv "SYSTEM_HEADERS").isSome
  let small : Cparser.Preprocess.Env :=
    { headers, predefined := [("__STDC__", 1), ("__STDC_HOSTED__", 1),
        ("__STDC_VERSION__", 201112), ("__COMPCERT__", 1), ("WAVE_LEVEL", 4)]
      aliases := [("__COMPCERT_WCHAR_TYPE__", "int"), ("WAVE_NAME", "sol")]
      fuel := 1000000 }
  for path in args do
    let name := (path.splitOn "/").getLast!
    let source ← Driver.Preprocess.readText path
    let flags : Clflags := if system then
        { option_std := "c11", stdlib_path := ((System.FilePath.mk runtime).parent.getD ".").toString
          prepro_options := ["-DWAVE_LEVEL=4", "-DWAVE_NAME=sol"].reverse
          option_fstruct_passing := source.startsWith "// FLAGS: -fstruct-passing\n"
          option_funstructured_switch := source.startsWith "// FLAGS: -funstructured-switch\n" }
      else
      { use_standard_headers := false, option_std := "c11"
        prepro_options := ["-nostdinc", "-I" ++ fixtures, "-I" ++ runtime, "-DWAVE_LEVEL=4",
          "-DWAVE_NAME=sol"].reverse
        option_fstruct_passing := source.startsWith "// FLAGS: -fstruct-passing\n"
        option_funstructured_switch := source.startsWith "// FLAGS: -funstructured-switch\n" }
    let temps := flags.option_fstruct_passing
    let env ← if system then Driver.Preprocess.environment Configuration.defaultConfig flags path source
      else pure small
    let cmd :: gcc := Frontend.preprocess_command Configuration.defaultConfig flags path
      | throw (IO.userError "empty preprocessing command")
    let candidate := (← IO.Process.output {cmd, args := gcc.toArray}).stdout
    let plain := stage { flags } env path source candidate temps false
    if plain.startsWith "accepted" then say s!"{name} {plain}" else
      let heap := stage { flags } env path source candidate temps true
      say s!"{name} {if heap.startsWith "accepted" || heap == plain then heap else s!"{plain}, with malloc {heap}"}"
