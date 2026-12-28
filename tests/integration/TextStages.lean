/-
  Which stage of `translateText` refuses a C file, for the choice of what to
  extend next. Best compiled with tests/lean-native.sh.
  With SYSTEM_HEADERS=1 the headers are those of the installed system.
  TEXT_FLAGS=-fstruct-passing sets this option for files without a line of flags.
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

/-- Why the stage `typing` refuses a unit. `source`: the source semantics gives no
    meaning to the top-level declaration at this line. `typed`: the typed semantics
    gives none to this global of the elaborated program. `check`: both have one,
    and the comparison of these objects fails. This is a diagnosis for the
    tables of refusals, not a part of the checks. -/
def why (src : List Cparser.definition) (p₀ : C.program) (temps : Bool) : String := Id.run do
  let N := Cparser.ElabProof.Objects.numbered src p₀
  let p := if temps then
      match Cparser.CSemantics.Objects.names p₀ N with
      | some M => Cparser.CSemantics.Objects.Temp.hide M p₀
      | none => p₀
    else p₀
  let symbol (o : Cparser.ElabProof.Objects.Object) : String := match o.symbol with
    | .file x => x
    | .block f i => s!"{f}.{i}"
  match Cparser.ElabProof.Objects.table src temps, Cparser.CSemantics.Objects.names p N,
      Cparser.CSemantics.Objects.objects p with
  | some T, some N', some os =>
      let xs := Cparser.CSemantics.Objects.externals p os
      let W : Cparser.ElabProof.Objects.World :=
        ⟨N', N'.env, Cparser.ElabProof.Objects.unitLinks (T.objects ++ T.externals) (os ++ xs), temps⟩
      let bad := ((T.objects ++ T.externals).zip (os ++ xs)).filterMap fun (a, b) =>
        if (Cparser.ElabProof.Objects.checkObject W a b).isSome then none else some (symbol a)
      let count := if T.objects.length == os.length && T.externals.length == xs.length then ""
        else s!" {T.objects.length}+{T.externals.length} objects for {os.length}+{xs.length}"
      let env := match Ctypes.build_composite_env T.defs with
        | .ok e => if e == N'.env then "" else " layout of the structures"
        | .error _ => " no layout of the structures"
      let literals := if T.objects.flatMap (Cparser.ElabProof.Objects.Object.literals N'.env) ==
          os.flatMap Cparser.CSemantics.Objects.objectLiterals then "" else " literals"
      let extents := if os.mapM (Cparser.CSemantics.Objects.Object.extent N') ==
          some (T.objects.map (Cparser.ElabProof.Objects.Object.extent N'.env)) then "" else " sizes"
      return s!"check {String.intercalate " " (bad.take 4)}{count}{env}{literals}{extents}"
  | T, n, _ =>
      if T.isNone then
        let mut T' : Option Cparser.ElabProof.Objects.Table := some { scope := Cparser.ElabProof.Objects.builtinScope temps }
        for d in src do
          match T'.bind (·.item d) with
          | some U => T' := some U
          | none =>
              return match d with
                | .DECDEF (_, .Init_name (.Name x _ _ _) _ :: _) l => s!"source decl {x} {l.filename}:{l.lineno}"
                | .DECDEF _ l => s!"source decl - {l.filename}:{l.lineno}"
                | .FUNDEF _ (.Name x ..) _ _ l => s!"source fun {x} {l.filename}:{l.lineno}"
                | _ => "source other"
        return "source unit"
      else if n.isNone then
        let mut N' : Option Cparser.CSemantics.Objects.Names := some N
        for g in p do
          match N'.bind (·.add g) with
          | some M => N' := some M
          | none =>
              return match g.gdesc with
                | .Gdecl (.mk _ id _ _) => s!"typed decl {id.name}"
                | .Gfundef f => s!"typed fun {f.fd_name.name}"
                | .Gcompositedecl _ id _ => s!"typed tag {id.name}"
                | .Gcompositedef _ id _ _ => s!"typed composite {id.name}"
                | .Gtypedef id _ => s!"typed typedef {id.name}"
                | .Genumdef id _ _ => s!"typed enum {id.name}"
                | .Gpragma _ => "typed pragma"
        return "typed names"
      else return "typed objects"

/-- The first stage that refuses. Units that call `malloc` have other checks (`heap`). -/
def stage (opts : Pipeline.Options) (env : Cparser.Preprocess.Env) (path source candidate : String)
    (temps heap : Bool) : String := Id.run do
  let L := Source.linked Cparser.CSemantics.Objects.Model.none temps
  let some text := Cparser.Preprocess.validate env source candidate |
    -- Which part refuses: the model of the preprocessor, the reading of gcc's output, or their comparison.
    match Cparser.Preprocess.preprocess env source, Cparser.Preprocess.candidateSpelling candidate with
    | none, _ => return "preprocessor [no translation of the text]"
    | _, none => return "preprocessor [the output of gcc is not read]"
    | some expected, some actual =>
        let same := (expected.zip actual).takeWhile fun (a, b) => a == b
        if expected == actual then return "preprocessor [the tokens do not print as themselves]"
        let join (ts : List String) := String.intercalate " " ts
        return s!"preprocessor [token {same.length}: `{join ((expected.drop same.length).take 3)}` for `{join ((actual.drop same.length).take 3)}` after `{join ((expected.take same.length).reverse.take 4).reverse}`]"
  let .ok _ := Cparser.Parse.parse_string path text | return "parser"
  let some c := capture opts path candidate | return "driver"
  let some _ := Source.scan L opts env path source candidate |
    return s!"typing [{why c.parsed c.typed temps}]"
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

/-- How far a file got. -/
def rank (s : String) : Nat :=
  (["preprocessor", "parser", "driver", "typing", "transformations", "conversion", "compiler", "main",
    "code", "calls", "expansion"].findIdx? fun p => s.startsWith p).getD 0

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
  let forced := ((← IO.getEnv "TEXT_FLAGS").getD "").splitOn " "
  for path in args do
    let name := (path.splitOn "/").getLast!
    let source ← Driver.Preprocess.readText path
    let passing := source.startsWith "// FLAGS: -fstruct-passing\n" || forced.contains "-fstruct-passing"
    let flags : Clflags := if system then
        { option_std := "c11", stdlib_path := ((System.FilePath.mk runtime).parent.getD ".").toString
          prepro_options := ["-DWAVE_LEVEL=4", "-DWAVE_NAME=sol"].reverse
          option_fstruct_passing := passing
          option_funstructured_switch := source.startsWith "// FLAGS: -funstructured-switch\n" }
      else
      { use_standard_headers := false, option_std := "c11"
        prepro_options := ["-nostdinc", "-I" ++ fixtures, "-I" ++ runtime, "-DWAVE_LEVEL=4",
          "-DWAVE_NAME=sol"].reverse
        option_fstruct_passing := passing
        option_funstructured_switch := source.startsWith "// FLAGS: -funstructured-switch\n" }
    let passes := flags.option_fstruct_passing
    let env ← if system then Driver.Preprocess.environment Configuration.defaultConfig flags path source
      else pure small
    let cmd :: gcc := Frontend.preprocess_command Configuration.defaultConfig flags path
      | throw (IO.userError "empty preprocessing command")
    -- A byte outside of UTF-8 in the output, for instance in a string literal, is an exception of the reader.
    let output ← try pure (some (← IO.Process.output {cmd, args := gcc.toArray}).stdout) catch _ => pure none
    let some candidate := output
      | do say s!"{name} preprocessor [the output of gcc is not UTF-8]"; continue
    /- The semantics with temporary objects is that of units compiled with
       -fstruct-passing. Without the option it is tried second: it also has
       compound literals. -/
    let both (temps : Bool) : String :=
      let plain := stage { flags } env path source candidate temps false
      if plain.startsWith "accepted" then plain else
        let heap := stage { flags } env path source candidate temps true
        if heap.startsWith "accepted" || heap == plain then heap else s!"{plain}, with malloc {heap}"
    let first := both passes
    if passes || first.startsWith "accepted" then say s!"{name} {first}" else
      let second := both true
      if second.startsWith "accepted" then say s!"{name} {second}, with temporary objects"
      else say s!"{name} {if rank second > rank first then second else first}"
