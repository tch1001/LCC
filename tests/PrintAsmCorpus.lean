/-
  Coverage measurement, independent of the compiler's normal path.
  lake env lean --run tests/PrintAsmCorpus.lean RUNTIME_DIR tests/c/*.c

  Each input goes through LCC's configured GCC preprocessing command, real
  front end, trace compiler and expander. The checker receives the string
  from Pipeline.finish_csyntax. For this corpus we expect strict rejection
  of erased views, and rejection by both checkers of skipped ISO bodies.
  Any mismatch with those expectations fails the run.
-/
import LCC.Backend.PrinterViews
import LCC.Driver.Pipeline

open LCC

private def options (dir file : String) : IO Pipeline.Options := do
  let first := ((← IO.FS.readFile file).splitOn "\n").headD ""
  let args := if first.startsWith "// FLAGS: " then (first.splitOn " ").drop 2 else []
  let mut flags := { Clflags.defaultFlags with stdlib_path := dir }
  for a in args do
    match a with
    | "-fstruct-passing" => flags := { flags with option_fstruct_passing := true }
    | "-fpacked-structs" => flags := { flags with option_fpacked_structs := true }
    | "-funstructured-switch" => flags := { flags with option_funstructured_switch := true }
    | "-std=c11" => flags := { flags with option_std := "c11" }
    | "-DWAVE_LEVEL=4" | "-DWAVE_NAME=sol" =>
      flags := { flags with prepro_options := a :: flags.prepro_options }
    | _ => throw (IO.userError s!"unrecognised fixture flag {a}")
  return { flags, argv := args ++ ["-S", file] }

private def unsupported (i : Asm.Instruction) : Bool :=
  match i with
  | .Pmovls_rr .. | .Pbuiltin .. | .Ptestq_ri .. | .Pallocframe .. | .Pfreeframe .. => true
  | _ => false

private def runFile (dir file : String) : IO (Bool × Bool) := do
  let opts ← options dir file
  let cmd :: args := Frontend.preprocess_command opts.config opts.flags file
    | throw (IO.userError "no preprocessor")
  let out ← IO.Process.output { cmd, args := args.toArray }
  if out.exitCode != 0 then throw (IO.userError out.stderr)
  let t ← Pipeline.parse_c_file opts file out.stdout
  let atoms := t.c2cState.atoms
  let decls := t.c2cState.decl_atom
  let run := Pipeline.compile_csyntaxTrace t.csyntax atoms opts decls
    { reserved_registers := t.c2cState.pragmaMetadata.reserved_registers }
  let .ok p := run.outcome | throw (IO.userError s!"backend failed for {file}")
  let .ok text := Pipeline.finish_csyntax run.outcome atoms opts decls
    | throw (IO.userError s!"render failed for {file}")
  let result :=
    letI : CompilerOptions := Clflags.compilerOptions opts.flags
    letI : Asmexpandaux.InternStringOracle := Atoms.Table.toOracle atoms
    Asmexpand.expand_program (hooks := {}) p
  let .ok expanded := result | throw (IO.userError s!"expansion failed for {file}")
  let cfg := Pipeline.printerConfig (Pipeline.withExpanderAtoms atoms) opts decls
  let iso := expanded.prog_defs.any fun (id, d) => match d with
    | .Gfun (.Internal _) => cfg.atom_is_iso_inline_definition id
    | _ => false
  let erased := expanded.prog_defs.any fun (_, d) => match d with
    | .Gfun (.Internal f) => f.fn_code.any fun i => (PrintAsmProof.Views.view i).isSome
    | _ => false
  let accepted := PrintAsmProof.check cfg expanded text
  let views := PrintAsmProof.Views.validate cfg expanded text
  if accepted && views then
    IO.println s!"OK {file}"
  else if views then
    IO.println s!"VIEWS {file}"
  else
    let omitted := expanded.prog_defs.filterMap fun (_, defn) =>
      match defn with
      | .Gfun (.Internal f) => f.fn_code.find? unsupported
      | _ => none
    IO.println s!"REJECT {file}  {repr (omitted.take 3)}"
    for (id, d) in expanded.prog_defs do
      if let .Gfun (.Internal f) := d then
        if cfg.atom_is_iso_inline_definition id then
          IO.println s!"  omitted ISO inline {cfg.atomTable id} ({f.fn_code.length} instructions)"
  (← IO.getStdout).flush
  if accepted != (!iso && !erased) || views != !iso then
    throw (IO.userError s!"unexpected checker result {file}, strict={accepted} views={views}")
  return (accepted, views)

def main (args : List String) : IO UInt32 := do
  let dir :: files := args | throw (IO.userError "expected runtime path and C files")
  if files.isEmpty then throw (IO.userError "no C input")
  let mut ok := 0
  let mut annotated := 0
  for file in files do
    let (strict, views) ← runFile dir file
    if strict then ok := ok + 1
    if views then annotated := annotated + 1
  IO.println s!"strict {ok}/{files.length}, with low-word layout {annotated}/{files.length}"
  return 0
