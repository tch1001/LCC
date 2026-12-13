/-
  Coverage measurement, independent of the compiler's normal path.
  lake env lean --run tests/PrintAsmCorpus.lean RUNTIME_DIR tests/c/*.c

  Each input goes through LCC's configured GCC preprocessing command, real
  front end, trace compiler and expander. The checker receives the string
  from Pipeline.finish_csyntax. Unsupported cases are reported separately.
-/
import LCC.Backend.PrintAsmProof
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

private def runFile (dir file : String) : IO Bool := do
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
  let accepted := PrintAsmProof.check cfg expanded text
  if accepted then
    IO.println s!"OK {file}"
  else
    let omitted := expanded.prog_defs.filterMap fun (_, defn) =>
      match defn with
      | .Gfun (.Internal f) => f.fn_code.find? unsupported
      | _ => none
    IO.println s!"REJECT {file}  {repr (omitted.take 3)}"
  (← IO.getStdout).flush
  return accepted

def main (args : List String) : IO UInt32 := do
  let dir :: files := args | throw (IO.userError "expected runtime path and C files")
  if files.isEmpty then throw (IO.userError "no C input")
  let mut ok := 0
  for file in files do
    if ← runFile dir file then ok := ok + 1
  IO.println s!"checked {ok}/{files.length} real assembly files"
  return if ok == files.length then 0 else 1
