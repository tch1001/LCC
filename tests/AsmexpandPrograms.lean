import LCC.X86.AsmexpandProof
import LCC.Driver.Pipeline
import LCC.Driver.Frontend

/-!
  Execute the optional expansion validator on compiler-produced assembly.
  Run from the project root with lake env lean --run tests/AsmexpandPrograms.lean.
  Append --recursion to include the longer fib(20) execution.
  A regression, independent of the proof obligations in AsmexpandProof.
-/

open LCC AsmexpandProof

namespace AsmexpandPrograms

def fixtures : List (String × LCC.Int32) :=
  [("01_return42", 42), ("02_arith", 30), ("03_if_while", 83),
   ("04_for_break_continue", 100), ("05_switch", 83), ("06_goto", 85),
   ("07_args", 82), ("09_arrays", 90), ("10_pointers", 26),
   ("11_struct_value", 12), ("12_struct_ptr", 42), ("13_globals_init", 68),
   ("16_longlong", 34), ("17_unsigned", 84), ("18_float", 99),
   ("20_sizeof_casts", 12), ("21_compound_literal", 7),
   ("23_static_extern", 52), ("24_const_typedef_enum", 32)]

def compile (stem : String) : IO (Asm.program × Asm.program) := do
  let path := s!"tests/c/{stem}.c"
  let structs := stem == "11_struct_value" || stem == "21_compound_literal"
  let opts : Pipeline.Options := {flags := {Clflags.defaultFlags with
    option_fstruct_passing := structs}}
  let cmd :: args := Frontend.preprocess_command opts.config opts.flags path
    | throw (IO.userError "missing preprocessor")
  let out ← IO.Process.output {cmd, args := args.toArray}
  unless out.exitCode == 0 do throw (IO.userError out.stderr)
  let t ← Pipeline.parse_c_file opts path out.stdout
  let atoms := t.c2cState.atoms
  let _ : CompilerOptions := Clflags.compilerOptions opts.flags
  let _ : Asmexpandaux.InternStringOracle := Atoms.Table.toOracle atoms
  let trace := Pipeline.compile_csyntaxTrace t.csyntax atoms opts t.c2cState.decl_atom
  let .ok p := trace.outcome | throw (IO.userError s!"{path} compilation failed")
  let .ok tp := Asmexpand.expand_program {} p | throw (IO.userError s!"{path} expansion failed")
  return (p, tp)

end AsmexpandPrograms

def main (args : List String) : IO Unit := do
  let fuel := 5000
  for (stem, expected) in AsmexpandPrograms.fixtures do
    let (p, tp) ← AsmexpandPrograms.compile stem
    let source := sourceStart p >>= sourceRun p fuel
    unless check fuel p tp && source == some expected do
      let target := start tp >>= targetRun tp fuel
      throw (IO.userError
        s!"{stem} failed with source {repr source}, expanded {repr target}, expected {expected}")
    IO.println s!"{stem} accepted with return value {expected.toNat}"
  let (p, tp) ← AsmexpandPrograms.compile "14_strings_write"
  if check fuel p tp then
    throw (IO.userError "unexpected acceptance of external calls")
  -- In the existing Asm model the first bitfield read fetches undefined
  -- padding. The partial updates leave RAX undefined at the final PC.
  let (bp, btp) ← AsmexpandPrograms.compile "19_bitfields"
  if check fuel bp btp then
    throw (IO.userError "unexpected certificate for an undefined Asm result")
  IO.println s!"Accepted {AsmexpandPrograms.fixtures.length} closed programs and rejected two unsupported runs"
  if args.contains "--recursion" then
    let (rp, rtp) ← AsmexpandPrograms.compile "08_recursion"
    unless check 1000000 rp rtp do
      throw (IO.userError "recursive calls did not pass expansion checking")
    IO.println "08_recursion accepted"
