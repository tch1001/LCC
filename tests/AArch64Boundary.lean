/- Which x86-64 definitions can the meaning of the AArch64 theorems depend on?
   Starting from the statements, follow every definition (theorem proofs are
   irrelevant to the meaning and are skipped) and list the constants that
   live in modules for the x86-64 instantiation. The shared Values, Memory
   and Events libraries read the data model from LCC.X86.Archi, which agrees
   with AArch64. Everything else must be on the list below.
   Run with lake env lean tests/AArch64Boundary.lean -/
import LCC.AArch64.Complements
import LCC.AArch64.Dumps
import LCC.AArch64.Pipeline
import LCC.AArch64.Integration.AnyStack
import LCC.AArch64.Integration.LinuxText
import LCC.AArch64.Integration.Signal
import LCC.AArch64.Integration.SourceExecutable
import LCC.AArch64.Integration.SourceHeapOverflow
import LCC.AArch64.Integration.SourceOverflow
import Lean.Elab.Command

open Lean Elab Command

private partial def closure (env : Environment) (todo : List Name) (seen : NameSet) : NameSet :=
  match todo with
  | [] => seen
  | n :: todo =>
    if seen.contains n then closure env todo seen else
    match env.find? n with
    | none => closure env todo seen
    | some c =>
      let used := c.type.getUsedConstants ++ match c with
        | .defnInfo d => d.value.getUsedConstants
        | .opaqueInfo d => d.value.getUsedConstants
        | .inductInfo d => d.ctors.toArray
        | .ctorInfo d => #[d.induct]
        | .recInfo d => d.all.toArray
        | _ => #[]
      closure env (used.toList ++ todo) (seen.insert n)

private def foreign (m : Name) : Bool :=
  m == `LCC.Common.Builtins || (`LCC.X86).isPrefixOf m || (`LCC.Backend).isPrefixOf m || (`LCC.Cfrontend).isPrefixOf m

/-- Modules of the front end that have an AArch64 copy. -/
private def copied (env : Environment) (m : Name) : Bool :=
  [`LCC, `LCC.Driver].any fun base =>
    base.isPrefixOf m && env.header.moduleNames.contains (m.replacePrefix base `LCC.AArch64)

private def shared : List Name :=
  [`LCC.Backend.Kildall, `LCC.Backend.Registers, `LCC.Cfrontend.Ctypes, `LCC.Cfrontend.Csyntax]

/-- Syntax, states and value-free functions taken from the modules that also
    hold the x86-64 semantics of Cminor and of the C operators. -/
private def syntaxOf : List Name :=
  [`LCC.Cop.unary_operation, `LCC.Cop.binary_operation, `LCC.Cop.incr_or_decr,
    `LCC.Cop.instDecidableEqUnary_operation, `LCC.Cop.instDecidableEqBinary_operation,
    `LCC.Cop.instDecidableEqIncr_or_decr] ++
  -- the types of machine descriptions, and that of AArch64
  [`LCC.Cparser.Machine.t, `LCC.Cparser.Machine.struct_passing_style,
    `LCC.Cparser.Machine.struct_return_style, `LCC.Cparser.Machine.i32lpll64,
    `LCC.Cparser.Machine.aarch64] ++
  [`Constant, `UnaryOperation, `BinaryOperation, `Expr, `Label, `Stmt, `Function, `fundef,
    `program, `funsig, `genv, `env, `set_params, `set_locals, `set_optvar, `Cont, `State,
    `eval_constant, `call_cont, `is_call_cont, `find_label, `InitialState, `FinalState].map
    (`LCC.Cminor ++ ·)

private def leaks (names : List Name) : CoreM (List Name) := do
  let env ← getEnv
  let mut out := []
  for n in (closure env names {}).toList do
    if let some i := env.getModuleIdxFor? n then
      let m := env.header.moduleNames[i.toNat]!
      if (foreign m || copied env m) && !shared.contains m then out := n :: out
  return out.mergeSort (·.toString < ·.toString)

/-- The data model of LCC.X86.Archi, equal for the two targets. The last one is
    used when a floating-point literal is rounded. -/
private def dataModel : List Name :=
  [`LCC.Archi.ptr64, `LCC.Archi.big_endian, `LCC.Archi.align_int64, `LCC.Archi.align_float64,
   `LCC.Archi.float_conversion_default_nan]

/-- The x86-64 default NaNs are mentioned in branches that are never taken,
    as shown at the end of this file. -/
private def unused : List Name :=
  [`LCC.Archi.choose_nan_64, `LCC.Archi.choose_nan_64.match_1, `LCC.Archi.default_nan_64,
   `LCC.Archi.default_nan_32, `LCC.Pos.iterXO, `LCC.Pos.iterXO._f, `LCC.Pos.iterXO.match_1]

private def headlines : List Name :=
  [`LCC.AArch64.Compiler.transf_c_program_correct,
   `LCC.AArch64.Compiler.separate_transf_c_program_correct,
   `LCC.AArch64.ExpandedCompiler.transf_c_program_correct,
   `LCC.AArch64.ExpandedCompiler.compile_correct,
   `LCC.AArch64.ExpandedCompiler.separate_compile_correct,
   `LCC.AArch64.ExpandedCompiler.transf_c_units_correct,
   `LCC.AArch64.Complements.transf_c_program, `LCC.AArch64.Complements.transf_c_units,
   `LCC.AArch64.Complements.separate_transf_c_program,
   `LCC.AArch64.Complements.cstrategy_preservation, `LCC.AArch64.Complements.bigstep_preservation,
   `LCC.AArch64.CminorBackend.separate_correct, `LCC.AArch64.SelBackend.compile_forward,
   `LCC.AArch64.OptBackend.compile_backward, `LCC.AArch64.RtlBackend.separate_correct,
   `LCC.AArch64.MachineCompiler.transf_c_program_correct, `LCC.AArch64.Executable.executable_correct,
   `LCC.AArch64.Executable.executable_overflow, `LCC.AArch64.Executable.units_correct,
   `LCC.AArch64.Executable.executable_heap, `LCC.AArch64.Executable.units_heap,
   `LCC.AArch64.Executable.executable_heap_overflow, `LCC.AArch64.Executable.linux_correct,
   `LCC.AArch64.Executable.linux_overflow, `LCC.AArch64.Executable.linux_units, `LCC.AArch64.Executable.linux_heap,
   `LCC.AArch64.Executable.linux_units_heap, `LCC.AArch64.Integration.process_linux,
   `LCC.AArch64.Executable.pages_rights]

/-- The theorems from the raw C text. -/
private def sources : List Name :=
  [`compile_correct, `compileWith_correct, `compileCalls_correct, `compileAsm_correct,
   `compileCallsAsm_correct, `compileRun_correct, `compileConsole_correct, `compile_behaviors,
   `compileExecutable_correct, `translate_correct, `translateExecutable_correct, `translateAny_correct,
   `translateAny_every, `translateHeapAny_every, `translateAny_linux, `translateHeapAny_linux,
   `translateAny_signal, `translateHeapAny_signal, `translateAny_process, `translateHeapAny_process,
   `translateExecutable_process, `translateHeapExecutable_process,
   `translateHeap_correct, `translateHeap_library, `compileHeapRun_correct,
   `translateHeapExecutable_correct, `compileHeapExecutable_correct, `translateHeapAny_correct].map
    (`LCC.AArch64.Integration.Source ++ ·) ++
  [`LCC.AArch64.Expand.stackPeak_fits, `LCC.AArch64.Pipeline.unbounded_refines, `LCC.AArch64.Pipeline.expanded_refines,
   `LCC.AArch64.CompilerTrace.transf_c_program_outcome, `LCC.AArch64.Dumps.trace_outcome]

run_cmd liftCoreM do
  for n in headlines ++ sources do
    unless (← getEnv).contains n do throwError "there is no {n}"

private def allowed (n : Name) : Bool :=
  dataModel.contains n || unused.contains n || syntaxOf.any (·.isPrefixOf n)

run_cmd liftCoreM do
  for n in ← leaks headlines do
    unless allowed n do
      throwError "x86-64 definition {n} is reachable from the AArch64 statements"

/- The statements about raw texts contain the executable compiler. It does not
   run x86-64 code either, also not in the front end and the printer. Shared
   are the names of atoms and the output of numbers and strings. -/
run_cmd liftCoreM do
  let env ← getEnv
  for n in ← leaks ([`LCC.AArch64.Pipeline.parse, `LCC.AArch64.Pipeline.assembly] ++ sources) do
    let some i := env.getModuleIdxFor? n | continue
    unless allowed n ||
        [`LCC.Backend.PrintAsmaux, `LCC.Cfrontend.PrintCsyntax, `LCC.Cfrontend.Atoms].contains
          env.header.moduleNames[i.toNat]! do
      throwError "x86-64 definition {n} is reachable from the AArch64 compiler"

/- The headline theorems use the three axioms of Lean's library and no other. -/
run_cmd liftCoreM do
  for n in headlines ++ sources do
    for a in ← collectAxioms n do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
        throwError "{n} depends on the axiom {a}"

example : LCC.Archi.ptr64 = LCC.AArch64.Archi.ptr64 ∧
    LCC.Archi.big_endian = LCC.AArch64.Archi.big_endian ∧
    LCC.Archi.align_int64 = LCC.AArch64.Archi.align_int64 ∧
    LCC.Archi.align_float64 = LCC.AArch64.Archi.align_float64 ∧
    LCC.Archi.float_conversion_default_nan = LCC.AArch64.Archi.float_conversion_default_nan :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

namespace LCC
open Flocq BinaryFloat

/- Negation and absolute value use the default NaN only as the image of a
   non-NaN operand, which Bopp and Babs never ask for. -/
example (d : { x : Float // x.is_nan = true }) (x : Float) :
    Float.neg x = Bopp (fun f => match f with
      | .B754_nan s p h => ⟨.B754_nan (!s) p h, rfl⟩ | _ => d) x := by cases x <;> rfl
example (d : { x : Float // x.is_nan = true }) (x : Float) :
    Float.abs x = Babs (fun f => match f with
      | .B754_nan _ p h => ⟨.B754_nan false p h, rfl⟩ | _ => d) x := by cases x <;> rfl
example (d : { x : Float32' // x.is_nan = true }) (x : Float32') :
    Float32'.neg x = Bopp (fun f => match f with
      | .B754_nan s p h => ⟨.B754_nan (!s) p h, rfl⟩ | _ => d) x := by cases x <;> rfl
example (d : { x : Float32' // x.is_nan = true }) (x : Float32') :
    Float32'.abs x = Babs (fun f => match f with
      | .B754_nan _ p h => ⟨.B754_nan false p h, rfl⟩ | _ => d) x := by cases x <;> rfl

/- The x86-64 square root is in the shared builtin table, whose entry the
   target replaces. -/
example : AArch64.builtin_function_sem .BI_fsqrt =
    mkbuiltin_n1t .Tfloat .Xfloat AArch64.FP64.sqrt := rfl

end LCC
