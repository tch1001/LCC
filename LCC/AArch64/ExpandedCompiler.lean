/- The verified compiler from CompCert C to expanded AArch64 assembly:
   Compiler in front of ExpandedBackend. The output has no pseudo-instruction
   for frames and runs in one stack block of N bytes. -/
import LCC.AArch64.Compiler
import LCC.AArch64.ExpandedBackend

namespace LCC.AArch64.ExpandedCompiler
open Smallstep Target

variable [abi : ABI] [CompilerOptions] [SimplExpr.FreshIdentOracle]
  [Selection.IfConversionHeuristic] [RTLgen.BranchPredictionOracle] [Inlining.InliningOracle]
  [Linearize.EnumerationOracle] [Allocation.RegallocOracle]

/-- Fails if the static check does not bound the stack of the program by `N`
    bytes. -/
def transf_c_program (syms : Asmgen.Symbols) (N : Int) (p : Csyntax.program) :
    Res Asm.Program :=
  (Compiler.lower syms p).bind (ExpandedBackend.compileBounded abi.kind syms N)

/-- The same without the static stack check. -/
def compile (syms : Asmgen.Symbols) (p : Csyntax.program) : Res Asm.Program :=
  (Compiler.lower syms p).bind (ExpandedBackend.compile abi.kind syms)

variable [Caller] [ExternalCalls] {syms : Asmgen.Symbols} {N : Int} (rel : Asm.Relocation)
  (p : Csyntax.program) (tp : Asm.Program) [Cstrategy.StrategyDecisions (Csem.globalenv p)]

/-- Every behavior of the expanded code is a behavior that the C semantics
    allows, up to undefined behavior of the source. -/
theorem transf_c_program_correct (h : transf_c_program syms N p = .ok tp) :
    BackwardSimulation (Csem.semantics p) (Expanded.semantics abi.kind rel N tp) := by
  obtain ⟨q, lowered, h⟩ := bind_ok.mp h
  exact Compiler.c_backward p (Expanded.semantics_determinate abi.kind rel N tp)
    (compose_forward_simulations ((Compiler.lower_sound syms).forward lowered)
      (ExpandedBackend.bounded_forward rel h))

/-- For programs without a static bound, such as recursive ones, the premise
    is that the executions of the Linear program fit in the stack. -/
theorem compile_correct (h : compile syms p = .ok tp)
    (al : N % 16 = 0) (pos : 0 ≤ N) (small : N ≤ POfs.max_unsigned)
    (fits : ∀ q, Compiler.lower syms p = .ok q → ExpandedBackend.FitsStack abi.kind syms N q) :
    BackwardSimulation (Csem.semantics p) (Expanded.semantics abi.kind rel N tp) := by
  obtain ⟨q, lowered, h⟩ := bind_ok.mp h
  exact Compiler.c_backward p (Expanded.semantics_determinate abi.kind rel N tp)
    (compose_forward_simulations ((Compiler.lower_sound syms).forward lowered)
      (ExpandedBackend.compile_forward rel h al pos small (fits q lowered)))

end LCC.AArch64.ExpandedCompiler
