/- Verified AArch64 compilation from CminorSel to unexpanded assembly:
   RTLgen in front of OptBackend. -/
import LCC.AArch64.OptBackend
import LCC.AArch64.RTLgenproof

namespace LCC.AArch64.SelBackend
open Smallstep Target

variable [abi : ABI] [CompilerOptions] [RTLgen.BranchPredictionOracle] [Inlining.InliningOracle]
  [Linearize.EnumerationOracle] [Allocation.RegallocOracle]

/-- Which branch of a conditional falls through is left to an oracle. -/
def compile (syms : Asmgen.Symbols) (p : CminorSel.program) : Res Asm.Program :=
  (RTLgen.transl_program p).bind (OptBackend.compile syms)

variable [ExternalCalls]

omit [CompilerOptions] [Inlining.InliningOracle] [Linearize.EnumerationOracle]
  [Allocation.RegallocOracle] in
theorem rtlgen : VerifiedPass CminorSel.semantics RTL.semantics (Graph RTLgen.transl_program) :=
  .partial RTLgen.transl_fundef (link := TransfPartialLink RTLgen.transl_function)
    fun p tp h => RTLgenproof.transf_program_correct p tp h

theorem sound (syms : Asmgen.Symbols) (rel : Asm.Relocation) :
    SoundTranslation CminorSel.semantics (Asm.semantics abi.kind rel) (compile syms) :=
  (SoundTranslation.ofPass rtlgen).bind (OptBackend.sound syms rel)

theorem compile_forward {syms : Asmgen.Symbols} {p : CminorSel.program} {tp : Asm.Program}
    (rel : Asm.Relocation) (h : compile syms p = .ok tp) :
    ForwardSimulation (CminorSel.semantics p) (Asm.semantics abi.kind rel tp) :=
  (sound syms rel).forward h

end LCC.AArch64.SelBackend
