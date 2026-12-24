/- Verified AArch64 compilation from CminorSel to unexpanded assembly:
   RTLgen in front of OptBackend. -/
import LCC.AArch64.OptBackend
import LCC.AArch64.RTLgenproof

namespace LCC.AArch64.SelBackend
open Smallstep Target

variable [abi : ABI] [CompilerOptions] [RTLgen.BranchPredictionOracle] [Inlining.InliningOracle]
  [Linearize.EnumerationOracle] [Allocation.RegallocOracle]

/-- Which branch of a conditional falls through is left to an oracle. -/
def lower (syms : Asmgen.Symbols) (p : CminorSel.program) : Res Linear.program :=
  (RTLgen.transl_program p).bind (OptBackend.lower syms)

def compile (syms : Asmgen.Symbols) (p : CminorSel.program) : Res Asm.Program :=
  (lower syms p).bind (LinearBackend.compile abi.kind syms)

variable [ExternalCalls]

omit [CompilerOptions] [Inlining.InliningOracle] [Linearize.EnumerationOracle]
  [Allocation.RegallocOracle] in
theorem rtlgen : VerifiedPass CminorSel.semantics RTL.semantics (Graph RTLgen.transl_program) :=
  .partial RTLgen.transl_fundef (link := TransfPartialLink RTLgen.transl_function)
    fun p tp h => RTLgenproof.transf_program_correct p tp h

theorem lower_sound (syms : Asmgen.Symbols) :
    SoundTranslation CminorSel.semantics Linear.semantics (lower syms) :=
  (SoundTranslation.ofPass rtlgen).bind (OptBackend.lower_sound syms)

theorem sound (syms : Asmgen.Symbols) (rel : Asm.Relocation) :
    SoundTranslation CminorSel.semantics (Asm.semantics abi.kind rel) (compile syms) :=
  (lower_sound syms).bind (.ofPass (LinearBackend.verified syms rel))

theorem compile_forward {syms : Asmgen.Symbols} {p : CminorSel.program} {tp : Asm.Program}
    (rel : Asm.Relocation) (h : compile syms p = .ok tp) :
    ForwardSimulation (CminorSel.semantics p) (Asm.semantics abi.kind rel tp) :=
  (sound syms rel).forward h

end LCC.AArch64.SelBackend
