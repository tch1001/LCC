/- Verified AArch64 compilation from RTL to Linear and unexpanded assembly:
   register allocation, checked by the proved validator, in front of
   LtlBackend. -/
import LCC.AArch64.Allocproof
import LCC.AArch64.LtlBackend

namespace LCC.AArch64.RtlBackend
open Smallstep Target

variable [abi : ABI] [CompilerOptions] [Linearize.EnumerationOracle] [Allocation.RegallocOracle]

/-- The allocator and the block order are oracles. The validators run on
    their answers, so nothing below depends on how they are computed. -/
def lower (p : RTL.program) : Res Linear.program :=
  (Allocation.transf_program p).bind LtlBackend.lower

def compile (syms : Asmgen.Symbols) (p : RTL.program) : Res Asm.Program :=
  (lower p).bind (LinearBackend.compile abi.kind syms)

variable [ExternalCalls]

omit [CompilerOptions] [Linearize.EnumerationOracle] in
theorem allocation : VerifiedPass RTL.semantics LTL.semantics
    (Graph Allocation.transf_program) :=
  .partial Allocation.transf_fundef (link := TransfPartialLink Allocation.transf_function)
    fun p tp h => Allocproof.transf_program_correct p tp h

theorem lower_verified : VerifiedPass RTL.semantics Linear.semantics (Graph lower) :=
  allocation.bind LtlBackend.lower_verified

theorem verified (syms : Asmgen.Symbols) (rel : Asm.Relocation) :
    VerifiedPass RTL.semantics (Asm.semantics abi.kind rel) (Graph (compile syms)) :=
  lower_verified.bind (LinearBackend.verified syms rel)

variable {syms : Asmgen.Symbols} {p : RTL.program} {tp : Asm.Program} (rel : Asm.Relocation)

theorem compile_forward (h : compile syms p = .ok tp) :
    ForwardSimulation (RTL.semantics p) (Asm.semantics abi.kind rel tp) :=
  (verified syms rel).forward h

theorem compile_backward (h : compile syms p = .ok tp) :
    BackwardSimulation (RTL.semantics p) (Asm.semantics abi.kind rel tp) :=
  (verified syms rel).backward h (RTL.semantics_receptive p)
    (Asm.semantics_determinate abi.kind rel tp)

/-- Units compiled one by one link to the compilation of the linked source,
    which has the simulations above. -/
theorem separate_correct {ps : NList RTL.program} {ts : NList Asm.Program}
    (ok : compileUnits (compile syms) ps = .ok ts) (linked : link_list ps = some p) :
    ∃ tp, link_list ts = some tp ∧ compile syms p = .ok tp ∧
      ForwardSimulation (RTL.semantics p) (Asm.semantics abi.kind rel tp) ∧
      BackwardSimulation (RTL.semantics p) (Asm.semantics abi.kind rel tp) := by
  obtain ⟨tp, lt, h⟩ := (verified syms rel).link_units (compileUnits_match ok) linked
  exact ⟨tp, lt, h, compile_forward rel h, compile_backward rel h⟩

end LCC.AArch64.RtlBackend
