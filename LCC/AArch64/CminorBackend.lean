/- Verified AArch64 compilation from Cminor to unexpanded assembly:
   instruction selection in front of SelBackend. -/
import LCC.AArch64.SelBackend
import LCC.AArch64.Selectionproof

namespace LCC.AArch64.CminorBackend
open Smallstep Target

variable [abi : ABI] [CompilerOptions] [Selection.IfConversionHeuristic]
  [RTLgen.BranchPredictionOracle] [Inlining.InliningOracle]
  [Linearize.EnumerationOracle] [Allocation.RegallocOracle]

/-- `SelectOp.symbol_is_relocatable` and `Asmgen` ask the same question. A
    symbol whose address needs a relocated load has no absolute addressing. -/
@[reducible] def relocation (syms : Asmgen.Symbols) : SelectOp.SymbolRelocationOracle :=
  ⟨syms.relocatable⟩

/-- Selection fails unless the program declares the 64-bit runtime helpers. -/
def select (syms : Asmgen.Symbols) (p : Cminor.program) : Res CminorSel.program :=
  letI := relocation syms
  Selection.sel_program p

def compile (syms : Asmgen.Symbols) (p : Cminor.program) : Res Asm.Program :=
  (select syms p).bind (SelBackend.compile syms)

variable [ExternalCalls]

omit [RTLgen.BranchPredictionOracle] [Inlining.InliningOracle]
  [Linearize.EnumerationOracle] [Allocation.RegallocOracle] in
theorem selection (syms : Asmgen.Symbols) :
    SoundTranslation Cminor.semantics CminorSel.semantics (select syms) :=
  letI := relocation syms
  .ofRel Selectionproof.match_prog Selectionproof.transf_program_match
    fun p tp h => Selectionproof.transf_program_correct p tp h

theorem sound (syms : Asmgen.Symbols) (rel : Asm.Relocation) :
    SoundTranslation Cminor.semantics (Asm.semantics abi.kind rel) (compile syms) :=
  (selection syms).bind (SelBackend.sound syms rel)

variable {syms : Asmgen.Symbols} {p : Cminor.program} {tp : Asm.Program} (rel : Asm.Relocation)

theorem compile_forward (h : compile syms p = .ok tp) :
    ForwardSimulation (Cminor.semantics p) (Asm.semantics abi.kind rel tp) :=
  (sound syms rel).forward h

theorem compile_backward (h : compile syms p = .ok tp) :
    BackwardSimulation (Cminor.semantics p) (Asm.semantics abi.kind rel tp) :=
  (sound syms rel).backward h (Cminor.semantics_receptive p)
    (Asm.semantics_determinate abi.kind rel tp)

/-- Units compiled one by one link to a program that simulates the linked
    source. -/
theorem separate_correct {ps : NList Cminor.program} {ts : NList Asm.Program}
    (ok : compileUnits (compile syms) ps = .ok ts) (linked : link_list ps = some p) :
    ∃ tp, link_list ts = some tp ∧
      ForwardSimulation (Cminor.semantics p) (Asm.semantics abi.kind rel tp) ∧
      BackwardSimulation (Cminor.semantics p) (Asm.semantics abi.kind rel tp) :=
  (sound syms rel).separate ok linked (Cminor.semantics_receptive p)
    (Asm.semantics_determinate abi.kind rel)

end LCC.AArch64.CminorBackend
