/- Verified AArch64 compilation from Cminor to unexpanded assembly:
   instruction selection in front of SelBackend. -/
import LCC.AArch64.SelBackend
import LCC.AArch64.Selectionproof

namespace LCC.AArch64.CminorBackend
open Smallstep Target

variable [abi : ABI] [CompilerOptions] [Selection.IfConversionHeuristic]
  [RTLgen.BranchPredictionOracle] [Inlining.InliningOracle]
  [Linearize.EnumerationOracle] [Allocation.RegallocOracle]

/-- Selection fails unless the program declares the 64-bit runtime helpers. -/
def select (syms : Asmgen.Symbols) (p : Cminor.program) : Res CminorSel.program :=
  letI := OptBackend.relocation syms
  Selection.sel_program p

def lower (syms : Asmgen.Symbols) (p : Cminor.program) : Res Linear.program :=
  (select syms p).bind (SelBackend.lower syms)

def compile (syms : Asmgen.Symbols) (p : Cminor.program) : Res Asm.Program :=
  (lower syms p).bind (LinearBackend.compile abi.kind syms)

variable [ExternalCalls]

omit [RTLgen.BranchPredictionOracle] [Inlining.InliningOracle]
  [Linearize.EnumerationOracle] [Allocation.RegallocOracle] in
theorem selection (syms : Asmgen.Symbols) :
    SoundTranslation Cminor.semantics CminorSel.semantics (select syms) :=
  letI := OptBackend.relocation syms
  .ofRel Selectionproof.match_prog Selectionproof.transf_program_match
    fun p tp h => Selectionproof.transf_program_correct p tp h

theorem lower_sound (syms : Asmgen.Symbols) :
    SoundTranslation Cminor.semantics Linear.semantics (lower syms) :=
  (selection syms).bind (SelBackend.lower_sound syms)

theorem sound (syms : Asmgen.Symbols) (rel : Asm.Relocation) :
    SoundTranslation Cminor.semantics (Asm.semantics abi.kind rel) (compile syms) :=
  (lower_sound syms).bind (.ofPass (LinearBackend.verified syms rel))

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
