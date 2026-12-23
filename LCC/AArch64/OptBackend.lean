/- Verified AArch64 compilation from RTL as RTLgen produces it: the RTL to RTL
   passes of Compiler.transf_rtl_program in front of RtlBackend. -/
import LCC.AArch64.Inliningproof
import LCC.AArch64.Renumberproof
import LCC.AArch64.RtlBackend
import LCC.AArch64.Tailcallproof
import LCC.AArch64.Unusedglobproof

namespace LCC.AArch64.OptBackend
open Smallstep Target

variable [abi : ABI] [CompilerOptions] [Inlining.InliningOracle]

/-- The RTL passes. Inlining follows an oracle: any choice of the calls to
    expand is correct. -/
def optimize (p : RTL.program) : Res RTL.program :=
  (passIf (optim_tailcalls ()) (fun p => .ok (Tailcall.transf_program p)) p).bind fun p =>
  (Inlining.transf_program p).bind fun p =>
  Unusedglob.transform_program (Renumber.transf_program p)

variable [Linearize.EnumerationOracle] [Allocation.RegallocOracle]

def compile (syms : Asmgen.Symbols) (p : RTL.program) : Res Asm.Program :=
  (optimize p).bind (RtlBackend.compile syms)

variable [ExternalCalls]

omit [CompilerOptions] [Inlining.InliningOracle] [Linearize.EnumerationOracle]
  [Allocation.RegallocOracle] in
theorem tailcall : VerifiedPass RTL.semantics RTL.semantics
    (Graph fun p => .ok (Tailcall.transf_program p)) :=
  .total Tailcall.transf_fundef (link := TransfTotalLink Tailcall.transf_function)
    fun p tp h => Tailcallproof.transf_program_correct p tp h

omit [CompilerOptions] [Inlining.InliningOracle] [Linearize.EnumerationOracle]
  [Allocation.RegallocOracle] in
theorem renumber : VerifiedPass RTL.semantics RTL.semantics
    (Graph fun p => .ok (Renumber.transf_program p)) :=
  .total Renumber.transf_fundef (link := TransfTotalLink Renumber.transf_function)
    fun p tp h => Renumberproof.transf_program_correct p tp h

omit [CompilerOptions] [Linearize.EnumerationOracle] [Allocation.RegallocOracle] in
theorem inlining : SoundTranslation RTL.semantics RTL.semantics Inlining.transf_program :=
  haveI : TransfLink Inliningproof.match_prog := by
    unfold Inliningproof.match_prog Inlining.transf_fundef
    infer_instance
  .ofRel Inliningproof.match_prog (fun _ _ => Inliningproof.transf_program_match)
    fun p tp h => Inliningproof.transf_program_correct p tp h

omit [CompilerOptions] [Inlining.InliningOracle] [Linearize.EnumerationOracle]
  [Allocation.RegallocOracle] in
theorem unusedglob : SoundTranslation RTL.semantics RTL.semantics Unusedglob.transform_program :=
  .ofRel Unusedglobproof.match_prog (fun _ _ => Unusedglobproof.transf_program_match)
    fun _ _ => Unusedglobproof.transf_program_correct

omit [Linearize.EnumerationOracle] [Allocation.RegallocOracle] in
theorem optimize_sound : SoundTranslation RTL.semantics RTL.semantics optimize :=
  (SoundTranslation.optional _ (.ofPass tailcall)).bind
    (inlining.bind ((SoundTranslation.ofPass renumber).bind unusedglob))

theorem sound (syms : Asmgen.Symbols) (rel : Asm.Relocation) :
    SoundTranslation RTL.semantics (Asm.semantics abi.kind rel) (compile syms) :=
  optimize_sound.bind (.ofPass (RtlBackend.verified syms rel))

variable {syms : Asmgen.Symbols} {p : RTL.program} {tp : Asm.Program} (rel : Asm.Relocation)

theorem compile_forward (h : compile syms p = .ok tp) :
    ForwardSimulation (RTL.semantics p) (Asm.semantics abi.kind rel tp) :=
  (sound syms rel).forward h

theorem compile_backward (h : compile syms p = .ok tp) :
    BackwardSimulation (RTL.semantics p) (Asm.semantics abi.kind rel tp) :=
  (sound syms rel).backward h (RTL.semantics_receptive p)
    (Asm.semantics_determinate abi.kind rel tp)

/-- Units compiled one by one link to a program that simulates the linked
    source. It need not be the compilation of the linked source, because
    Inlining and Unusedglob see one unit only. -/
theorem separate_correct {ps : NList RTL.program} {ts : NList Asm.Program}
    (ok : compileUnits (compile syms) ps = .ok ts) (linked : link_list ps = some p) :
    ∃ tp, link_list ts = some tp ∧
      ForwardSimulation (RTL.semantics p) (Asm.semantics abi.kind rel tp) ∧
      BackwardSimulation (RTL.semantics p) (Asm.semantics abi.kind rel tp) :=
  (sound syms rel).separate ok linked (RTL.semantics_receptive p)
    (Asm.semantics_determinate abi.kind rel)

end LCC.AArch64.OptBackend
