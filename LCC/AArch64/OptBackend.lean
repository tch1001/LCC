/- Verified AArch64 compilation from RTL as RTLgen produces it: the RTL to RTL
   passes of Compiler.transf_rtl_program in front of RtlBackend. -/
import LCC.AArch64.CSEproof
import LCC.AArch64.Constpropproof
import LCC.AArch64.Deadcodeproof
import LCC.AArch64.Inliningproof
import LCC.AArch64.Renumberproof
import LCC.AArch64.RtlBackend
import LCC.AArch64.Tailcallproof
import LCC.AArch64.Unusedglobproof

namespace LCC.AArch64.OptBackend
open Smallstep Target

variable [abi : ABI] [CompilerOptions] [Inlining.InliningOracle]

/-- `SelectOp.symbol_is_relocatable` and `Asmgen` ask the same question. A
    symbol whose address needs a relocated load has no absolute addressing. -/
@[reducible] def relocation (syms : Asmgen.Symbols) : SelectOp.SymbolRelocationOracle :=
  ⟨syms.relocatable⟩

/-- Constant propagation with the relocations of the target. -/
def propagate (syms : Asmgen.Symbols) (p : RTL.program) : RTL.program :=
  letI := relocation syms
  Constprop.transf_program p

/-- The RTL passes, in CompCert's order and under its options. Inlining
    follows an oracle: any choice of the calls to expand is correct. -/
def optimize (syms : Asmgen.Symbols) (p : RTL.program) : Res RTL.program :=
  (passIf (optim_tailcalls ()) (total Tailcall.transf_program) p).bind fun p =>
  (Inlining.transf_program p).bind fun p =>
  (total Renumber.transf_program p).bind fun p =>
  (passIf (optim_constprop ()) (total (propagate syms)) p).bind fun p =>
  (passIf (optim_constprop ()) (total Renumber.transf_program) p).bind fun p =>
  (passIf (optim_CSE ()) CSE.transf_program p).bind fun p =>
  (passIf (optim_redundancy ()) Deadcode.transf_program p).bind Unusedglob.transform_program

variable [Linearize.EnumerationOracle] [Allocation.RegallocOracle]

def lower (syms : Asmgen.Symbols) (p : RTL.program) : Res Linear.program :=
  (optimize syms p).bind RtlBackend.lower

def compile (syms : Asmgen.Symbols) (p : RTL.program) : Res Asm.Program :=
  (lower syms p).bind (LinearBackend.compile abi.kind syms)

variable [ExternalCalls]

omit [CompilerOptions] [Inlining.InliningOracle] [Linearize.EnumerationOracle]
  [Allocation.RegallocOracle] in
theorem tailcall : VerifiedPass RTL.semantics RTL.semantics
    (Graph (total Tailcall.transf_program)) :=
  .total Tailcall.transf_fundef (link := TransfTotalLink Tailcall.transf_function)
    fun p tp h => Tailcallproof.transf_program_correct p tp h

omit [CompilerOptions] [Inlining.InliningOracle] [Linearize.EnumerationOracle]
  [Allocation.RegallocOracle] in
theorem renumber : VerifiedPass RTL.semantics RTL.semantics
    (Graph (total Renumber.transf_program)) :=
  .total Renumber.transf_fundef (link := TransfTotalLink Renumber.transf_function)
    fun p tp h => Renumberproof.transf_program_correct p tp h

omit [CompilerOptions] [Linearize.EnumerationOracle] [Allocation.RegallocOracle] in
theorem inlining : SoundTranslation RTL.semantics RTL.semantics Inlining.transf_program :=
  haveI : TransfLink Inliningproof.match_prog := by
    unfold Inliningproof.match_prog Inlining.transf_fundef
    infer_instance
  .ofRel Inliningproof.match_prog (fun _ _ => Inliningproof.transf_program_match)
    fun p tp h => Inliningproof.transf_program_correct p tp h

omit [Inlining.InliningOracle] [Linearize.EnumerationOracle] [Allocation.RegallocOracle] in
theorem constprop (syms : Asmgen.Symbols) :
    SoundTranslation RTL.semantics RTL.semantics (total (propagate syms)) :=
  letI := relocation syms
  haveI : TransfLink Constpropproof.match_prog := by
    unfold Constpropproof.match_prog Constprop.transf_fundef
    infer_instance
  .ofRel Constpropproof.match_prog
    (fun p _ h => by cases h; exact Constpropproof.transf_program_match p)
    fun p tp h => Constpropproof.transf_program_correct p tp h

omit [Inlining.InliningOracle] [Linearize.EnumerationOracle] [Allocation.RegallocOracle] in
theorem cse : SoundTranslation RTL.semantics RTL.semantics CSE.transf_program :=
  haveI : TransfLink CSEproof.match_prog := by
    unfold CSEproof.match_prog CSE.transf_fundef
    infer_instance
  .ofRel CSEproof.match_prog (fun _ _ => CSEproof.transf_program_match)
    fun p tp h => CSEproof.transf_program_correct p tp h

omit [Inlining.InliningOracle] [Linearize.EnumerationOracle] [Allocation.RegallocOracle] in
theorem deadcode : SoundTranslation RTL.semantics RTL.semantics Deadcode.transf_program :=
  haveI : TransfLink Deadcodeproof.match_prog := by
    unfold Deadcodeproof.match_prog Deadcode.transf_fundef
    infer_instance
  .ofRel Deadcodeproof.match_prog (fun _ _ => Deadcodeproof.transf_program_match)
    fun p tp h => Deadcodeproof.transf_program_correct p tp h

omit [CompilerOptions] [Inlining.InliningOracle] [Linearize.EnumerationOracle]
  [Allocation.RegallocOracle] in
theorem unusedglob : SoundTranslation RTL.semantics RTL.semantics Unusedglob.transform_program :=
  .ofRel Unusedglobproof.match_prog (fun _ _ => Unusedglobproof.transf_program_match)
    fun _ _ => Unusedglobproof.transf_program_correct

omit [Linearize.EnumerationOracle] [Allocation.RegallocOracle] in
theorem optimize_sound (syms : Asmgen.Symbols) :
    SoundTranslation RTL.semantics RTL.semantics (optimize syms) :=
  (SoundTranslation.optional _ (.ofPass tailcall)).bind <| inlining.bind <|
    (SoundTranslation.ofPass renumber).bind <|
    (SoundTranslation.optional _ (constprop syms)).bind <|
    (SoundTranslation.optional _ (.ofPass renumber)).bind <|
    (SoundTranslation.optional _ cse).bind <|
    (SoundTranslation.optional _ deadcode).bind unusedglob

theorem lower_sound (syms : Asmgen.Symbols) :
    SoundTranslation RTL.semantics Linear.semantics (lower syms) :=
  (optimize_sound syms).bind (.ofPass RtlBackend.lower_verified)

theorem sound (syms : Asmgen.Symbols) (rel : Asm.Relocation) :
    SoundTranslation RTL.semantics (Asm.semantics abi.kind rel) (compile syms) :=
  (lower_sound syms).bind (.ofPass (LinearBackend.verified syms rel))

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
