/- The verified passes from Cminor to RTL on the 32-bit instance, as
   Compiler.transf_cminor_program and Compiler.transf_rtl_program order
   them. -/
import LCC.ARM.Upper.CSEproof
import LCC.ARM.Upper.Constpropproof
import LCC.ARM.Upper.Deadcodeproof
import LCC.ARM.Upper.Inliningproof
import LCC.ARM.Upper.Renumberproof
import LCC.ARM.Upper.RTLgenproof
import LCC.ARM.Upper.Selectionproof
import LCC.ARM.Upper.Tailcallproof
import LCC.ARM.Upper.Unusedglobproof
import LCC.ARM.Upper.VerifiedPass

namespace LCC.ARM.Upper.Middle

open Smallstep Pass

variable [Conf] [CompilerOptions] [Inlining.InliningOracle]

/-- The RTL passes in the order of `Compiler.transf_rtl_program`. Inlining
    follows an oracle: any choice of the calls to expand is correct. -/
def optimize (p : RTL.program) : Res RTL.program :=
  (passIf (optim_tailcalls ()) (total Tailcall.transf_program) p).bind fun p =>
  (Inlining.transf_program p).bind fun p =>
  (total Renumber.transf_program p).bind fun p =>
  (passIf (optim_constprop ()) (total Constprop.transf_program) p).bind fun p =>
  (passIf (optim_constprop ()) (total Renumber.transf_program) p).bind fun p =>
  (passIf (optim_CSE ()) CSE.transf_program p).bind fun p =>
  (passIf (optim_redundancy ()) Deadcode.transf_program p).bind Unusedglob.transform_program

variable [Selection.IfConversionHeuristic] [RTLgen.BranchPredictionOracle]

/-- Selection fails unless the program declares the 64-bit runtime helpers. -/
def lower (p : Cminor.program) : Res RTL.program :=
  (Selection.sel_program p).bind fun p => (RTLgen.transl_program p).bind optimize

variable [ExternalCalls]

omit [CompilerOptions] [Inlining.InliningOracle] [Selection.IfConversionHeuristic]
  [RTLgen.BranchPredictionOracle] in
theorem tailcall : VerifiedPass RTL.semantics RTL.semantics
    (Graph (total Tailcall.transf_program)) :=
  .total Tailcall.transf_fundef (link := TransfTotalLink Tailcall.transf_function)
    fun p tp h => Tailcallproof.transf_program_correct p tp h

omit [CompilerOptions] [Inlining.InliningOracle] [Selection.IfConversionHeuristic]
  [RTLgen.BranchPredictionOracle] in
theorem renumber : VerifiedPass RTL.semantics RTL.semantics
    (Graph (total Renumber.transf_program)) :=
  .total Renumber.transf_fundef (link := TransfTotalLink Renumber.transf_function)
    fun p tp h => Renumberproof.transf_program_correct p tp h

omit [CompilerOptions] [Selection.IfConversionHeuristic] [RTLgen.BranchPredictionOracle] in
theorem inlining : SoundTranslation RTL.semantics RTL.semantics Inlining.transf_program :=
  haveI : TransfLink Inliningproof.match_prog := by
    unfold Inliningproof.match_prog Inlining.transf_fundef
    infer_instance
  .ofRel Inliningproof.match_prog (fun _ _ => Inliningproof.transf_program_match)
    fun p tp h => Inliningproof.transf_program_correct p tp h

omit [CompilerOptions] [Inlining.InliningOracle] [Selection.IfConversionHeuristic]
  [RTLgen.BranchPredictionOracle] in
theorem unusedglob : SoundTranslation RTL.semantics RTL.semantics Unusedglob.transform_program :=
  .ofRel Unusedglobproof.match_prog (fun _ _ => Unusedglobproof.transf_program_match)
    fun _ _ => Unusedglobproof.transf_program_correct

omit [Inlining.InliningOracle] [Selection.IfConversionHeuristic]
  [RTLgen.BranchPredictionOracle] in
theorem constprop : SoundTranslation RTL.semantics RTL.semantics (total Constprop.transf_program) :=
  haveI : TransfLink Constpropproof.match_prog := by
    unfold Constpropproof.match_prog Constprop.transf_fundef
    infer_instance
  .ofRel Constpropproof.match_prog
    (fun p _ h => by cases h; exact Constpropproof.transf_program_match p)
    fun p tp h => Constpropproof.transf_program_correct p tp h

omit [Inlining.InliningOracle] [Selection.IfConversionHeuristic]
  [RTLgen.BranchPredictionOracle] in
theorem cse : SoundTranslation RTL.semantics RTL.semantics CSE.transf_program :=
  haveI : TransfLink CSEproof.match_prog := by
    unfold CSEproof.match_prog CSE.transf_fundef
    infer_instance
  .ofRel CSEproof.match_prog (fun _ _ => CSEproof.transf_program_match)
    fun p tp h => CSEproof.transf_program_correct p tp h

omit [Inlining.InliningOracle] [Selection.IfConversionHeuristic]
  [RTLgen.BranchPredictionOracle] in
theorem deadcode : SoundTranslation RTL.semantics RTL.semantics Deadcode.transf_program :=
  haveI : TransfLink Deadcodeproof.match_prog := by
    unfold Deadcodeproof.match_prog Deadcode.transf_fundef
    infer_instance
  .ofRel Deadcodeproof.match_prog (fun _ _ => Deadcodeproof.transf_program_match)
    fun p tp h => Deadcodeproof.transf_program_correct p tp h

omit [Selection.IfConversionHeuristic] [RTLgen.BranchPredictionOracle] in
theorem optimize_sound : SoundTranslation RTL.semantics RTL.semantics optimize :=
  (SoundTranslation.optional _ (.ofPass tailcall)).bind <| inlining.bind <|
    (SoundTranslation.ofPass renumber).bind <|
    (SoundTranslation.optional _ constprop).bind <|
    (SoundTranslation.optional _ (.ofPass renumber)).bind <|
    (SoundTranslation.optional _ cse).bind <|
    (SoundTranslation.optional _ deadcode).bind unusedglob

omit [CompilerOptions] [Inlining.InliningOracle] [Selection.IfConversionHeuristic] in
theorem rtlgen : VerifiedPass CminorSel.semantics RTL.semantics (Graph RTLgen.transl_program) :=
  .partial RTLgen.transl_fundef (link := TransfPartialLink RTLgen.transl_function)
    fun p tp h => RTLgenproof.transf_program_correct p tp h

omit [Inlining.InliningOracle] [RTLgen.BranchPredictionOracle] in
theorem selection : SoundTranslation Cminor.semantics CminorSel.semantics Selection.sel_program :=
  .ofRel Selectionproof.match_prog Selectionproof.transf_program_match
    fun p tp h => Selectionproof.transf_program_correct p tp h

theorem lower_sound : SoundTranslation Cminor.semantics RTL.semantics lower :=
  selection.bind <| (SoundTranslation.ofPass rtlgen).bind optimize_sound

end LCC.ARM.Upper.Middle
