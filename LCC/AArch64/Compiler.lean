/- The verified compiler from CompCert C to unexpanded AArch64 assembly:
   driver/Compiler.v for this target, with all its passes. -/
import LCC.AArch64.CminorBackend
import LCC.AArch64.Cminorgenproof
import LCC.AArch64.Cshmgenproof
import LCC.AArch64.SimplExprproof
import LCC.AArch64.SimplLocalsproof

namespace LCC.AArch64.Compiler
open Smallstep Target

variable [abi : ABI] [CompilerOptions] [SimplExpr.FreshIdentOracle]
  [Selection.IfConversionHeuristic] [RTLgen.BranchPredictionOracle] [Inlining.InliningOracle]
  [Linearize.EnumerationOracle] [Allocation.RegallocOracle]

/-- The front end proper: from C to Cminor. -/
def frontEnd (p : Csyntax.program) : Res Cminor.program :=
  (SimplExpr.transl_program p).bind fun p =>
  (SimplLocals.transf_program p).bind fun p =>
  (Cshmgen.transl_program p).bind Cminorgen.transl_program

/-- All passes in front of Stacking. -/
def lower (syms : Asmgen.Symbols) (p : Csyntax.program) : Res Linear.program :=
  (frontEnd p).bind (CminorBackend.lower syms)

/-- `Compiler.transf_c_program`. -/
def transf_c_program (syms : Asmgen.Symbols) (p : Csyntax.program) : Res Asm.Program :=
  (lower syms p).bind (LinearBackend.compile abi.kind syms)

variable [ExternalCalls]

omit [Selection.IfConversionHeuristic] [RTLgen.BranchPredictionOracle] [Inlining.InliningOracle]
  [Linearize.EnumerationOracle] [Allocation.RegallocOracle] in
theorem frontEnd_sound : SoundTranslation Cstrategy.semantics Cminor.semantics frontEnd :=
  have simplExpr : SoundTranslation Cstrategy.semantics Clight.semantics1 _ :=
    .ofRel SimplExprproof.match_prog (fun _ _ => SimplExprproof.transf_program_match)
      fun p tp h => SimplExprproof.transl_program_correct p tp h
  have simplLocals : SoundTranslation Clight.semantics1 Clight.semantics2 _ :=
    .ofRel SimplLocalsproof.match_prog (fun _ _ => SimplLocalsproof.match_transf_program)
      fun p tp h => SimplLocalsproof.transf_program_correct p tp h
  have cshmgen : SoundTranslation Clight.semantics2 Csharpminor.semantics _ :=
    .ofRel Cshmgenproof.match_prog (fun _ _ => Cshmgenproof.transf_program_match)
      fun p tp h => Cshmgenproof.transl_program_correct p tp h
  have cminorgen : SoundTranslation Csharpminor.semantics Cminor.semantics _ :=
    haveI : TransfLink Cminorgenproof.match_prog := by
      unfold Cminorgenproof.match_prog Cminorgen.transl_fundef
      infer_instance
    .ofRel Cminorgenproof.match_prog (fun _ _ => Cminorgenproof.transf_program_match)
      fun p tp h => Cminorgenproof.transl_program_correct p tp h
  simplExpr.bind (simplLocals.bind (cshmgen.bind cminorgen))

theorem lower_sound (syms : Asmgen.Symbols) :
    SoundTranslation Cstrategy.semantics Linear.semantics (lower syms) :=
  frontEnd_sound.bind (CminorBackend.lower_sound syms)

theorem sound (syms : Asmgen.Symbols) (rel : Asm.Relocation) :
    SoundTranslation Cstrategy.semantics (Asm.semantics abi.kind rel) (transf_c_program syms) :=
  (lower_sound syms).bind (.ofPass (LinearBackend.verified syms rel))

omit [CompilerOptions] [SimplExpr.FreshIdentOracle] [Selection.IfConversionHeuristic]
  [RTLgen.BranchPredictionOracle] [Inlining.InliningOracle] [Linearize.EnumerationOracle]
  [Allocation.RegallocOracle] in
/-- From the evaluation strategy to every evaluation order allowed by C, as
    in the last part of `Compiler.c_semantic_preservation`. -/
theorem c_backward (p : Csyntax.program) [Cstrategy.StrategyDecisions (Csem.globalenv p)]
    {code : Semantics} (target : Determinate code)
    (sim : ForwardSimulation (Cstrategy.semantics p) code) :
    BackwardSimulation (Csem.semantics p) code := by
  have source : StronglyReceptive (Cstrategy.semantics p) :=
    let ⟨receptive, traces⟩ := Cstrategy.semantics_strongly_receptive p
    ⟨receptive, fun s t s' h => traces s t s' h⟩
  exact compose_backward_simulation target.sd_traces
    (factor_backward_simulation (Cstrategy.strategy_simulation p)
      (Csem.semantics_single_events p) source.ssr_well_behaved)
    (forward_to_backward_simulation _ _ (factor_forward_simulation sim target.sd_traces)
      (atomic_receptive source) target)

variable {syms : Asmgen.Symbols} (rel : Asm.Relocation)

/-- `Compiler.transf_c_program_correct`: every behavior of the assembly code
    is a behavior that the C semantics allows, up to undefined behavior of the
    source. -/
theorem transf_c_program_correct (p : Csyntax.program) (tp : Asm.Program)
    [Cstrategy.StrategyDecisions (Csem.globalenv p)] (h : transf_c_program syms p = .ok tp) :
    BackwardSimulation (Csem.semantics p) (Asm.semantics abi.kind rel tp) :=
  c_backward p (Asm.semantics_determinate abi.kind rel tp) ((sound syms rel).forward h)

/-- `Compiler.separate_transf_c_program_correct`: units compiled one by one
    link to assembly code that is correct for the linked C program. -/
theorem separate_transf_c_program_correct {ps : NList Csyntax.program} {ts : NList Asm.Program}
    (p : Csyntax.program) [Cstrategy.StrategyDecisions (Csem.globalenv p)]
    (ok : compileUnits (transf_c_program syms) ps = .ok ts) (linked : link_list ps = some p) :
    ∃ tp, link_list ts = some tp ∧
      BackwardSimulation (Csem.semantics p) (Asm.semantics abi.kind rel tp) := by
  obtain ⟨tp, lt, sim⟩ := (sound syms rel).separate_forward ok linked
  exact ⟨tp, lt, c_backward p (Asm.semantics_determinate abi.kind rel tp) sim⟩

end LCC.AArch64.Compiler
