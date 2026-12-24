/- The verified front end from CompCert C to Cminor on the 32-bit instance,
   as Compiler.transf_c_program orders it, and its composition with the
   passes from Cminor to RTL. -/
import LCC.ARM.Upper.Cminorgenproof
import LCC.ARM.Upper.Cshmgenproof
import LCC.ARM.Upper.Middle
import LCC.ARM.Upper.SimplExprproof
import LCC.ARM.Upper.SimplLocalsproof

namespace LCC.ARM.Upper.Front

open Smallstep Pass

variable [Conf]

section
variable [ExternalCalls]

/-! ## The backward simulation from C

The semantics of C allows several evaluation orders, of which `Cstrategy`
picks one, and a transition of it can produce several events. The transitions
are cut into pieces of one event before the simulation is reversed, as in
`Compiler.c_semantic_preservation`. -/

/-- The chosen evaluation strategy, one event at a time. -/
def pieces (p : Csyntax.program) : Semantics := atomic (Cstrategy.semantics p)

theorem strongly_receptive (p : Csyntax.program) : StronglyReceptive (Cstrategy.semantics p) := by
  classical
  haveI : Cstrategy.StrategyDecisions (Csem.globalenv p) :=
    ⟨fun _ _ _ _ => Classical.propDecidable _, fun _ _ _ _ _ _ => Classical.propDecidable _⟩
  obtain ⟨receptive, traces⟩ := Cstrategy.semantics_strongly_receptive p
  exact ⟨receptive, fun s t s' h => traces s t s' h⟩

theorem pieces_receptive (p : Csyntax.program) : Receptive (pieces p) :=
  atomic_receptive (strongly_receptive p)

/-- Every behaviour of the strategy is one that C allows. -/
theorem strategy_backward (p : Csyntax.program) : BackwardSimulation (Csem.semantics p) (pieces p) := by
  classical
  haveI : Cstrategy.StrategyDecisions (Csem.globalenv p) :=
    ⟨fun _ _ _ _ => Classical.propDecidable _, fun _ _ _ _ _ _ => Classical.propDecidable _⟩
  exact factor_backward_simulation (Cstrategy.strategy_simulation p) (Csem.semantics_single_events p)
    (strongly_receptive p).ssr_well_behaved

end

variable [CompilerOptions] [SimplExpr.FreshIdentOracle]

def frontEnd (p : Csyntax.program) : Res Cminor.program :=
  (SimplExpr.transl_program p).bind fun p => (SimplLocals.transf_program p).bind fun p =>
  (Cshmgen.transl_program p).bind Cminorgen.transl_program

theorem frontEnd_sound [ExternalCalls] : SoundTranslation Cstrategy.semantics Cminor.semantics frontEnd :=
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

variable [Selection.IfConversionHeuristic] [RTLgen.BranchPredictionOracle]
  [Inlining.InliningOracle]

def lower (p : Csyntax.program) : Res RTL.program := (frontEnd p).bind Middle.lower

variable [ExternalCalls]

theorem lower_sound : SoundTranslation Cstrategy.semantics RTL.semantics lower :=
  frontEnd_sound.bind Middle.lower_sound

theorem pieces_sound : SoundTranslation pieces RTL.semantics lower := by
  obtain ⟨rel, pass, ok⟩ := lower_sound.exists_pass
  exact ⟨rel, ⟨pass.linked, fun h => factor_forward_simulation (pass.forward h) (RTL.semantics_receptive _).sr_traces⟩, ok⟩

end LCC.ARM.Upper.Front
