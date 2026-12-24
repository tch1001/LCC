/- Verified ARM compilation from CompCert C to assembly before the expansion
   of pseudo-instructions: the theorem of CompCert itself, for its 32-bit ARM
   port. Unlike `ExpandedC` it restricts neither the functions nor the stack,
   and covers definitions of variadic functions. Expansion, the copies of the
   calling convention included, is not part of it. -/
import LCC.ARM.ExpandedFront
import LCC.ARM.Upper.Front

namespace LCC.ARM.AsmC

open LCC.Smallstep
open Upper (Conf)
open Upper.Bridge (Agree lift)
open Upper.Allocation (RegallocOracle)
open LCC (NList)

theorem semantics_single {cfg : Config} {ext : ExternalCall} (E : ExternalOk ext) (p : Asm.Program) :
    single_events (Asm.semantics cfg ext p) := by
  rintro s _ s' ⟨t, h, rfl⟩
  simp only [Adapter.trace, List.length_map]
  cases h with
  | internal => exact Nat.zero_le 1
  | builtin _ _ he => exact E.single he
  | external_fn _ _ _ he => exact E.single he

variable [Conf] [RegallocOracle]

/-- From RTL: register allocation and the backend for LTL. -/
def lowerWith (oracle : Linearize.Oracle) (q : ExpandedRtl.Program) : Res Asm.Program :=
  transform (transf_partial_fundef Upper.Allocation.transf_function) q >>= LtlBackend.compileWith oracle Conf.cfg

theorem lower_verified [Upper.ExternalCalls] {calls : Calls} (A : Agree calls) (C : calls.Ok)
    (oracle : Linearize.Oracle) :
    Verified Conf.cfg (Events.external_call Conf.cfg calls) ExpandedRtl.semantics (lowerWith oracle) :=
  (LtlBackend.verifiedWith oracle Conf.cfg (Events.external_ok _ C)).pass
    (fun h => ExpandedRtl.allocation_forward A ((ExpandedRtl.transform_eq ..).trans h))
    ExpandedRtl.semantics_receptive

variable [CompilerOptions] [Upper.SimplExpr.FreshIdentOracle] [Upper.Selection.IfConversionHeuristic]
  [Upper.RTLgen.BranchPredictionOracle] [Upper.Inlining.InliningOracle]

abbrev Program := Upper.Csyntax.program

/-- Compile a unit. -/
def compileWith (oracle : Linearize.Oracle) (p : Program) : Res Asm.Program :=
  (Upper.Front.lower p).bind (lowerWith oracle)

variable [Upper.ExternalCalls] {calls : Calls} {oracle : Linearize.Oracle} {p : Program} {tp : Asm.Program}

/-- CompCert C with every evaluation order that the language allows. -/
def semantics (p : Program) : Semantics := lift (Upper.Csem.semantics p)

/-- CompCert C with the evaluation order that the compiler picks. -/
def strategy (p : Program) : Semantics := lift (Upper.Cstrategy.semantics p)

theorem forward (A : Agree calls) (C : calls.Ok) {S : Upper.Smallstep.Semantics} {q : ExpandedRtl.Program}
    (sim : Upper.Smallstep.ForwardSimulation S (Upper.RTL.semantics q)) (h : lowerWith oracle q = .ok tp) :
    ForwardSimulation (lift S) (Asm.semantics Conf.cfg (Events.external_call Conf.cfg calls) tp) :=
  compose_forward_simulations (ExpandedFront.lift_forward (sem := fun _ : Unit => S) (p := ()) sim)
    ((lower_verified A C oracle).forward h)

theorem backward (A : Agree calls) (C : calls.Ok) {q : ExpandedRtl.Program}
    (sim : Upper.Smallstep.ForwardSimulation (Upper.Front.pieces p) (Upper.RTL.semantics q))
    (h : lowerWith oracle q = .ok tp) :
    BackwardSimulation (semantics p) (Asm.semantics Conf.cfg (Events.external_call Conf.cfg calls) tp) := by
  have F := forward A C sim h
  have E := Events.external_ok Conf.cfg C
  refine compose_backward_simulation (semantics_single E tp)
    (Upper.Bridge.lift_backward (Upper.Front.strategy_backward p))
    (Backward.forward_to_backward_simulation _ _ F ?_ (Asm.semantics_determinate E tp))
  refine Upper.Bridge.adapt_receptive (Upper.Front.pieces_receptive p) fun id => ?_
  obtain ⟨_, _, _, F⟩ := F
  exact (Adapter.public_lookup tp id).symm.trans (F.fsim_public_preserved id)

/-- `Compiler.transf_c_program_correct`: every behaviour of the assembly is
    one that C allows, or continues a behaviour in which C goes wrong. -/
theorem compile_backward (A : Agree calls) (C : calls.Ok) (h : compileWith oracle p = .ok tp) :
    BackwardSimulation (semantics p) (Asm.semantics Conf.cfg (Events.external_call Conf.cfg calls) tp) := by
  obtain ⟨q, hq, h⟩ := Res.bind_inversion h
  exact backward A C (Upper.Front.pieces_sound.forward hq) h

/-- `Compiler.transf_c_program_preservation`. -/
theorem compile_improves (A : Agree calls) (C : calls.Ok) (h : compileWith oracle p = .ok tp) {b : ProgramBehavior}
    (run : ProgramBehaves (Asm.semantics Conf.cfg (Events.external_call Conf.cfg calls) tp) b) :
    ∃ b', ProgramBehaves (semantics p) b' ∧ behavior_improves b' b :=
  backward_simulation_behavior_improves (compile_backward A C h) run

/-- `Compiler.separate_transf_c_program_correct`. -/
theorem separate_correct (A : Agree calls) (C : calls.Ok) {ps : NList Program} {ts : NList Asm.Program}
    (units : compile_units (compileWith oracle) ps = .ok ts) (linked : Upper.link_list ps = some p) :
    ∃ tp, LCC.link_list ts = some tp ∧
      BackwardSimulation (semantics p) (Asm.semantics Conf.cfg (Events.external_call Conf.cfg calls) tp) := by
  obtain ⟨qs, hqs, hts⟩ := ExpandedFront.units_bind.mp units
  obtain ⟨q, lq, sim⟩ := ExpandedFront.units_forward Upper.Front.pieces_sound hqs linked
  obtain ⟨tp, lt, h⟩ := (lower_verified A C oracle).compile_link hts lq
  exact ⟨tp, lt, backward A C sim h⟩

end LCC.ARM.AsmC
