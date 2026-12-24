/- Verified ARM compilation from CompCert C to expanded assembly. -/
import LCC.ARM.ExpandedFront
import LCC.ARM.ExpandedRun
import LCC.ARM.Upper.Front

namespace LCC.ARM.ExpandedC

open LCC.Smallstep
open Upper (Conf)
open Upper.Bridge (Agree lift)
open Upper.Allocation (RegallocOracle)
open LCC (NList)

variable [Conf] [Expanded.Offsets] [Caller] [CompilerOptions] [Upper.SimplExpr.FreshIdentOracle] [Upper.Selection.IfConversionHeuristic]
  [Upper.RTLgen.BranchPredictionOracle] [Upper.Inlining.InliningOracle] [RegallocOracle]

abbrev Program := Upper.Csyntax.program

/-- CompCert C with every evaluation order that the language allows. -/
def semantics [Upper.ExternalCalls] (p : Program) : Semantics := lift (Upper.Csem.semantics p)

/-- CompCert C with the evaluation order that the compiler picks. -/
def strategy [Upper.ExternalCalls] (p : Program) : Semantics := lift (Upper.Cstrategy.semantics p)

/-- Compile a unit. -/
def compileWith (oracle : Linearize.Oracle) : Program → Res Asm.Program :=
  ExpandedFront.compileWith Upper.Front.lower oracle

/-- Compile a complete program without recursion for `size` bytes of stack. -/
def buildWith (oracle : Linearize.Oracle) : Int → Program → Res Asm.Program :=
  ExpandedFront.buildWith Upper.Front.lower oracle

/-- Compile the units of a complete program without recursion and link them. -/
def buildUnits (oracle : Linearize.Oracle) : Int → NList Program → Res Asm.Program :=
  ExpandedFront.buildUnits Upper.Front.lower oracle

def Runnable (oracle : Linearize.Oracle) (ext : ExternalCall) (p : Program) (size : Int) : Prop :=
  ExpandedFront.Runnable Upper.Front.lower oracle ext p size

variable [Upper.ExternalCalls] {calls : Calls} {oracle : Linearize.Oracle} {size : Int}
  {p : Program} {tp : Asm.Program}

omit [CompilerOptions] [Upper.SimplExpr.FreshIdentOracle] [Upper.Selection.IfConversionHeuristic]
  [Upper.RTLgen.BranchPredictionOracle] [Upper.Inlining.InliningOracle] [RegallocOracle] in
/-- From the picked evaluation order to all of them. -/
theorem allow (C : calls.Ok)
    (sim : BackwardSimulation (lift (Upper.Front.pieces p))
      (Expanded.semantics Conf.cfg (Events.external_call Conf.cfg calls) size tp)) :
    BackwardSimulation (semantics p) (Expanded.semantics Conf.cfg (Events.external_call Conf.cfg calls) size tp) :=
  compose_backward_simulation (Expanded.semantics_single (Events.external_ok Conf.cfg C) tp)
    (Upper.Bridge.lift_backward (Upper.Front.strategy_backward p)) sim

theorem compile_forward (A : Agree calls) (C : calls.Ok) (h : compileWith oracle p = .ok tp)
    (r : Runnable oracle (Events.external_call Conf.cfg calls) p size) :
    ForwardSimulation (strategy p) (Expanded.semantics Conf.cfg (Events.external_call Conf.cfg calls) size tp) :=
  ExpandedFront.compile_forward Upper.Front.lower_sound A C h r

/-- `Compiler.transf_c_program_correct`: every behaviour of the assembly is
    one that C allows, or continues a behaviour in which C goes wrong. -/
theorem compile_backward (A : Agree calls) (C : calls.Ok) (h : compileWith oracle p = .ok tp)
    (r : Runnable oracle (Events.external_call Conf.cfg calls) p size) :
    BackwardSimulation (semantics p) (Expanded.semantics Conf.cfg (Events.external_call Conf.cfg calls) size tp) :=
  allow C (ExpandedFront.compile_backward Upper.Front.pieces_sound A C (Upper.Front.pieces_receptive p) h r)

theorem build_forward (A : Agree calls) (C : calls.Ok) (h : buildWith oracle size p = .ok tp) :
    ForwardSimulation (strategy p) (Expanded.semantics Conf.cfg (Events.external_call Conf.cfg calls) size tp) :=
  ExpandedFront.build_forward Upper.Front.lower_sound A C h

/-- For complete programs without recursion the stack is checked. -/
theorem build_backward (A : Agree calls) (C : calls.Ok) (h : buildWith oracle size p = .ok tp) :
    BackwardSimulation (semantics p) (Expanded.semantics Conf.cfg (Events.external_call Conf.cfg calls) size tp) :=
  allow C (ExpandedFront.build_backward Upper.Front.pieces_sound A C (Upper.Front.pieces_receptive p) h)

/-- `Compiler.transf_c_program_preservation`: a behaviour of the assembly
    improves on one that C allows. -/
theorem build_improves (A : Agree calls) (C : calls.Ok) (h : buildWith oracle size p = .ok tp) {b : ProgramBehavior}
    (run : ProgramBehaves (Expanded.semantics Conf.cfg (Events.external_call Conf.cfg calls) size tp) b) :
    ∃ b', ProgramBehaves (semantics p) b' ∧ behavior_improves b' b :=
  backward_simulation_behavior_improves (build_backward A C h) run

/-- The assembly of a program that is safe in every evaluation order only
    has behaviours of the program. -/
theorem build_safe (A : Agree calls) (C : calls.Ok) (h : buildWith oracle size p = .ok tp)
    (safe : ∀ b, ProgramBehaves (semantics p) b → not_wrong b) {b : ProgramBehavior}
    (run : ProgramBehaves (Expanded.semantics Conf.cfg (Events.external_call Conf.cfg calls) size tp) b) :
    ProgramBehaves (semantics p) b :=
  backward_simulation_same_safe_behavior (build_backward A C h) safe run

/-- `Compiler.separate_transf_c_program_correct`. The conditions on complete
    programs concern the linked RTL program; `buildUnits` checks them. -/
theorem separate_correct (A : Agree calls) (C : calls.Ok) {ps : NList Program} {ts : NList Asm.Program}
    (units : compile_units (compileWith oracle) ps = .ok ts) (linked : Upper.link_list ps = some p)
    (r : ∀ qs q, compile_units Upper.Front.lower ps = .ok qs → LCC.link_list qs = some q →
      ExpandedRtl.Runnable oracle (Events.external_call Conf.cfg calls) q size) :
    ∃ tp, LCC.link_list ts = some tp ∧
      BackwardSimulation (semantics p) (Expanded.semantics Conf.cfg (Events.external_call Conf.cfg calls) size tp) := by
  obtain ⟨tp, l, _, sim⟩ := ExpandedFront.separate_correct Upper.Front.pieces_sound A C
    (Upper.Front.pieces_receptive p) units linked r
  exact ⟨tp, l, allow C sim⟩

/-- The checked program is the one the separately compiled units link to. -/
theorem buildUnits_correct (A : Agree calls) (C : calls.Ok) {ps : NList Program}
    (ok : buildUnits oracle size ps = .ok tp) (linked : Upper.link_list ps = some p) :
    (∀ ts, compile_units (compileWith oracle) ps = .ok ts → LCC.link_list ts = some tp) ∧
      BackwardSimulation (semantics p) (Expanded.semantics Conf.cfg (Events.external_call Conf.cfg calls) size tp) := by
  obtain ⟨l, _, sim⟩ := ExpandedFront.buildUnits_correct Upper.Front.pieces_sound A C
    (Upper.Front.pieces_receptive p) ok linked
  exact ⟨l, allow C sim⟩

end LCC.ARM.ExpandedC
