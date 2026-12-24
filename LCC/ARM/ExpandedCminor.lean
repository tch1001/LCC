/- Verified ARM compilation from Cminor to expanded assembly: instruction
   selection, RTL generation and the RTL passes in front of the backend. -/
import LCC.ARM.ExpandedFront
import LCC.ARM.Upper.Middle

namespace LCC.ARM.ExpandedCminor

open LCC.Smallstep
open Upper (Conf)
open Upper.Bridge (Agree lift)
open Upper.Allocation (RegallocOracle)
open LCC (NList)

variable [Conf] [Expanded.Offsets] [Caller] [CompilerOptions] [Upper.Selection.IfConversionHeuristic]
  [Upper.RTLgen.BranchPredictionOracle] [Upper.Inlining.InliningOracle] [RegallocOracle]

abbrev Program := Upper.Cminor.program

def semantics [Upper.ExternalCalls] (p : Program) : Semantics := lift (Upper.Cminor.semantics p)

/-- Compile a unit. -/
def compileWith (oracle : Linearize.Oracle) : Program → Res Asm.Program :=
  ExpandedFront.compileWith Upper.Middle.lower oracle

/-- Compile a complete program without recursion for `size` bytes of stack. -/
def buildWith (oracle : Linearize.Oracle) : Int → Program → Res Asm.Program :=
  ExpandedFront.buildWith Upper.Middle.lower oracle

/-- Compile the units of a complete program without recursion and link them. -/
def buildUnits (oracle : Linearize.Oracle) : Int → NList Program → Res Asm.Program :=
  ExpandedFront.buildUnits Upper.Middle.lower oracle

def Runnable (oracle : Linearize.Oracle) (ext : ExternalCall) (p : Program) (size : Int) : Prop :=
  ExpandedFront.Runnable Upper.Middle.lower oracle ext p size

variable [Upper.ExternalCalls] {calls : Calls} {oracle : Linearize.Oracle} {size : Int}
  {p : Program} {tp : Asm.Program}

theorem compile_forward (A : Agree calls) (C : calls.Ok) (h : compileWith oracle p = .ok tp)
    (r : Runnable oracle (Events.external_call Conf.cfg calls) p size) :
    ForwardSimulation (semantics p) (Expanded.semantics Conf.cfg (Events.external_call Conf.cfg calls) size tp) :=
  ExpandedFront.compile_forward Upper.Middle.lower_sound A C h r

theorem compile_backward (A : Agree calls) (C : calls.Ok) (h : compileWith oracle p = .ok tp)
    (r : Runnable oracle (Events.external_call Conf.cfg calls) p size) :
    BackwardSimulation (semantics p) (Expanded.semantics Conf.cfg (Events.external_call Conf.cfg calls) size tp) :=
  ExpandedFront.compile_backward Upper.Middle.lower_sound A C (Upper.Cminor.semantics_receptive p) h r

theorem build_forward (A : Agree calls) (C : calls.Ok) (h : buildWith oracle size p = .ok tp) :
    ForwardSimulation (semantics p) (Expanded.semantics Conf.cfg (Events.external_call Conf.cfg calls) size tp) :=
  ExpandedFront.build_forward Upper.Middle.lower_sound A C h

theorem build_backward (A : Agree calls) (C : calls.Ok) (h : buildWith oracle size p = .ok tp) :
    BackwardSimulation (semantics p) (Expanded.semantics Conf.cfg (Events.external_call Conf.cfg calls) size tp) :=
  ExpandedFront.build_backward Upper.Middle.lower_sound A C (Upper.Cminor.semantics_receptive p) h

/-- Safe Cminor programs have exactly the behaviours of their assembly. -/
theorem build_same_behaviors (A : Agree calls) (C : calls.Ok) (h : buildWith oracle size p = .ok tp)
    (safe : ∀ b, ProgramBehaves (semantics p) b → not_wrong b) (b : ProgramBehavior) :
    ProgramBehaves (semantics p) b ↔
      ProgramBehaves (Expanded.semantics Conf.cfg (Events.external_call Conf.cfg calls) size tp) b :=
  ExpandedFront.build_same_behaviors Upper.Middle.lower_sound A C (Upper.Cminor.semantics_receptive p) h safe b

/-- Separate compilation. The conditions on complete programs concern the
    linked RTL program; `buildUnits` checks them. -/
theorem separate_correct (A : Agree calls) (C : calls.Ok) {ps : NList Program} {ts : NList Asm.Program}
    (units : compile_units (compileWith oracle) ps = .ok ts) (linked : Upper.link_list ps = some p)
    (r : ∀ qs q, compile_units Upper.Middle.lower ps = .ok qs → LCC.link_list qs = some q →
      ExpandedRtl.Runnable oracle (Events.external_call Conf.cfg calls) q size) :
    ∃ tp, LCC.link_list ts = some tp ∧
      ForwardSimulation (semantics p) (Expanded.semantics Conf.cfg (Events.external_call Conf.cfg calls) size tp) ∧
      BackwardSimulation (semantics p) (Expanded.semantics Conf.cfg (Events.external_call Conf.cfg calls) size tp) :=
  ExpandedFront.separate_correct Upper.Middle.lower_sound A C (Upper.Cminor.semantics_receptive p) units linked r

/-- The checked program is the one the separately compiled units link to. -/
theorem buildUnits_correct (A : Agree calls) (C : calls.Ok) {ps : NList Program}
    (ok : buildUnits oracle size ps = .ok tp) (linked : Upper.link_list ps = some p) :
    (∀ ts, compile_units (compileWith oracle) ps = .ok ts → LCC.link_list ts = some tp) ∧
      ForwardSimulation (semantics p) (Expanded.semantics Conf.cfg (Events.external_call Conf.cfg calls) size tp) ∧
      BackwardSimulation (semantics p) (Expanded.semantics Conf.cfg (Events.external_call Conf.cfg calls) size tp) :=
  ExpandedFront.buildUnits_correct Upper.Middle.lower_sound A C (Upper.Cminor.semantics_receptive p) ok linked

end LCC.ARM.ExpandedCminor
