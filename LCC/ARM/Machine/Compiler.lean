/- From CompCert C to the words in memory. -/
import LCC.ARM.Machine.Program
import LCC.ARM.ExpandedC

namespace LCC.ARM.A32
open LCC.Smallstep
open Upper (Conf)
open Upper.Bridge (Agree)
open Upper.Allocation (RegallocOracle)
open LCC (NList)

variable [Conf] [Caller] [CompilerOptions] [Upper.SimplExpr.FreshIdentOracle] [Upper.Selection.IfConversionHeuristic]
  [Upper.RTLgen.BranchPredictionOracle] [Upper.Inlining.InliningOracle] [RegallocOracle] [Upper.ExternalCalls]
  {calls : Calls} {oracle : Linearize.Oracle} {size : Int} {p : ExpandedC.Program} {tp : Asm.Program}
  {fixed : Address → Prop} {address : Ident → Option Address} {lib : Library} {start : MState}

/-- The machine that runs the loaded program `tp`, with `lib` for its external
    functions. Memory at the addresses `fixed` is read-only. -/
abbrev running (lib : Library) (fixed : Address → Prop) (start : MState) (tp : Asm.Program) : Semantics :=
  semantics Conf.cfg.target lib fixed (Adapter.symbols tp) start

/-- The surroundings of a loaded program do what the proof needs. -/
structure Surroundings (calls : Calls) (size : Int) (tp : Asm.Program) (fixed : Address → Prop) (address : Ident → Option Address)
    (lib : Library) (start : MState) : Prop where
  library : Faithful Conf.cfg (Events.external_call Conf.cfg calls) size tp fixed address lib
  loaded : Loaded Conf.cfg size tp fixed address lib start

omit [CompilerOptions] [Upper.SimplExpr.FreshIdentOracle] [Upper.Selection.IfConversionHeuristic]
  [Upper.RTLgen.BranchPredictionOracle] [Upper.Inlining.InliningOracle] [RegallocOracle] [Upper.ExternalCalls] in
/-- What is proved of expanded assembly holds of the machine. -/
theorem lift_backward {L : Semantics} (little : Conf.cfg.big_endian = false) (C : calls.Ok)
    (around : Surroundings calls size tp fixed address lib start)
    (sim : letI := byteOffsets; BackwardSimulation L (Expanded.semantics Conf.cfg (Events.external_call Conf.cfg calls) size tp)) :
    BackwardSimulation L (running lib fixed start tp) :=
  compose_backward_simulation (semantics_single around.library _ _) sim
    (machine_backward little (Events.external_ok _ C) around.library around.loaded)

/-- For complete programs without recursion, whose stack is checked: every
    behaviour of the machine is one that C allows, or continues one in which
    the C program goes wrong. -/
theorem build_backward (little : Conf.cfg.big_endian = false) (A : Agree calls) (C : calls.Ok)
    (h : ExpandedC.buildWith oracle size p = .ok tp) (around : Surroundings calls size tp fixed address lib start) :
    BackwardSimulation (ExpandedC.semantics p) (running lib fixed start tp) :=
  lift_backward little C around (letI := byteOffsets; ExpandedC.build_backward A C h)

theorem compile_backward (little : Conf.cfg.big_endian = false) (A : Agree calls) (C : calls.Ok)
    (h : ExpandedC.compileWith oracle p = .ok tp)
    (r : letI := byteOffsets; ExpandedC.Runnable oracle (Events.external_call Conf.cfg calls) p size)
    (around : Surroundings calls size tp fixed address lib start) :
    BackwardSimulation (ExpandedC.semantics p) (running lib fixed start tp) :=
  lift_backward little C around (letI := byteOffsets; ExpandedC.compile_backward A C h r)

/-- For units that are compiled one by one and linked. -/
theorem buildUnits_backward (little : Conf.cfg.big_endian = false) (A : Agree calls) (C : calls.Ok) {ps : NList ExpandedC.Program}
    (ok : ExpandedC.buildUnits oracle size ps = .ok tp) (linked : Upper.link_list ps = some p)
    (around : Surroundings calls size tp fixed address lib start) :
    BackwardSimulation (ExpandedC.semantics p) (running lib fixed start tp) :=
  lift_backward little C around (letI := byteOffsets; (ExpandedC.buildUnits_correct A C ok linked).2)

/-- A program that is safe in every evaluation order has only its own
    behaviours on the machine. -/
theorem build_safe (little : Conf.cfg.big_endian = false) (A : Agree calls) (C : calls.Ok)
    (h : ExpandedC.buildWith oracle size p = .ok tp) (around : Surroundings calls size tp fixed address lib start)
    (safe : ∀ b, ProgramBehaves (ExpandedC.semantics p) b → not_wrong b) {b : ProgramBehavior}
    (run : ProgramBehaves (running lib fixed start tp) b) : ProgramBehaves (ExpandedC.semantics p) b :=
  backward_simulation_same_safe_behavior (build_backward little A C h around) safe run

end LCC.ARM.A32
