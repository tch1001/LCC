/-
  The verified compiler from CompCert C to machine words: `Compiler` in front
  of `MachineBackend`. A successful compilation gives the first state of an
  A64 machine, with code, constants, data and stack in its memory. The same
  holds for units that are compiled one by one, linked and then loaded.
-/
import LCC.AArch64.Complements
import LCC.AArch64.MachineBackend

namespace LCC.AArch64.MachineCompiler
open Smallstep Target Machine

variable [abi : ABI] [CompilerOptions] [SimplExpr.FreshIdentOracle]
  [Selection.IfConversionHeuristic] [RTLgen.BranchPredictionOracle] [Inlining.InliningOracle]
  [Linearize.EnumerationOracle] [Allocation.RegallocOracle]

/-- Compile for a stack of `N` bytes, and load at address `lo`. -/
def transf_c_program (syms : Asmgen.Symbols) (N lo : Nat) (p : Csyntax.program) : Res (Asm.Program × Loading) :=
  (Compiler.lower syms p).bind (MachineBackend.compile abi.kind syms N lo)

variable [ExternalCalls] {syms : Asmgen.Symbols} {N lo : Nat} {lib : Library} {r : Loading}
  (p : Csyntax.program) (xp : Asm.Program) [Cstrategy.StrategyDecisions (Csem.globalenv p)]

/-- Every behavior of the words in memory is one that the C semantics allows,
    up to undefined behavior of the source. What is assumed is that library
    functions do what the semantics of external functions says. -/
theorem transf_c_program_correct (h : transf_c_program syms N lo p = .ok (xp, r)) (entries : lib.entry = r.entry)
    (library : Faithful abi.kind (Reserved r.lo r.mid) r.image lib (LCC.Genv.globalenv xp)) :
    BackwardSimulation (Csem.semantics p)
      (Machine.semantics lib (LCC.Genv.to_senv (LCC.Genv.globalenv xp)) r.start) := by
  obtain ⟨q, lowered, h⟩ := bind_ok.mp h
  obtain ⟨translated, loads⟩ := MachineBackend.compile_inv h
  exact Compiler.c_backward p (Machine.semantics_determinate library r.start)
    (compose_forward_simulations ((Compiler.lower_sound syms).forward lowered)
      (MachineBackend.machine_forward translated library (load_loaded loads entries)))

theorem behavior_improves (h : transf_c_program syms N lo p = .ok (xp, r)) (entries : lib.entry = r.entry)
    (library : Faithful abi.kind (Reserved r.lo r.mid) r.image lib (LCC.Genv.globalenv xp)) {b : ProgramBehavior}
    (target : ProgramBehaves (Machine.semantics lib (LCC.Genv.to_senv (LCC.Genv.globalenv xp)) r.start) b) :
    ∃ b', ProgramBehaves (Csem.semantics p) b' ∧ LCC.behavior_improves b' b :=
  backward_simulation_behavior_improves (transf_c_program_correct p xp h entries library) target

/-- A program without external functions: nothing is assumed. -/
theorem closed_correct (h : transf_c_program syms N lo p = .ok (xp, r)) (none : externals (LCC.Genv.globalenv xp) = []) :
    BackwardSimulation (Csem.semantics p)
      (Machine.semantics (closed r) (LCC.Genv.to_senv (LCC.Genv.globalenv xp)) r.start) :=
  transf_c_program_correct p xp h rfl (closed_faithful abi.kind _ _ none)

/-! ## Separate compilation -/

/-- Compile units one by one, link the assembly, check the stack bound, and
    load at address `lo`. -/
def transf_c_units (syms : Asmgen.Symbols) (N lo : Nat) (ps : NList Csyntax.program) : Res (Asm.Program × Loading) :=
  (ExpandedCompiler.transf_c_units syms N ps).bind fun xp =>
    match load xp lo N with
    | some r => .ok (xp, r)
    | none => .error (msg "AArch64: the program cannot be loaded")

omit [Cstrategy.StrategyDecisions (Csem.globalenv p)] in
private theorem units_forward (rel : Asm.Relocation) {N : Int} {ps : NList Csyntax.program} {tp : Asm.Program}
    (ok : ExpandedCompiler.transf_c_units syms N ps = .ok tp) (linked : link_list ps = some p) :
    ForwardSimulation (Cstrategy.semantics p) (Expanded.semantics abi.kind rel N tp) := by
  obtain ⟨ts, units, ok⟩ := bind_ok.mp ok
  obtain ⟨q, lowered, ok⟩ := bind_ok.mp ok
  obtain ⟨_, bounded, ok⟩ := bind_ok.mp ok
  obtain ⟨_, _, lowered', lt, h, sim⟩ := ExpandedCompiler.units_link p units linked
  cases lowered.symm.trans lowered'
  cases (ExpandedCompiler.link_ok.mp ok).symm.trans lt
  cases (ExpandedBackend.compileBounded_inv bounded).1.symm.trans h
  exact compose_forward_simulations sim (ExpandedBackend.bounded_forward rel bounded)

theorem transf_c_units_correct {ps : NList Csyntax.program} (h : transf_c_units syms N lo ps = .ok (xp, r))
    (linked : link_list ps = some p) (entries : lib.entry = r.entry)
    (library : Faithful abi.kind (Reserved r.lo r.mid) r.image lib (LCC.Genv.globalenv xp)) :
    BackwardSimulation (Csem.semantics p)
      (Machine.semantics lib (LCC.Genv.to_senv (LCC.Genv.globalenv xp)) r.start) := by
  obtain ⟨xp', compiled, h⟩ := bind_ok.mp h
  split at h
  · rename_i loads
    cases h
    exact Compiler.c_backward p (Machine.semantics_determinate library r.start)
      (compose_forward_simulations (units_forward p r.image.relocation compiled linked)
        (Machine.machine_forward library (load_loaded loads entries)))
  · contradiction

/-! ## Behaviors -/

attribute [local instance] Complements.strategyDecisions

omit [Cstrategy.StrategyDecisions (Csem.globalenv p)] in
/-- The statements of driver/Complements.v for the words in memory. -/
theorem refines (h : transf_c_program syms N lo p = .ok (xp, r)) (entries : lib.entry = r.entry)
    (library : Faithful abi.kind (Reserved r.lo r.mid) r.image lib (LCC.Genv.globalenv xp)) :
    Complements.Refines (Csem.semantics p)
      (Machine.semantics lib (LCC.Genv.to_senv (LCC.Genv.globalenv xp)) r.start) :=
  .of_backward (transf_c_program_correct p xp h entries library)

omit [Cstrategy.StrategyDecisions (Csem.globalenv p)] in
theorem closed_refines (h : transf_c_program syms N lo p = .ok (xp, r)) (none : externals (LCC.Genv.globalenv xp) = []) :
    Complements.Refines (Csem.semantics p)
      (Machine.semantics (closed r) (LCC.Genv.to_senv (LCC.Genv.globalenv xp)) r.start) :=
  .of_backward (closed_correct p xp h none)

end LCC.AArch64.MachineCompiler
