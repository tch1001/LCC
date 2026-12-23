/-
  From Linear to machine words.

  The expanded program is run by the machine model of `LCC.AArch64.Machine`,
  from words in memory. The premises describe the surroundings: the start-up
  code has loaded the program (`Loaded`), and the library functions that it
  calls behave as their semantics says (`Faithful`).
-/
import LCC.AArch64.Machine.Program
import LCC.AArch64.ExpandedBackend

namespace LCC.AArch64.MachineBackend
open Smallstep Machine

variable [ExternalCalls] {a : Archi.AbiKind} {syms : Asmgen.Symbols} {N : Int} {p : Linear.program} {xp : Asm.Program}
  {fixed : Address → Prop} {img : Image} {lib : Library} {start : MState}

theorem machine_forward (translated : ExpandedBackend.compileBounded a syms N p = .ok xp)
    (library : Faithful a fixed img lib (LCC.Genv.globalenv xp)) (loaded : Loaded fixed img lib N xp start) :
    ForwardSimulation (Linear.semantics (abi := ⟨a⟩) p)
      (Machine.semantics lib (LCC.Genv.to_senv (LCC.Genv.globalenv xp)) start) :=
  compose_forward_simulations (ExpandedBackend.bounded_forward img.relocation translated)
    (Machine.machine_forward library loaded)

theorem machine_backward (translated : ExpandedBackend.compileBounded a syms N p = .ok xp)
    (library : Faithful a fixed img lib (LCC.Genv.globalenv xp)) (loaded : Loaded fixed img lib N xp start) :
    BackwardSimulation (Linear.semantics (abi := ⟨a⟩) p)
      (Machine.semantics lib (LCC.Genv.to_senv (LCC.Genv.globalenv xp)) start) :=
  forward_to_backward_simulation _ _ (machine_forward translated library loaded)
    (Linear.semantics_receptive (abi := ⟨a⟩) p) (Machine.semantics_determinate library start)

/-- Every behavior of the words in memory improves a behavior of the Linear
    program. -/
theorem behavior_improves (translated : ExpandedBackend.compileBounded a syms N p = .ok xp)
    (library : Faithful a fixed img lib (LCC.Genv.globalenv xp)) (loaded : Loaded fixed img lib N xp start)
    {b : ProgramBehavior} (target : ProgramBehaves (Machine.semantics lib (LCC.Genv.to_senv (LCC.Genv.globalenv xp)) start) b) :
    ∃ b', ProgramBehaves (Linear.semantics (abi := ⟨a⟩) p) b' ∧ LCC.behavior_improves b' b :=
  backward_simulation_behavior_improves (machine_backward translated library loaded) target

theorem same_behaviors (translated : ExpandedBackend.compileBounded a syms N p = .ok xp)
    (library : Faithful a fixed img lib (LCC.Genv.globalenv xp)) (loaded : Loaded fixed img lib N xp start)
    (safe : ∀ b, ProgramBehaves (Linear.semantics (abi := ⟨a⟩) p) b → not_wrong b) (b : ProgramBehavior) :
    ProgramBehaves (Linear.semantics (abi := ⟨a⟩) p) b ↔
      ProgramBehaves (Machine.semantics lib (LCC.Genv.to_senv (LCC.Genv.globalenv xp)) start) b :=
  ⟨fun h => forward_simulation_same_safe_behavior (machine_forward translated library loaded) h (safe b h),
   backward_simulation_same_safe_behavior (machine_backward translated library loaded) safe⟩

end LCC.AArch64.MachineBackend
