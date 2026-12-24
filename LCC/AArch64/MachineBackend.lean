/-
  From Linear to machine words.

  The expanded program is run by the machine model of `LCC.AArch64.Machine`,
  from words in memory. The premises describe the surroundings: the start-up
  code has loaded the program (`Loaded`), and the library functions that it
  calls behave as their semantics says (`Faithful`). `compile` also links and
  loads, which leaves the second premise only; `closed_behavior` needs none.
-/
import LCC.AArch64.Machine.Loader
import LCC.AArch64.ExpandedBackend

namespace LCC.AArch64.MachineBackend
open Smallstep Machine

variable [ExternalCalls] {a : Archi.AbiKind} {syms : Asmgen.Symbols} {N : Int} {p : Linear.program} {xp : Asm.Program}
  {fixed : Address → Prop} {img : Image} {lib : Library} {stub : ExternalFunction → List Word} {start : MState}

theorem machine_forward (translated : ExpandedBackend.compileBounded a syms N p = .ok xp)
    (library : Faithful a fixed img lib N xp) (loaded : Loaded fixed img lib N xp start) :
    ForwardSimulation (Linear.semantics (abi := ⟨a⟩) p)
      (Machine.semantics lib (LCC.Genv.to_senv (LCC.Genv.globalenv xp)) start) :=
  compose_forward_simulations (ExpandedBackend.bounded_forward img.relocation translated)
    (Machine.machine_forward library loaded)

theorem machine_backward (translated : ExpandedBackend.compileBounded a syms N p = .ok xp)
    (library : Faithful a fixed img lib N xp) (loaded : Loaded fixed img lib N xp start) :
    BackwardSimulation (Linear.semantics (abi := ⟨a⟩) p)
      (Machine.semantics lib (LCC.Genv.to_senv (LCC.Genv.globalenv xp)) start) :=
  forward_to_backward_simulation _ _ (machine_forward translated library loaded)
    (Linear.semantics_receptive (abi := ⟨a⟩) p) (Machine.semantics_determinate library start)

/-- Every behavior of the words in memory improves a behavior of the Linear
    program. -/
theorem behavior_improves (translated : ExpandedBackend.compileBounded a syms N p = .ok xp)
    (library : Faithful a fixed img lib N xp) (loaded : Loaded fixed img lib N xp start)
    {b : ProgramBehavior} (target : ProgramBehaves (Machine.semantics lib (LCC.Genv.to_senv (LCC.Genv.globalenv xp)) start) b) :
    ∃ b', ProgramBehaves (Linear.semantics (abi := ⟨a⟩) p) b' ∧ LCC.behavior_improves b' b :=
  backward_simulation_behavior_improves (machine_backward translated library loaded) target

theorem same_behaviors (translated : ExpandedBackend.compileBounded a syms N p = .ok xp)
    (library : Faithful a fixed img lib N xp) (loaded : Loaded fixed img lib N xp start)
    (safe : ∀ b, ProgramBehaves (Linear.semantics (abi := ⟨a⟩) p) b → not_wrong b) (b : ProgramBehavior) :
    ProgramBehaves (Linear.semantics (abi := ⟨a⟩) p) b ↔
      ProgramBehaves (Machine.semantics lib (LCC.Genv.to_senv (LCC.Genv.globalenv xp)) start) b :=
  ⟨fun h => forward_simulation_same_safe_behavior (machine_forward translated library loaded) h (safe b h),
   backward_simulation_same_safe_behavior (machine_backward translated library loaded) safe⟩

/-! ## With the verified loader -/

/-- Compile for a stack of `N` bytes, and load at address `lo`, with the code
    `stub` for library functions. -/
def compile (a : Archi.AbiKind) (syms : Asmgen.Symbols) (N lo : Nat) (p : Linear.program)
    (stub : ExternalFunction → List Word := fun _ => []) : Res (Asm.Program × Loading) := do
  let xp ← ExpandedBackend.compileBounded a syms N p
  match load xp lo N stub with
  | some r => .ok (xp, r)
  | none => .error (msg "AArch64: the program cannot be loaded")

theorem compile_inv {N lo : Nat} {r : Loading} (h : compile a syms N lo p stub = .ok (xp, r)) :
    ExpandedBackend.compileBounded a syms N p = .ok xp ∧ load xp lo N stub = some r := by
  simp only [compile, Res.bind_def] at h
  cases hc : ExpandedBackend.compileBounded a syms N p <;> simp only [hc, Res.bind] at h
  · split at h
    · cases h; exact ⟨rfl, by assumption⟩
    · contradiction
  · contradiction

/-- The words that `compile` puts into memory behave as the Linear program,
    if the library does what the semantics of its functions says. -/
theorem compile_correct {N lo : Nat} {r : Loading} (h : compile a syms N lo p stub = .ok (xp, r)) (entries : lib.entry = r.entry)
    (library : Faithful a (Reserved r.lo r.mid) r.image lib N xp) :
    BackwardSimulation (Linear.semantics (abi := ⟨a⟩) p)
      (Machine.semantics lib (LCC.Genv.to_senv (LCC.Genv.globalenv xp)) r.start) := by
  obtain ⟨translated, loads⟩ := compile_inv h
  exact machine_backward translated library (load_loaded loads entries)

theorem compile_behavior {N lo : Nat} {r : Loading} (h : compile a syms N lo p stub = .ok (xp, r)) (entries : lib.entry = r.entry)
    (library : Faithful a (Reserved r.lo r.mid) r.image lib N xp) {b : ProgramBehavior}
    (target : ProgramBehaves (Machine.semantics lib (LCC.Genv.to_senv (LCC.Genv.globalenv xp)) r.start) b) :
    ∃ b', ProgramBehaves (Linear.semantics (abi := ⟨a⟩) p) b' ∧ LCC.behavior_improves b' b :=
  backward_simulation_behavior_improves (compile_correct h entries library) target

/-- Without library functions nothing is assumed of the surroundings. -/
theorem closed_behavior {N lo : Nat} {r : Loading} (h : compile a syms N lo p stub = .ok (xp, r))
    (none : externals (LCC.Genv.globalenv xp) = []) {b : ProgramBehavior}
    (target : ProgramBehaves (Machine.semantics (closed r) (LCC.Genv.to_senv (LCC.Genv.globalenv xp)) r.start) b) :
    ∃ b', ProgramBehaves (Linear.semantics (abi := ⟨a⟩) p) b' ∧ LCC.behavior_improves b' b :=
  compile_behavior h rfl (closed_faithful a _ _ _ none) target

end LCC.AArch64.MachineBackend
