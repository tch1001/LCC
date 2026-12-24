/-
  From Linear to machine words.

  The expanded program is run by the machine model of `LCC.AArch64.Machine`,
  from words in memory. The premises describe the surroundings: the start-up
  code has loaded the program (`Loaded`), and the library functions that it
  calls behave as their semantics says (`Faithful`). `compile` also links and
  loads, which leaves the second premise only; `closed_behavior` needs no
  library.
-/
import LCC.AArch64.Machine.Loader
import LCC.AArch64.ExpandedBackend

namespace LCC.AArch64.MachineBackend
open Smallstep Machine Target

variable [ExternalCalls] {a : Archi.AbiKind} {syms : Asmgen.Symbols} {N : Int} {p : Linear.program} {xp : Asm.Program}
  {zones : Zones} {img : Image} {lib : Library} {stub : ExternalFunction → List Word} {start : MState}

/-- `xp` is the expanded code of `p`, and the executions of `p` fit in `N`
    bytes of stack. -/
structure Compiled [Caller] (a : Archi.AbiKind) (syms : Asmgen.Symbols) (N : Int) (p : Linear.program) (xp : Asm.Program) : Prop where
  code : ExpandedBackend.compile a syms p = .ok xp
  aligned : N % 16 = 0
  nonneg : 0 ≤ N
  small : N ≤ POfs.max_unsigned
  fits : ExpandedBackend.FitsStack a syms N p

section Start
variable [Caller]

theorem Compiled.of_bounded (h : ExpandedBackend.compileBounded a syms N p = .ok xp) : Compiled a syms N p xp :=
  let ⟨code, aligned, nonneg, small, fits⟩ := ExpandedBackend.compileBounded_inv h
  ⟨code, aligned, nonneg, small, fits⟩

theorem machine_forward (translated : Compiled a syms N p xp)
    (library : Faithful a zones img lib N xp) (loaded : Loaded zones img lib N xp start) :
    ForwardSimulation (Linear.semantics (abi := ⟨a⟩) p)
      (Machine.semantics zones lib (LCC.Genv.to_senv (LCC.Genv.globalenv xp)) start) :=
  compose_forward_simulations
    (ExpandedBackend.compile_forward img.relocation translated.code translated.aligned translated.nonneg translated.small
      translated.fits)
    (Machine.machine_forward library loaded)

theorem machine_backward (translated : Compiled a syms N p xp)
    (library : Faithful a zones img lib N xp) (loaded : Loaded zones img lib N xp start) :
    BackwardSimulation (Linear.semantics (abi := ⟨a⟩) p)
      (Machine.semantics zones lib (LCC.Genv.to_senv (LCC.Genv.globalenv xp)) start) :=
  forward_to_backward_simulation _ _ (machine_forward translated library loaded)
    (Linear.semantics_receptive (abi := ⟨a⟩) p) (Machine.semantics_determinate library start)

/-- Every behavior of the words in memory improves a behavior of the Linear
    program. -/
theorem behavior_improves (translated : Compiled a syms N p xp)
    (library : Faithful a zones img lib N xp) (loaded : Loaded zones img lib N xp start)
    {b : ProgramBehavior} (target : ProgramBehaves (Machine.semantics zones lib (LCC.Genv.to_senv (LCC.Genv.globalenv xp)) start) b) :
    ∃ b', ProgramBehaves (Linear.semantics (abi := ⟨a⟩) p) b' ∧ LCC.behavior_improves b' b :=
  backward_simulation_behavior_improves (machine_backward translated library loaded) target

theorem same_behaviors (translated : Compiled a syms N p xp)
    (library : Faithful a zones img lib N xp) (loaded : Loaded zones img lib N xp start)
    (safe : ∀ b, ProgramBehaves (Linear.semantics (abi := ⟨a⟩) p) b → not_wrong b) (b : ProgramBehavior) :
    ProgramBehaves (Linear.semantics (abi := ⟨a⟩) p) b ↔
      ProgramBehaves (Machine.semantics zones lib (LCC.Genv.to_senv (LCC.Genv.globalenv xp)) start) b :=
  ⟨fun h => forward_simulation_same_safe_behavior (machine_forward translated library loaded) h (safe b h),
   backward_simulation_same_safe_behavior (machine_backward translated library loaded) safe⟩

end Start

/-! ## With the verified loader -/

/-- Compile for a stack of `N` bytes, and load at address `lo`, with the code
    `stub` for library functions. `check` asks for the static check that `N`
    bytes are enough. -/
def compile (a : Archi.AbiKind) (syms : Asmgen.Symbols) (N lo : Nat) (p : Linear.program)
    (stub : ExternalFunction → List Word := fun _ => []) (check : Bool := true) : Res (Asm.Program × Loading) :=
  if (N : Int) % 16 = 0 ∧ (N : Int) ≤ POfs.max_unsigned then
    if check = true → ExpandedBackend.bounded a N p = true then
      (ExpandedBackend.compile a syms p).bind fun xp =>
        match load xp syms.alignment lo N stub with
        | some r => .ok (xp, r)
        | none => .error (msg "AArch64: the program cannot be loaded")
    else .error (msg "AArch64: no static bound for the stack of this program")
  else .error (msg "AArch64: size of the stack")

theorem compile_parts {N lo : Nat} {r : Loading} {check : Bool} (h : compile a syms N lo p stub check = .ok (xp, r)) :
    ExpandedBackend.compile a syms p = .ok xp ∧ (N : Int) % 16 = 0 ∧ (N : Int) ≤ POfs.max_unsigned ∧
      (check = true → ExpandedBackend.bounded a N p = true) ∧ load xp syms.alignment lo N stub = some r := by
  unfold compile at h
  split at h <;> try contradiction
  rename_i ok
  split at h <;> try contradiction
  rename_i bounded
  cases code : ExpandedBackend.compile a syms p <;> rw [code] at h <;> simp only [Res.bind] at h <;> try contradiction
  split at h <;> cases h
  exact ⟨rfl, ok.1, ok.2, bounded, by assumption⟩

/-- Without the check of the stack, its size has no effect on code and data. -/
theorem compile_resize {N N' lo : Nat} {r : Loading} {check : Bool} (h : compile a syms N lo p stub check = .ok (xp, r))
    (al : N' % 16 = 0) (room : r.limit + N' < 2 ^ 64) : compile a syms N' lo p stub false = .ok (xp, r.resize N') := by
  obtain ⟨code, -, -, -, loads⟩ := compile_parts h
  have max : POfs.max_unsigned = 2 ^ 64 - 1 := by decide
  rw [compile, if_pos ⟨by omega, by omega⟩, if_pos (fun h => by cases h), code]
  simp only [Res.bind, load_resize loads al room]

theorem compile_inv [Caller] {N lo : Nat} {r : Loading} {check : Bool} (h : compile a syms N lo p stub check = .ok (xp, r))
    (fits : check = false → ExpandedBackend.FitsStack a syms N p) : Compiled a syms N p xp ∧ load xp syms.alignment lo N stub = some r := by
  obtain ⟨code, al, small, bounded, loads⟩ := compile_parts h
  refine ⟨?_, loads⟩
  cases check with
  | false => exact ⟨code, al, Int.natCast_nonneg _, small, fits rfl⟩
  | true => exact .of_bounded (by rw [ExpandedBackend.compileBounded, if_pos ⟨al, small, bounded rfl⟩]; exact code)

/-- The words that `compile` puts into memory behave as the Linear program,
    if the library does what the semantics of its functions says. -/
theorem compile_correct {N lo : Nat} {r : Loading} (h : compile a syms N lo p stub = .ok (xp, r)) (entries : lib.entry = r.entry)
    (library : Faithful a (r.zones N r.start.sp) r.image lib N xp) :
    BackwardSimulation (Linear.semantics (abi := ⟨a⟩) p)
      (Machine.semantics (r.zones N r.start.sp) lib (LCC.Genv.to_senv (LCC.Genv.globalenv xp)) r.start) := by
  obtain ⟨translated, loads⟩ := compile_inv h fun e => by cases e
  exact machine_backward translated library (load_loaded loads entries)

theorem compile_behavior {N lo : Nat} {r : Loading} (h : compile a syms N lo p stub = .ok (xp, r)) (entries : lib.entry = r.entry)
    (library : Faithful a (r.zones N r.start.sp) r.image lib N xp) {b : ProgramBehavior}
    (target : ProgramBehaves (Machine.semantics (r.zones N r.start.sp) lib (LCC.Genv.to_senv (LCC.Genv.globalenv xp)) r.start) b) :
    ∃ b', ProgramBehaves (Linear.semantics (abi := ⟨a⟩) p) b' ∧ LCC.behavior_improves b' b :=
  backward_simulation_behavior_improves (compile_correct h entries library) target

/-- Without library functions nothing is assumed of the surroundings, and
    `extra` holds by `plainBuiltins_ok` if the program contains no builtin that
    CompCert treats as unknown. -/
theorem closed_behavior {N lo : Nat} {r : Loading} (h : compile a syms N lo p stub = .ok (xp, r))
    (none : externals (LCC.Genv.globalenv xp) = []) (extra : KnowsExtra xp) {b : ProgramBehavior}
    (target : ProgramBehaves (Machine.semantics (r.zones N r.start.sp) (closed r) (LCC.Genv.to_senv (LCC.Genv.globalenv xp)) r.start) b) :
    ∃ b', ProgramBehaves (Linear.semantics (abi := ⟨a⟩) p) b' ∧ LCC.behavior_improves b' b :=
  compile_behavior h rfl (closed_faithful a _ _ _ none extra) target

end LCC.AArch64.MachineBackend
