/-
  The verified compiler from CompCert C to machine words: `Compiler` in front
  of `MachineBackend`. A successful compilation gives the first state of an
  A64 machine, with code, constants, data and stack in its memory. The same
  holds for units that are compiled one by one, linked and then loaded.
-/
import LCC.AArch64.Complements
import LCC.AArch64.MachineBackend
import LCC.AArch64.Machine.Stubs

namespace LCC.AArch64.MachineCompiler
open Smallstep Target Machine

variable [abi : ABI] [CompilerOptions] [SimplExpr.FreshIdentOracle]
  [Selection.IfConversionHeuristic] [RTLgen.BranchPredictionOracle] [Inlining.InliningOracle]
  [Linearize.EnumerationOracle] [Allocation.RegallocOracle]

section Program

/-- Compile for a stack of `N` bytes, and load at address `lo`, with the code
    `stub` for library functions. `check` asks for the static check that `N`
    bytes are enough, which recursive programs do not pass. -/
def transf_c_program (syms : Asmgen.Symbols) (N lo : Nat) (p : Csyntax.program)
    (stub : ExternalFunction → List Word := fun _ => []) (check : Bool := true) : Res (Asm.Program × Loading) :=
  (Compiler.lower syms p).bind (MachineBackend.compile abi.kind syms N lo · stub check)

/-- No execution of the program needs more than `N` bytes of stack, of which
    `Expanded.libraryStack` are left to library functions. -/
def FitsStack [Caller] [ExternalCalls] (syms : Asmgen.Symbols) (N : Int) (p : Csyntax.program) : Prop :=
  ∀ q, Compiler.lower syms p = .ok q → ExpandedBackend.FitsStack abi.kind syms N q

theorem compiled [Caller] [ExternalCalls] {syms : Asmgen.Symbols} {N lo : Nat} {r : Loading} {p : Csyntax.program} {xp : Asm.Program}
    {stub : ExternalFunction → List Word} {check : Bool} (h : transf_c_program syms N lo p stub check = .ok (xp, r))
    (fits : check = false → FitsStack syms N p) :
    ∃ q, Compiler.lower syms p = .ok q ∧ MachineBackend.Compiled abi.kind syms N q xp ∧ load xp syms.alignment lo N stub = some r :=
  let ⟨q, lowered, h⟩ := bind_ok.mp h
  ⟨q, lowered, MachineBackend.compile_inv h fun e => fits e q lowered⟩

variable [ExternalCalls] {syms : Asmgen.Symbols} {N lo : Nat} {lib : Library} {r : Loading}
  {stub : ExternalFunction → List Word}
  (p : Csyntax.program) (xp : Asm.Program) [Cstrategy.StrategyDecisions (Csem.globalenv p)]

/-- Every behavior of the words in memory is one that the C semantics allows,
    up to undefined behavior of the source, from every state in which the
    program may be launched. What is assumed is that library functions do what
    the semantics of external functions says. -/
theorem launch_correct [Caller] {s : MState} (h : transf_c_program syms N lo p stub = .ok (xp, r)) (entries : lib.entry = r.entry)
    (library : Faithful abi.kind (r.zones N s.sp) r.image lib N xp) (launch : Launch r N s) :
    BackwardSimulation (Csem.semantics p)
      (Machine.semantics (r.zones N s.sp) lib (LCC.Genv.to_senv (LCC.Genv.globalenv xp)) s) := by
  obtain ⟨q, lowered, translated, loads⟩ := compiled h fun e => by cases e
  exact Compiler.c_backward p (Machine.semantics_determinate library s)
    (compose_forward_simulations ((Compiler.lower_sound syms).forward lowered)
      (MachineBackend.machine_forward translated library (load_launch loads entries launch)))

/-- The same for the state that the loader computes. -/
theorem transf_c_program_correct (h : transf_c_program syms N lo p stub = .ok (xp, r)) (entries : lib.entry = r.entry)
    (library : Faithful abi.kind (r.zones N r.start.sp) r.image lib N xp) :
    BackwardSimulation (Csem.semantics p)
      (Machine.semantics (r.zones N r.start.sp) lib (LCC.Genv.to_senv (LCC.Genv.globalenv xp)) r.start) :=
  launch_correct p xp h entries library (load_start (compiled h fun e => by cases e).choose_spec.2.2)

theorem behavior_improves (h : transf_c_program syms N lo p stub = .ok (xp, r)) (entries : lib.entry = r.entry)
    (library : Faithful abi.kind (r.zones N r.start.sp) r.image lib N xp) {b : ProgramBehavior}
    (target : ProgramBehaves (Machine.semantics (r.zones N r.start.sp) lib (LCC.Genv.to_senv (LCC.Genv.globalenv xp)) r.start) b) :
    ∃ b', ProgramBehaves (Csem.semantics p) b' ∧ LCC.behavior_improves b' b :=
  backward_simulation_behavior_improves (transf_c_program_correct p xp h entries library) target

/-- A program without external functions: nothing is assumed of a library.
    See `plainBuiltins_ok` for `extra`. -/
theorem closed_correct (h : transf_c_program syms N lo p stub = .ok (xp, r)) (none : externals (LCC.Genv.globalenv xp) = [])
    (extra : KnowsExtra xp) :
    BackwardSimulation (Csem.semantics p)
      (Machine.semantics (r.zones N r.start.sp) (closed r) (LCC.Genv.to_senv (LCC.Genv.globalenv xp)) r.start) :=
  transf_c_program_correct p xp h rfl (closed_faithful abi.kind _ _ _ none extra)

/-! ## Separate compilation -/

/-- Compile units one by one, link the assembly, check the stack bound, and
    load at address `lo`. -/
def transf_c_units (syms : Asmgen.Symbols) (N lo : Nat) (ps : NList Csyntax.program) : Res (Asm.Program × Loading) :=
  (ExpandedCompiler.transf_c_units syms N ps).bind fun xp =>
    match load xp syms.alignment lo N with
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
    (library : Faithful abi.kind (r.zones N r.start.sp) r.image lib N xp) :
    BackwardSimulation (Csem.semantics p)
      (Machine.semantics (r.zones N r.start.sp) lib (LCC.Genv.to_senv (LCC.Genv.globalenv xp)) r.start) := by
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
theorem refines (h : transf_c_program syms N lo p stub = .ok (xp, r)) (entries : lib.entry = r.entry)
    (library : Faithful abi.kind (r.zones N r.start.sp) r.image lib N xp) :
    Complements.Refines (Csem.semantics p)
      (Machine.semantics (r.zones N r.start.sp) lib (LCC.Genv.to_senv (LCC.Genv.globalenv xp)) r.start) :=
  .of_backward (transf_c_program_correct p xp h entries library)

omit [Cstrategy.StrategyDecisions (Csem.globalenv p)] in
theorem closed_refines (h : transf_c_program syms N lo p stub = .ok (xp, r)) (none : externals (LCC.Genv.globalenv xp) = [])
    (extra : KnowsExtra xp) :
    Complements.Refines (Csem.semantics p)
      (Machine.semantics (r.zones N r.start.sp) (closed r) (LCC.Genv.to_senv (LCC.Genv.globalenv xp)) r.start) :=
  .of_backward (closed_correct p xp h none extra)

end Program

/-! ## System calls -/

attribute [local instance] SystemCalls.externalCalls Complements.strategyDecisions

/-- A program whose external functions are system calls in the sense of
    `SystemCalls`: nothing is assumed. -/
theorem calls_refines [Caller] {syms : Asmgen.Symbols} {N lo : Nat} {r : Loading} {stub : ExternalFunction → List Word} {p : Csyntax.program} {xp : Asm.Program}
    (h : transf_c_program syms N lo p stub = .ok (xp, r)) (only : onlyCalls xp = true) {s : MState} (launch : Launch r N s) :
    Complements.Refines (Csem.semantics p)
      (Machine.semantics (r.zones N s.sp) (systemCalls r) (LCC.Genv.to_senv (LCC.Genv.globalenv xp)) s) :=
  .of_backward (launch_correct p xp h rfl (systemCalls_faithful r abi.kind _ _ _ only) launch)

/-- With the code of `Machine.Stubs` the program is a complete process: every
    instruction that runs is a word in its memory, and what is trusted is the
    description of the kernel. Its accesses are within the rights that it needs
    (`Loading.zones`), of which the process may have more. `P` is this process,
    or one that comes to the start of the program. The passes in front of
    Stacking are given by their simulation. -/
theorem linear_then [Caller] {syms : Asmgen.Symbols} {N lo : Nat} {r : Loading} {p : Csyntax.program} {q : Linear.program}
    {xp : Asm.Program} {check : Bool} (source : ForwardSimulation (Cstrategy.semantics p) (Linear.semantics (abi := ⟨abi.kind⟩) q))
    (h : MachineBackend.compile abi.kind syms N lo q Machine.stub check = .ok (xp, r))
    (fits : check = false → ExpandedBackend.FitsStack abi.kind syms N q) (only : onlyStubs xp = true) {s : MState} (launch : Launch r N s)
    {zones : Zones} (le : (r.zones N s.sp).Le zones) {P : Semantics} (det : Determinate P)
    (start : ForwardSimulation (process zones (LCC.Genv.to_senv (LCC.Genv.globalenv xp)) s Caller.address) P) :
    BackwardSimulation (Csem.semantics p) P := by
  obtain ⟨translated, loads⟩ := MachineBackend.compile_inv h fits
  have library := stubs_faithful (load_stub loads) abi.kind (r.zones N s.sp) N only
  have forward := process_forward r (LCC.Genv.to_senv (LCC.Genv.globalenv xp)) s le launch.outside
  rw [← launch.link] at start
  exact Compiler.c_backward p det
    (compose_forward_simulations source
      (compose_forward_simulations (MachineBackend.machine_forward translated library (load_launch loads rfl launch))
        (compose_forward_simulations forward start)))

theorem process_then [Caller] {syms : Asmgen.Symbols} {N lo : Nat} {r : Loading} {p : Csyntax.program} {xp : Asm.Program}
    {check : Bool} (h : transf_c_program syms N lo p Machine.stub check = .ok (xp, r))
    (fits : check = false → FitsStack syms N p) (only : onlyStubs xp = true) {s : MState} (launch : Launch r N s)
    {zones : Zones} (le : (r.zones N s.sp).Le zones) {P : Semantics} (det : Determinate P)
    (start : ForwardSimulation (process zones (LCC.Genv.to_senv (LCC.Genv.globalenv xp)) s Caller.address) P) :
    BackwardSimulation (Csem.semantics p) P :=
  let ⟨q, lowered, h⟩ := bind_ok.mp h
  linear_then ((Compiler.lower_sound syms).forward lowered) h (fun e => fits e q lowered) only launch le det start

theorem process_correct [Caller] {syms : Asmgen.Symbols} {N lo : Nat} {r : Loading} {p : Csyntax.program} {xp : Asm.Program}
    {check : Bool} (h : transf_c_program syms N lo p Machine.stub check = .ok (xp, r))
    (fits : check = false → FitsStack syms N p) (only : onlyStubs xp = true) {s : MState} (launch : Launch r N s)
    {zones : Zones} (le : (r.zones N s.sp).Le zones) :
    BackwardSimulation (Csem.semantics p)
      (process zones (LCC.Genv.to_senv (LCC.Genv.globalenv xp)) s Caller.address) :=
  process_then h fits only launch le (process_determinate zones _ s _)
    (forward_simulation_step (fun _ => rfl) (· = ·) (fun s h => ⟨s, h, rfl⟩) (fun _ _ _ e h => e ▸ h) fun _ _ s' h _ e => ⟨s', e ▸ h, rfl⟩)

end LCC.AArch64.MachineCompiler
