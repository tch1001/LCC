/-
  Executables of programs that call `malloc` and `free`.

  `malloc` takes memory from an arena of `heapSize` bytes, which is a segment
  of the file, and `free` gives nothing back (`Machine.HeapCode`). In the
  semantics of CompCert `malloc` always succeeds. A process has less memory,
  so the theorem has two cases (`executable_heap`): each behavior of the
  process is one of the C program, up to undefined behavior, or the process
  has done the beginning of such a behavior and comes to an instruction of
  `malloc` that writes to address 0, as the arena is full (`HeapFull`). There
  it gets a signal and ends. A null pointer as the result, as the C standard
  has it, would be a behavior that CompCert's semantics does not have.

  As in `Executable`, the stack has a static bound, or it is a premise that
  the executions fit.
-/
import LCC.AArch64.SafeEnding
import LCC.AArch64.ExecutableUnits
import LCC.AArch64.Machine.HeapSemantics

namespace LCC.AArch64.Executable
open Smallstep Target Machine Follow

variable [abi : ABI] [CompilerOptions] [SimplExpr.FreshIdentOracle]
  [Selection.IfConversionHeuristic] [RTLgen.BranchPredictionOracle] [Inlining.InliningOracle]
  [Linearize.EnumerationOracle] [Allocation.RegallocOracle]

/-- `ofLinear` with an arena. -/
def ofLinearHeap (syms : Asmgen.Symbols) (N : Nat) (q : Linear.program) (check : Bool) : Res ByteArray :=
  (MachineBackend.compile abi.kind syms N Elf.codeStart q heapStub check).bind fun (xp, r) =>
    if onlyHeap xp then
      match Elf.write r true with
      | some f => .ok f
      | none => .error (msg "AArch64: the program has no executable file")
    else .error (msg "AArch64: undefined functions")

/-- An executable file of a C program that may call `malloc` and `free`. -/
def transf_c_heap (syms : Asmgen.Symbols) (N : Nat) (p : Csyntax.program) (check : Bool := true) : Res ByteArray :=
  (Compiler.lower syms p).bind (ofLinearHeap syms N · check)

omit [CompilerOptions] [SimplExpr.FreshIdentOracle] [Selection.IfConversionHeuristic] [RTLgen.BranchPredictionOracle]
  [Inlining.InliningOracle] [Linearize.EnumerationOracle] [Allocation.RegallocOracle] in
theorem ofLinearHeap_ok {syms : Asmgen.Symbols} {N : Nat} {q : Linear.program} {check : Bool} {f : ByteArray} :
    ofLinearHeap syms N q check = .ok f ↔ ∃ xp r, MachineBackend.compile abi.kind syms N Elf.codeStart q heapStub check = .ok (xp, r) ∧
      onlyHeap xp = true ∧ Elf.write r true = some f := by
  constructor
  · intro h
    obtain ⟨⟨xp, r⟩, compiled, h⟩ := bind_ok.mp h
    dsimp only at h
    split at h <;> try contradiction
    split at h <;> cases h
    exact ⟨xp, r, compiled, by assumption, by assumption⟩
  · rintro ⟨xp, r, compiled, only, written⟩
    refine bind_ok.mpr ⟨(xp, r), compiled, ?_⟩
    dsimp only
    rw [if_pos only, written]

attribute [local instance] SystemCalls.externalCalls Complements.strategyDecisions Elf.caller

variable {syms : Asmgen.Symbols} {N : Nat} {p : Csyntax.program} {q : Linear.program} {f : ByteArray} {check : Bool} {s : MState}

/-- The behavior `b` of a process from the state `s`, and `b'` of its program:
    `b` is `b'` up to undefined behavior, or the beginning of `b'` up to a call
    of `malloc` for which the arena has no room. -/
def UntilFull (zones : Zones) (symbols : Senv.T) (s : MState) (b b' : ProgramBehavior) : Prop :=
  behavior_improves b' b ∨ ∃ t u, b = .GoesWrong t ∧ behavior_prefix t b' ∧ (running zones symbols s).Star s t u ∧ HeapFull zones u

omit abi [CompilerOptions] [SimplExpr.FreshIdentOracle] [Selection.IfConversionHeuristic] [RTLgen.BranchPredictionOracle]
  [Inlining.InliningOracle] [Linearize.EnumerationOracle] [Allocation.RegallocOracle] in
/-- The program has no rights in the arena. -/
theorem written_clear {r : Loading} (written : Elf.write r true = some f) (started : Elf.Started f N s) :
    Clear (r.zones N s.sp) := by
  obtain ⟨-, -, -, mid, limit, -, stack, -⟩ := Elf.written_heap written started
  refine ⟨?_, ?_, ?_⟩
  · rintro x (⟨-, h⟩ | ⟨-, h⟩ | ⟨h, -⟩) ⟨h₁, h₂⟩ <;> omega
  · rintro x (⟨-, h⟩ | ⟨h, -⟩) ⟨h₁, h₂⟩ <;> omega
  · rintro x ⟨-, h⟩ ⟨h₁, h₂⟩
    omega

theorem linear_heap (source : ForwardSimulation (Cstrategy.semantics p) (Linear.semantics (abi := ⟨abi.kind⟩) q))
    (h : ofLinearHeap syms N q check = .ok f) (fits : check = false → ExpandedBackend.FitsStack abi.kind syms N q)
    (started : Elf.Started f N s) (symbols : Senv.T) {b : ProgramBehavior}
    (hb : ProgramBehaves (running (Elf.zones f N s.sp) symbols s) b) :
    ∃ b', ProgramBehaves (ending (Csem.semantics p)) b' ∧ UntilFull (Elf.zones f N s.sp) symbols s b b' := by
  obtain ⟨xp, r, compiled, only, written⟩ := ofLinearHeap_ok.mp h
  obtain ⟨translated, loads⟩ := MachineBackend.compile_inv compiled fits
  obtain ⟨s', first, sp, ne, ne', launch⟩ := Elf.started_launch written started
  obtain ⟨-, zero, null, mid, limit, data, stack, own⟩ := Elf.written_heap written started
  have loaded := load_launch (lib := closed r) loads rfl launch
  have hr := load_stub loads
  have clear := written_clear written started
  have memory := Elf.started_memory written started first
  rw [sp] at loaded
  rw [← memory] at zero
  have le : (r.zones N s.sp).withArena.Le (Elf.zones f N s.sp) := by
    have given := Elf.written_zones (size := N) written s.sp
    exact ⟨fun x h => h.elim (given.readable x) fun h => (own x h.1 h.2).1, fun x h => h.elim (given.writable x) fun h => (own x h.1 h.2).2,
      given.executable⟩
  -- the simulations
  have forward := compose_forward_simulations
    (heap_forward (abi := abi.kind) clear hr only loaded zero le) (process_before first (launch.link ▸ ne) (launch.link ▸ ne') _)
  have target := forward_to_backward_simulation _ _ forward counted_receptive (process_determinate _ _ _ _)
  rw [launch.link] at target
  have target := running_backward target fun _ _ => Elf.returned written started
  have above : BackwardSimulation (ending (Csem.semantics p)) (ending (counted abi.kind r.image.relocation N xp fun _ => True)) :=
    ending_backward (Compiler.c_backward p counted_determinate (compose_forward_simulations source (compose_forward_simulations
      (ExpandedBackend.compile_forward r.image.relocation translated.code translated.aligned translated.nonneg translated.small
        translated.fits) expanded_counted))) counted_exits
  obtain ⟨b₂, short, improves⟩ := backward_simulation_behavior_improves target (running_symbols hb)
  rcases counted_behaves short with enough | ⟨w₀, t, w, t', st', rfl, init, run, step, over⟩
  · obtain ⟨b₃, h₃, improves'⟩ := backward_simulation_behavior_improves above enough
    exact ⟨b₃, h₃, .inl (behavior_improves_trans improves' improves)⟩
  · -- the arena is full
    have begins := heap_initial loaded zero init.1
    rw [← init.2] at begins
    obtain ⟨s₁, run₁, matched⟩ := heap_star (abi := abi.kind) clear hr only (star_ending run) begins
    have low : ¬ (r.zones N s.sp).writable 0 := fun h => null ((Elf.written_zones written s.sp).writable _ h)
    obtain ⟨-, u, run₂, full⟩ := heap_full clear hr low matched step (Nat.not_lt.mp over)
    have quiet := ending_quiet run
    have go : (running (Elf.zones f N s.sp) symbols s).Star s t u := by
      refine running_star (.step first (star_trans _ (run₁.imp fun _ _ _ h => h.mono le) (plus_star _ (run₂.mono le).plus) rfl) ?_) quiet
      rw [E0_right]
      rfl
    have fault : HeapFull (Elf.zones f N s.sp) u := ⟨fun allowed => null (by
      have := allowed.safe _ full.next ⟨true, u.x 4 + 0, 8⟩ List.mem_cons_self 0 (show 0 < 8 by decide)
      rw [full.null] at this
      exact this), full.next, full.null⟩
    have faults : Faults (Elf.zones f N s.sp) u := .access fault.fault
    have behaves : StateBehaves (running (Elf.zones f N s.sp) symbols s) s b := by
      cases hb with
      | program_goes_initially_wrong no => exact absurd rfl (no s)
      | program_runs _ _ init hb => cases init; exact hb
    obtain rfl : b = .GoesWrong t := stuck_only (running_determinate _ _ _) go (fun _ _ step => faults.stuck step.1)
      (fun _ => faults.unfinished) behaves (beginning_kept improves ⟨.GoesWrong E0, by simp [behavior_app]⟩)
    obtain ⟨b₄, h₄⟩ := state_behaves_exists (L := ending (counted abi.kind r.image.relocation N xp fun _ => True)) w
    have long := state_behaves_app (ending (counted abi.kind r.image.relocation N xp fun _ => True))
      (run.imp fun _ _ _ h => ⟨⟨h.1.1, h.1.2.1, trivial⟩, h.2⟩) h₄
    obtain ⟨b₅, h₅, improves'⟩ := backward_simulation_behavior_improves above
      (.program_runs (L := ending (counted abi.kind r.image.relocation N xp fun _ => True)) w₀ _ init long)
    refine ⟨b₅, h₅, ?_⟩
    rcases beginning improves' ⟨b₄, rfl⟩ with begins | ⟨t', u', rfl, e⟩
    · exact .inr ⟨t, u, rfl, begins, go, fault⟩
    · exact .inl (.inr ⟨t', rfl, .GoesWrong u', by rw [e]; rfl⟩)

/-- **Programs that call `malloc` and `free`.** Each behavior of the process is
    a behavior of the C program, up to undefined behavior of the program, or
    its beginning, up to a call of `malloc` for which the arena has no room.
    There the process faults. -/
theorem executable_heap (h : transf_c_heap syms N p check = .ok f)
    (fits : check = false → MachineCompiler.FitsStack syms N p) (started : Elf.Started f N s) (symbols : Senv.T) {b : ProgramBehavior}
    (hb : ProgramBehaves (running (Elf.zones f N s.sp) symbols s) b) :
    ∃ b', ProgramBehaves (ending (Csem.semantics p)) b' ∧ UntilFull (Elf.zones f N s.sp) symbols s b b' :=
  let ⟨q, lowered, h⟩ := bind_ok.mp h
  linear_heap ((Compiler.lower_sound syms).forward lowered) h (fun e => fits e q lowered) started symbols hb

/-- If the program has no undefined behavior, the process does what the
    program does, or the beginning of it until the arena is full. -/
theorem heap_defined (h : transf_c_heap syms N p check = .ok f)
    (fits : check = false → MachineCompiler.FitsStack syms N p) (started : Elf.Started f N s)
    (safe : Complements.Satisfies (Csem.semantics p) not_wrong) (symbols : Senv.T) {b : ProgramBehavior}
    (hb : ProgramBehaves (running (Elf.zones f N s.sp) symbols s) b) :
    ProgramBehaves (ending (Csem.semantics p)) b ∨ ∃ b' t u, ProgramBehaves (ending (Csem.semantics p)) b' ∧ behavior_prefix t b' ∧
      b = .GoesWrong t ∧ (running (Elf.zones f N s.sp) symbols s).Star s t u ∧ HeapFull (Elf.zones f N s.sp) u := by
  obtain ⟨b', source, (rfl | ⟨t, rfl, -⟩) | ⟨t, u, e, begins, run, full⟩⟩ := executable_heap h fits started symbols hb
  · exact .inl source
  · exact (csem_safe safe _ source).elim
  · exact .inr ⟨b', t, u, source, begins, e, run, full⟩

/-! ## Several units -/

/-- `write` with an arena. -/
def writeHeap (align : Ident → Nat) (N : Nat) (xp : Asm.Program) : Res ByteArray :=
  if (N : Int) % 16 = 0 ∧ (N : Int) ≤ POfs.max_unsigned then
    match load xp align Elf.codeStart N heapStub with
    | some r =>
      if onlyHeap xp then
        match Elf.write r true with
        | some f => .ok f
        | none => .error (msg "AArch64: the program has no executable file")
      else .error (msg "AArch64: undefined functions")
    | none => .error (msg "AArch64: the program cannot be loaded")
  else .error (msg "AArch64: size of the stack")

/-- `transf_c_units` for units that may call `malloc` and `free`. -/
def transf_c_units_heap (syms : Asmgen.Symbols) (N : Nat) (ps : NList Csyntax.program) (check : Bool := true) : Res ByteArray :=
  (compileUnits (ExpandedCompiler.compile syms) ps).bind fun ts =>
    if check = true → unitsBounded syms N ps = true then (ExpandedCompiler.link ts).bind (writeHeap syms.alignment N)
    else .error (msg "AArch64: no static bound for the stack of this program")

variable {ps : NList Csyntax.program}

/-- **The same for units that are compiled one by one.** -/
theorem units_heap (h : transf_c_units_heap syms N ps check = .ok f) (linked : link_list ps = some p)
    (fits : check = false → UnitsFit syms N ps) (started : Elf.Started f N s) (symbols : Senv.T) {b : ProgramBehavior}
    (hb : ProgramBehaves (running (Elf.zones f N s.sp) symbols s) b) :
    ∃ b', ProgramBehaves (ending (Csem.semantics p)) b' ∧ UntilFull (Elf.zones f N s.sp) symbols s b b' := by
  obtain ⟨ts, units, h⟩ := bind_ok.mp h
  split at h
  case isFalse => cases h
  rename_i bounded
  obtain ⟨xp, linked', h⟩ := bind_ok.mp h
  obtain ⟨q, xp', lowered, lt, compiled, sim⟩ := ExpandedCompiler.units_link p units linked
  cases (ExpandedCompiler.link_ok.mp linked').symm.trans lt
  simp only [unitsBounded, lowered] at bounded
  unfold writeHeap at h
  split at h
  case isFalse => cases h
  rename_i size
  split at h
  case h_2 => cases h
  rename_i r loads
  split at h
  case isFalse => cases h
  rename_i only
  split at h <;> cases h
  rename_i written
  have h : ofLinearHeap syms N q check = .ok f := by
    refine ofLinearHeap_ok.mpr ⟨xp, r, ?_, only, written⟩
    rw [MachineBackend.compile, if_pos size, if_pos bounded, compiled]
    simp only [Res.bind, loads]
  exact linear_heap sim h (fun e => fits e q lowered) started symbols hb

end LCC.AArch64.Executable
