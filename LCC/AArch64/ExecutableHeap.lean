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
import LCC.AArch64.HeapProcess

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
  Cut zones symbols s (HeapFull zones) b b'

theorem linear_heap (source : ForwardSimulation (Cstrategy.semantics p) (Linear.semantics (abi := ⟨abi.kind⟩) q))
    (h : ofLinearHeap syms N q check = .ok f) (fits : check = false → ExpandedBackend.FitsStack abi.kind syms N q)
    (started : Elf.Started f N s) (symbols : Senv.T) {b : ProgramBehavior}
    (hb : ProgramBehaves (running (Elf.zones f N s.sp) symbols s) b) :
    ∃ b', ProgramBehaves (ending (Csem.semantics p)) b' ∧ UntilFull (Elf.zones f N s.sp) symbols s b b' := by
  obtain ⟨xp, r, compiled, only, written⟩ := ofLinearHeap_ok.mp h
  obtain ⟨translated, loads⟩ := MachineBackend.compile_inv compiled fits
  have above : BackwardSimulation (ending (Csem.semantics p)) (ending (counted abi.kind r.image.relocation N xp fun _ => True)) :=
    ending_backward (Compiler.c_backward p counted_determinate (compose_forward_simulations source (compose_forward_simulations
      (ExpandedBackend.compile_forward r.image.relocation translated.code translated.aligned translated.nonneg translated.small
        translated.fits) expanded_counted))) counted_exits
  obtain ⟨b₁, h₁, cut⟩ := heap_counted (a := abi.kind) written started (Nat.le_refl N) loads only hb
  obtain ⟨b₂, h₂, improves⟩ := backward_simulation_behavior_improves above h₁
  exact ⟨b₂, h₂, (cut.imp fun _ bad => bad.resolve_left fun over => over.2 over.1).improves improves⟩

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

/-- The file is that of a Linear program with the behaviors of the linked C
    program. -/
theorem units_linear_heap (h : transf_c_units_heap syms N ps check = .ok f) (linked : link_list ps = some p) :
    ∃ q, ExpandedCompiler.linkLinear syms ps = .ok q ∧ ofLinearHeap syms N q check = .ok f ∧
      ForwardSimulation (Cstrategy.semantics p) (Linear.semantics (abi := ⟨abi.kind⟩) q) := by
  obtain ⟨ts, units, h⟩ := bind_ok.mp h
  split at h
  case isFalse => cases h
  rename_i bounded
  obtain ⟨xp, linked', h⟩ := bind_ok.mp h
  obtain ⟨q, xp', lowered, lt, compiled, sim⟩ := ExpandedCompiler.units_link p units linked
  cases (ExpandedCompiler.link_ok.mp linked').symm.trans lt
  refine ⟨q, lowered, ?_, sim⟩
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
  refine ofLinearHeap_ok.mpr ⟨xp, r, ?_, only, written⟩
  rw [MachineBackend.compile, if_pos size, if_pos bounded, compiled]
  simp only [Res.bind, loads]

/-- **The same for units that are compiled one by one.** -/
theorem units_heap (h : transf_c_units_heap syms N ps check = .ok f) (linked : link_list ps = some p)
    (fits : check = false → UnitsFit syms N ps) (started : Elf.Started f N s) (symbols : Senv.T) {b : ProgramBehavior}
    (hb : ProgramBehaves (running (Elf.zones f N s.sp) symbols s) b) :
    ∃ b', ProgramBehaves (ending (Csem.semantics p)) b' ∧ UntilFull (Elf.zones f N s.sp) symbols s b b' :=
  let ⟨q, lowered, h, source⟩ := units_linear_heap h linked
  linear_heap source h (fun e => fits e q lowered) started symbols hb

end LCC.AArch64.Executable
