/-
  From CompCert C to an executable file for Linux on AArch64.

  `transf_c_executable` compiles, expands, encodes, links and writes a static
  ELF file. No assembler, linker or C library is involved. The theorem is
  about the process that Linux creates from this file, whose instructions are
  words in memory, and whose accesses are checked against the rights that the
  file asks for. What remains trusted is the description of the processor
  (`Machine.exec`), of the kernel (`Machine.Kernel`, `Elf.Started`) and of the
  three functions `putchar`, `getchar` and `exit` (`SystemCalls`).

  A program ends with `exit`, or with the return of `main` (`Machine.ending`).
-/
import LCC.AArch64.MachineCompiler
import LCC.AArch64.Machine.Elf
import LCC.AArch64.Machine.Behaviors

namespace LCC.AArch64.Executable
open Smallstep Target Machine

/-! ## The compiler -/

variable [abi : ABI] [CompilerOptions] [SimplExpr.FreshIdentOracle]
  [Selection.IfConversionHeuristic] [RTLgen.BranchPredictionOracle] [Inlining.InliningOracle]
  [Linearize.EnumerationOracle] [Allocation.RegallocOracle]

/-- An executable file of a Linear program, for `N` bytes of stack. `check`
    asks for a static bound of the stack. -/
def ofLinear (syms : Asmgen.Symbols) (N : Nat) (q : Linear.program) (check : Bool) : Res ByteArray :=
  (MachineBackend.compile abi.kind syms N Elf.codeStart q Machine.stub check).bind fun (xp, r) =>
    if onlyStubs xp then
      match Elf.write r with
      | some f => .ok f
      | none => .error (msg "AArch64: the program has no executable file")
    else .error (msg "AArch64: undefined functions")

/-- An executable file of a C program. -/
def transf_c_executable (syms : Asmgen.Symbols) (N : Nat) (p : Csyntax.program) (check : Bool := true) : Res ByteArray :=
  (Compiler.lower syms p).bind (ofLinear syms N · check)

omit [CompilerOptions] [SimplExpr.FreshIdentOracle] [Selection.IfConversionHeuristic] [RTLgen.BranchPredictionOracle]
  [Inlining.InliningOracle] [Linearize.EnumerationOracle] [Allocation.RegallocOracle] in
theorem ofLinear_ok {syms : Asmgen.Symbols} {N : Nat} {q : Linear.program} {check : Bool} {f : ByteArray} :
    ofLinear syms N q check = .ok f ↔ ∃ xp r, MachineBackend.compile abi.kind syms N Elf.codeStart q Machine.stub check = .ok (xp, r) ∧
      onlyStubs xp = true ∧ Elf.write r = some f := by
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

variable {syms : Asmgen.Symbols} {N : Nat} {p : Csyntax.program} {q : Linear.program} {f : ByteArray} {check : Bool} {s s' : MState}

/-! ## The passes in front of Stacking as a premise -/

/-- The process up to the return of `main`: its behaviors are behaviors of the
    C program, up to undefined behavior of the program. If the stack of the
    program has no static bound, the premise is that its executions fit. -/
theorem linear_main (source : ForwardSimulation (Cstrategy.semantics p) (Linear.semantics (abi := ⟨abi.kind⟩) q))
    (h : ofLinear syms N q check = .ok f) (fits : check = false → ExpandedBackend.FitsStack abi.kind syms N q)
    (started : Elf.Started f N s) :
    ∃ symbols, BackwardSimulation (Csem.semantics p) (process (Elf.zones f N s.sp) symbols s Caller.address) := by
  obtain ⟨xp, r, compiled, only, written⟩ := ofLinear_ok.mp h
  obtain ⟨s', step, sp, ne, ne', launch⟩ := Elf.started_launch written started
  exact ⟨_, MachineCompiler.linear_then source compiled fits only launch (sp ▸ Elf.written_zones written _)
    (process_determinate _ _ s _) (process_before step ne ne' _)⟩

theorem linear_correct (source : ForwardSimulation (Cstrategy.semantics p) (Linear.semantics (abi := ⟨abi.kind⟩) q))
    (h : ofLinear syms N q check = .ok f) (fits : check = false → ExpandedBackend.FitsStack abi.kind syms N q)
    (started : Elf.Started f N s) :
    ∃ symbols, BackwardSimulation (ending (Csem.semantics p)) (running (Elf.zones f N s.sp) symbols s) := by
  obtain ⟨symbols, sim⟩ := linear_main source h fits started
  obtain ⟨xp, r, -, -, written⟩ := ofLinear_ok.mp h
  exact ⟨symbols, running_backward sim fun _ _ => Elf.returned written started⟩

/-! ## The file and the C program -/

theorem executable_main (h : transf_c_executable syms N p check = .ok f)
    (fits : check = false → MachineCompiler.FitsStack syms N p) (started : Elf.Started f N s) :
    ∃ symbols, BackwardSimulation (Csem.semantics p) (process (Elf.zones f N s.sp) symbols s Caller.address) :=
  let ⟨q, lowered, h⟩ := bind_ok.mp h
  linear_main ((Compiler.lower_sound syms).forward lowered) h (fun e => fits e q lowered) started

/-- **The file and the C program.** The behaviors of the process that Linux
    creates from the file are behaviors of the program, up to undefined
    behavior of the program. The program ends when it calls `exit`, or when
    `main` returns, and the status is one byte. -/
theorem executable_correct (h : transf_c_executable syms N p check = .ok f)
    (fits : check = false → MachineCompiler.FitsStack syms N p) (started : Elf.Started f N s) :
    ∃ symbols, BackwardSimulation (ending (Csem.semantics p)) (running (Elf.zones f N s.sp) symbols s) :=
  let ⟨q, lowered, h⟩ := bind_ok.mp h
  linear_correct ((Compiler.lower_sound syms).forward lowered) h (fun e => fits e q lowered) started

theorem executable_refines (h : transf_c_executable syms N p check = .ok f)
    (fits : check = false → MachineCompiler.FitsStack syms N p) (started : Elf.Started f N s) :
    ∃ symbols, Complements.Refines (ending (Csem.semantics p)) (running (Elf.zones f N s.sp) symbols s) :=
  let ⟨symbols, sim⟩ := executable_correct h fits started
  ⟨symbols, .of_backward sim⟩

omit abi [CompilerOptions] [SimplExpr.FreshIdentOracle] [Selection.IfConversionHeuristic] [RTLgen.BranchPredictionOracle]
  [Inlining.InliningOracle] [Linearize.EnumerationOracle] [Allocation.RegallocOracle] in
/-- What a process has done so far is the beginning of an execution of the
    program, or that execution has gone wrong before. -/
theorem refines_run {L : Semantics} {zones : Zones} {symbols : Senv.T} (refines : Complements.Refines L (running zones symbols s))
    {t : Trace} (run : (running zones symbols s).Star s t s') :
    ∃ beh, ProgramBehaves L beh ∧ (behavior_prefix t beh ∨ ∃ t' u, beh = .GoesWrong t' ∧ t = t' ++ u) := by
  obtain ⟨b, hb⟩ := state_behaves_exists (L := running zones symbols s) s'
  obtain ⟨beh, source, improves⟩ := refines.preservation _ (.program_runs (L := running zones symbols s) s _ rfl
    (state_behaves_app (running zones symbols s) run hb))
  refine ⟨beh, source, ?_⟩
  rcases improves with rfl | ⟨t', wrong, b', same⟩
  · exact .inl ⟨b, rfl⟩
  · rcases prefixes same with ⟨u, e⟩ | ⟨u, e⟩
    · exact .inr ⟨t', u, wrong, e⟩
    · exact .inl ⟨.GoesWrong u, by rw [wrong, e]; rfl⟩

omit abi [CompilerOptions] [SimplExpr.FreshIdentOracle] [Selection.IfConversionHeuristic] [RTLgen.BranchPredictionOracle]
  [Inlining.InliningOracle] [Linearize.EnumerationOracle] [Allocation.RegallocOracle] in
/-- The process of a program without undefined behavior always has a next step
    until it calls `exit_group`. -/
theorem refines_safe {L : Semantics} {zones : Zones} {symbols : Senv.T} (refines : Complements.Refines L (running zones symbols s))
    (safe : Complements.Satisfies L not_wrong) {t : Trace} (run : (running zones symbols s).Star s t s') :
    (∃ status, Ends zones s' status) ∨ ∃ t' s'', ProcessStep zones s' t' s'' := by
  by_cases stuck : (∃ status, Ends zones s' status) ∨ ∃ t' s'', ProcessStep zones s' t' s''
  · exact stuck
  · simp only [not_or, not_exists] at stuck
    have wrong : ProgramBehaves (running zones symbols s) (.GoesWrong t) :=
      .program_runs (L := running zones symbols s) s _ rfl
        (.state_goes_wrong t s' run (fun t s step => stuck.2 t s step.1) stuck.1)
    exact (safe _ (refines.is_refinement safe _ wrong)).elim

/-- What a process has done so far is the beginning of an execution of the C
    program, or that execution has gone wrong before. -/
theorem executable_run (h : transf_c_executable syms N p check = .ok f)
    (fits : check = false → MachineCompiler.FitsStack syms N p) (started : Elf.Started f N s) :
    ∃ symbols, ∀ t s', (running (Elf.zones f N s.sp) symbols s).Star s t s' →
      ∃ beh, ProgramBehaves (ending (Csem.semantics p)) beh ∧
        (behavior_prefix t beh ∨ ∃ t' u, beh = .GoesWrong t' ∧ t = t' ++ u) :=
  let ⟨symbols, refines⟩ := executable_refines h fits started
  ⟨symbols, fun _ _ => refines_run refines⟩

/-- The process of a program without undefined behavior never faults: until
    it calls `exit_group`, there is always a next step, so every instruction
    and every access is within the rights of the process. -/
theorem executable_safe (h : transf_c_executable syms N p check = .ok f)
    (fits : check = false → MachineCompiler.FitsStack syms N p) (started : Elf.Started f N s)
    (safe : Complements.Satisfies (ending (Csem.semantics p)) not_wrong) :
    ∃ symbols, ∀ t s', (running (Elf.zones f N s.sp) symbols s).Star s t s' →
      (∃ status, Ends (Elf.zones f N s.sp) s' status) ∨ ∃ t' s'', ProcessStep (Elf.zones f N s.sp) s' t' s'' :=
  let ⟨symbols, refines⟩ := executable_refines h fits started
  ⟨symbols, fun _ _ => refines_safe refines safe⟩

/-! ## Volatile variables -/

def inMemory : Ident × Globdef Csyntax.fundef Ctypes.type → Ident × Globdef Csyntax.fundef Ctypes.type
  | (id, .Gvar v) => (id, .Gvar { v with gvar_volatile := false })
  | d => d

/-- The program with its volatile variables in ordinary memory. For CompCert
    they belong to a device: a load gives any value. In a process nothing else
    has access to them, and a load gives the value of the last store, as in
    CompCert's reference interpreter. The accesses stay volatile, so no pass
    removes, adds or exchanges any. -/
def hosted (p : Csyntax.program) : Csyntax.program :=
  { p with prog_defs := p.prog_defs.map inMemory }

/-- Without volatile variables, nothing changes. -/
theorem hosted_same (h : ∀ id v, (id, .Gvar v) ∈ p.prog_defs → v.gvar_volatile = false) : hosted p = p := by
  have : p.prog_defs.map inMemory = p.prog_defs := by
    refine (List.map_congr_left fun d hd => ?_).trans (List.map_id _)
    obtain ⟨id, _ | v⟩ := d
    · rfl
    · have := h id v hd
      cases v
      cases this
      rfl
  rw [hosted, this]

/-- The process of a program whose volatile variables are memory. -/
theorem hosted_correct (h : transf_c_executable syms N (hosted p) check = .ok f)
    (fits : check = false → MachineCompiler.FitsStack syms N (hosted p)) (started : Elf.Started f N s) :
    ∃ symbols, BackwardSimulation (ending (Csem.semantics (hosted p))) (running (Elf.zones f N s.sp) symbols s) :=
  executable_correct h fits started

end LCC.AArch64.Executable
