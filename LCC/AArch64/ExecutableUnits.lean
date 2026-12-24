/-
  Several C files to one executable file.

  Each unit is compiled on its own to expanded assembly, which takes the place
  of an object file. The units are linked, encoded and written as an ELF file.
  The theorems are those of `Executable` and `Overflow` for the C program that
  is the link of the units (`link_list` of Linking.v).
-/
import LCC.AArch64.Overflow

namespace LCC.AArch64.Executable
open Smallstep Target Machine

variable [abi : ABI] [CompilerOptions] [SimplExpr.FreshIdentOracle]
  [Selection.IfConversionHeuristic] [RTLgen.BranchPredictionOracle] [Inlining.InliningOracle]
  [Linearize.EnumerationOracle] [Allocation.RegallocOracle]

/-- The static bound of the stack needs the whole program, so it is computed
    from the link of the units in front of Stacking. -/
def unitsBounded (syms : Asmgen.Symbols) (N : Nat) (ps : NList Csyntax.program) : Bool :=
  match ExpandedCompiler.linkLinear syms ps with
  | .ok q => ExpandedBackend.bounded abi.kind N q
  | .error _ => false

/-- `margin` for the link of the units. -/
def unitsMargin (syms : Asmgen.Symbols) (ps : NList Csyntax.program) : Option Nat :=
  match ExpandedCompiler.linkLinear syms ps with
  | .ok q => linearMargin abi.kind q
  | .error _ => none

/-- Encode a linked program and write the executable file. -/
def write (align : Ident → Nat) (N : Nat) (xp : Asm.Program) : Res ByteArray :=
  if (N : Int) % 16 = 0 ∧ (N : Int) ≤ POfs.max_unsigned then
    match load xp align Elf.codeStart N Machine.stub with
    | some r =>
      if onlyStubs xp then
        match Elf.write r with
        | some f => .ok f
        | none => .error (msg "AArch64: the program has no executable file")
      else .error (msg "AArch64: undefined functions")
    | none => .error (msg "AArch64: the program cannot be loaded")
  else .error (msg "AArch64: size of the stack")

/-- Compile the units one by one, link them and write an executable file for
    `N` bytes of stack. `check` asks for a static bound of the stack. -/
def transf_c_units (syms : Asmgen.Symbols) (N : Nat) (ps : NList Csyntax.program) (check : Bool := true) : Res ByteArray :=
  (compileUnits (ExpandedCompiler.compile syms) ps).bind fun ts =>
    if check = true → unitsBounded syms N ps = true then (ExpandedCompiler.link ts).bind (write syms.alignment N)
    else .error (msg "AArch64: no static bound for the stack of this program")

/-- No execution of the linked program needs more than `N` bytes of stack. -/
def UnitsFit [Caller] [ExternalCalls] (syms : Asmgen.Symbols) (N : Int) (ps : NList Csyntax.program) : Prop :=
  ∀ q, ExpandedCompiler.linkLinear syms ps = .ok q → ExpandedBackend.FitsStack abi.kind syms N q

variable {syms : Asmgen.Symbols} {N size G : Nat} {ps : NList Csyntax.program} {p : Csyntax.program} {f : ByteArray} {check : Bool}
  {s : MState}

/-- The file is that of a Linear program with the behaviors of the linked C
    program. -/
theorem units_linear [ExternalCalls] (h : transf_c_units syms N ps check = .ok f) (linked : link_list ps = some p) :
    ∃ q, ExpandedCompiler.linkLinear syms ps = .ok q ∧ ofLinear syms N q check = .ok f ∧
      ForwardSimulation (Cstrategy.semantics p) (Linear.semantics (abi := ⟨abi.kind⟩) q) := by
  obtain ⟨ts, units, h⟩ := bind_ok.mp h
  split at h <;> try contradiction
  rename_i bounded
  obtain ⟨xp, linked', h⟩ := bind_ok.mp h
  obtain ⟨q, xp', lowered, lt, compiled, sim⟩ := ExpandedCompiler.units_link p units linked
  cases (ExpandedCompiler.link_ok.mp linked').symm.trans lt
  refine ⟨q, lowered, ?_, sim⟩
  simp only [unitsBounded, lowered] at bounded
  unfold write at h
  split at h <;> try contradiction
  rename_i size
  split at h <;> try contradiction
  rename_i r loads
  split at h <;> try contradiction
  rename_i only
  split at h <;> cases h
  rename_i written
  refine ofLinear_ok.mpr ⟨xp, r, ?_, only, written⟩
  rw [MachineBackend.compile, if_pos size, if_pos bounded, compiled]
  simp only [Res.bind, loads]

attribute [local instance] SystemCalls.externalCalls Complements.strategyDecisions Elf.caller

/-- **Separate compilation to an executable file.** The behaviors of the
    process are behaviors of the C program that is the link of the units, up
    to undefined behavior of the program. -/
theorem units_correct (h : transf_c_units syms N ps check = .ok f) (linked : link_list ps = some p)
    (fits : check = false → UnitsFit syms N ps) (started : Elf.Started f N s) :
    ∃ symbols, BackwardSimulation (ending (Csem.semantics p)) (running (Elf.zones f N s.sp) symbols s) :=
  let ⟨q, lowered, h, source⟩ := units_linear h linked
  linear_correct source h (fun e => fits e q lowered) started

theorem units_refines (h : transf_c_units syms N ps check = .ok f) (linked : link_list ps = some p)
    (fits : check = false → UnitsFit syms N ps) (started : Elf.Started f N s) :
    ∃ symbols, Complements.Refines (ending (Csem.semantics p)) (running (Elf.zones f N s.sp) symbols s) :=
  let ⟨symbols, sim⟩ := units_correct h linked fits started
  ⟨symbols, .of_backward sim⟩

/-- **The same with any stack**, as `executable_overflow`. -/
theorem units_overflow (h : transf_c_units syms size ps check = .ok f) (linked : link_list ps = some p)
    (free : unitsMargin syms ps = some G) (al : N % 16 = 0) (started : Elf.Started f (N + G) s) (symbols : Senv.T)
    {b : ProgramBehavior} (hb : ProgramBehaves (running (Elf.zones f N s.sp) symbols s) b) :
    ∃ b', ProgramBehaves (ending (Csem.semantics p)) b' ∧ Until f N (N + G) symbols s b b' := by
  obtain ⟨q, lowered, h, source⟩ := units_linear h linked
  exact linear_overflow source h (by simpa only [unitsMargin, lowered] using free) al started symbols hb

end LCC.AArch64.Executable
