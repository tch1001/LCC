/-
  Units with objects in memory, from the unit that Elab produced in a run of
  lcc-aarch64 to Csem, assembly and expanded assembly, for the Linux and
  Apple ABIs. Counterpart of LCC/Driver/Integration/ObjectTyped.lean.

  The C-to-C passes and the output of C2C are checked for each unit. From
  Csem on, the compiler is proved for all programs. So nothing here executes
  the program, neither the source nor the assembly.
-/
import LCC.AArch64.Cparser.ObjectDriverProof
import LCC.AArch64.Cfrontend.C2CObjectProgram
import LCC.AArch64.Integration.Capture
import LCC.AArch64.PipelineProof

namespace LCC.AArch64.Integration

open Cparser Cfrontend FrontendHook LCC.Cparser.Diagnostics
open Cparser.CSemantics (Objects.Returns Objects.Behaves Objects.Model)
open C2CProof.Objects (Agrees objectUnit objectUnit_behaviors linkedUnit linkedUnit_behaviors)

variable [abi : ABI] {opts : Options} {argv : List String} {name text : String} {c : Capture}
  {N : Int} {t : Trace} {r : Int32} {beh : ProgramBehavior} {q : Asm.Program}

/-- The options of the whole pipeline. The command line is only printed. -/
def pipeline (opts : Options) (argv : List String) : Pipeline.Options :=
  { abi := abi.kind, flags := opts.flags, diagnostics := opts.diagnostics, argv }

/-- The captured run is the one of the compiler. -/
theorem Execution.parse (h : Execution opts name text c) :
    ∃ warnings, Pipeline.parse (pipeline opts argv) name text =
      .ok (Pipeline.source c.tr, warnings) := by
  have run := h.1
  unfold Pipeline.parse
  change ∃ w, (match FrontendHook.run opts name text with
    | r@(.ok (t, _)) => Except.ok (Pipeline.source t, diagnosticLines r)
    | r => .error (diagnosticLines r)) = _
  rw [run]
  exact ⟨_, rfl⟩

/-! ## From Csem to expanded assembly -/

/-- `beh` is the one behavior of the program at the three levels. -/
structure Levels [ExternalCalls] (o : Pipeline.Options) (s : Pipeline.Source) (N : Int)
    (beh : ProgramBehavior) (q : Asm.Program) : Prop where
  csem : ∀ b, ProgramBehaves (Csem.semantics s.program) b ↔ b = beh
  asm : ∃ p, Pipeline.compile o s = .ok p ∧ Expand.expand_program o.abi p = .ok q ∧
    ∀ rel b, ProgramBehaves (Asm.semantics o.abi rel p) b ↔ b = beh
  expanded : ∀ rel b, ProgramBehaves (Expanded.semantics o.abi rel N q) b ↔ b = beh

/-- A program with one behavior keeps it. -/
theorem levels [ExternalCalls] {o : Pipeline.Options} {s : Pipeline.Source}
    (defined : not_wrong beh) (csem : ∀ b, ProgramBehaves (Csem.semantics s.program) b ↔ b = beh)
    (compiled : Pipeline.expanded o s N = .ok q) : Levels o s N beh q := by
  obtain ⟨p, before, expansion⟩ := Pipeline.expanded_inv compiled
  exact ⟨csem, ⟨p, before, expansion, fun rel =>
      (Pipeline.compile_refines rel before).exact defined csem⟩,
    fun rel => (Pipeline.expanded_refines rel compiled).exact defined csem⟩

/-- The same up to the assembly before expansion, for programs whose stack
    has no static bound or that use a builtin function without an expansion
    proof. In the first case expansion is still correct for every stack that
    is large enough. -/
structure AsmLevels [ExternalCalls] (o : Pipeline.Options) (s : Pipeline.Source)
    (beh : ProgramBehavior) (p : Asm.Program) : Prop where
  csem : ∀ b, ProgramBehaves (Csem.semantics s.program) b ↔ b = beh
  compiled : Pipeline.compile o s = .ok p
  asm : ∀ rel b, ProgramBehaves (Asm.semantics o.abi rel p) b ↔ b = beh
  expanded : ∀ {N q}, Pipeline.unbounded o s = .ok q → N % 16 = 0 → 0 ≤ N → N ≤ POfs.max_unsigned →
    Pipeline.FitsStack o s N → ∀ rel b, ProgramBehaves (Expanded.semantics o.abi rel N q) b ↔ b = beh

theorem asmLevels [ExternalCalls] {o : Pipeline.Options} {s : Pipeline.Source}
    (defined : not_wrong beh) (csem : ∀ b, ProgramBehaves (Csem.semantics s.program) b ↔ b = beh)
    (compiled : Pipeline.compile o s = .ok q) : AsmLevels o s beh q :=
  ⟨csem, compiled, fun rel => (Pipeline.compile_refines rel compiled).exact defined csem,
    fun h al pos small fits rel =>
      (Pipeline.unbounded_refines rel h al pos small fits).exact defined csem⟩

/-! ## From Elab to Csem -/

/-- Compare the driver's actual transformation stages with the unit from
    Elab, starting from the diagnostics at that point. -/
def objectPasses (opts : Options) (name : String) (c : Capture) : Bool :=
  match Diag.run ((Elab.elab_file c.parsed).run (elabInput opts.flags name))
      (DiagState.reset { opts.diagnostics with messages := #[] }) with
  | .error _ => false
  | .ok (_, d) => checkObjectTransforms opts.flags initialEnvironment.1 c.tr.elabState c.typed d

/-- A result of the elaborated unit is the result of the unit given to C2C. -/
theorem Execution.object_transformed (h : Execution opts name text c)
    (passes : objectPasses opts name c) (run : Objects.Returns c.typed r) :
    Objects.Returns c.tr.cAst r := by
  obtain ⟨_, _, _, _, _, _, helab, _, _, transform, _⟩ := h
  simp only [objectPasses, helab] at passes
  exact transformWithDebug_objects transform passes run

/-- The same for the events and the result of a unit that calls functions
    of other units with the meaning `X`. -/
theorem Execution.object_linked (h : Execution opts name text c)
    (passes : objectPasses opts name c) {X : Objects.Model} (hX : X.Natural)
    (run : Objects.Behaves X c.typed t r) : Objects.Behaves X c.tr.cAst t r := by
  obtain ⟨_, _, _, _, _, _, helab, _, _, transform, _⟩ := h
  simp only [objectPasses, helab] at passes
  exact transformWithDebug_objects_behaves transform passes hX run

/-- The compiler for `N` bytes of stack with a check of the C2C output. -/
def compileChecked (opts : Options) (argv : List String) (name : String) (c : Capture)
    (conversion : Bool) (N : Int) : Option Asm.Program :=
  if objectPasses opts name c && conversion then
    (Pipeline.expanded (pipeline opts argv) (Pipeline.source c.tr) N).toOption
  else none

theorem compileChecked_iff {conversion : Bool} :
    compileChecked opts argv name c conversion N = some q ↔
      objectPasses opts name c ∧ conversion ∧
      Pipeline.expanded (pipeline opts argv) (Pipeline.source c.tr) N = .ok q := by
  unfold compileChecked
  cases Pipeline.expanded (pipeline opts argv) (Pipeline.source c.tr) N <;>
    simp [Except.toOption, and_assoc]

/-- The compiler up to the assembly before expansion, with the same checks. -/
def compileAsm (opts : Options) (argv : List String) (name : String) (c : Capture) :
    Option Asm.Program :=
  if objectPasses opts name c && linkedUnit c.tr.c2cState c.tr.cAst c.tr.csyntax then
    (Pipeline.compile (pipeline opts argv) (Pipeline.source c.tr)).toOption
  else none

theorem compileAsm_iff :
    compileAsm opts argv name c = some q ↔
      objectPasses opts name c ∧ linkedUnit c.tr.c2cState c.tr.cAst c.tr.csyntax ∧
      Pipeline.compile (pipeline opts argv) (Pipeline.source c.tr) = .ok q := by
  unfold compileAsm
  cases Pipeline.compile (pipeline opts argv) (Pipeline.source c.tr) <;>
    simp [Except.toOption, and_assoc]

/-- The compiler with all static checks from Elab to the printed program.
    They evaluate the initializers of the unit, but no function. -/
def compileObjects (opts : Options) (argv : List String) (name : String) (c : Capture) (N : Int) :
    Option Asm.Program :=
  compileChecked opts argv name c (objectUnit c.tr.c2cState c.tr.cAst c.tr.csyntax) N

/-- The same for a unit that imports functions. -/
def compileLinked (opts : Options) (argv : List String) (name : String) (c : Capture) (N : Int) :
    Option Asm.Program :=
  compileChecked opts argv name c (linkedUnit c.tr.c2cState c.tr.cAst c.tr.csyntax) N

variable [ExternalCalls]

/-- The interface for a source proof. It supplies the execution and a result
    of the elaborated unit. Everything after Elab is covered, and the Csem
    part has every evaluation order. -/
theorem compileObjects_levels (h : Execution opts name text c) (run : Objects.Returns c.typed r)
    (compiled : compileObjects opts argv name c N = some q) :
    Levels (pipeline opts argv) (Pipeline.source c.tr) N (.Terminates E0 r) q := by
  obtain ⟨passes, conversion, compiled⟩ := compileChecked_iff.mp compiled
  exact levels trivial (objectUnit_behaviors conversion (h.object_transformed passes run)) compiled

/-- The same with external functions. The external calls of the later
    languages must have the meaning `X` where it is defined (`Agrees`). -/
theorem compileLinked_levels (h : Execution opts name text c) {X : Objects.Model} (hX : Agrees X)
    (run : Objects.Behaves X c.typed t r) (compiled : compileLinked opts argv name c N = some q) :
    Levels (pipeline opts argv) (Pipeline.source c.tr) N (.Terminates t r) q := by
  obtain ⟨passes, conversion, compiled⟩ := compileChecked_iff.mp compiled
  exact levels trivial
    (linkedUnit_behaviors conversion hX (h.object_linked passes hX.natural run)) compiled

theorem compileAsm_levels (h : Execution opts name text c) {X : Objects.Model} (hX : Agrees X)
    (run : Objects.Behaves X c.typed t r) (compiled : compileAsm opts argv name c = some q) :
    AsmLevels (pipeline opts argv) (Pipeline.source c.tr) (.Terminates t r) q := by
  obtain ⟨passes, conversion, compiled⟩ := compileAsm_iff.mp compiled
  exact asmLevels trivial
    (linkedUnit_behaviors conversion hX (h.object_linked passes hX.natural run)) compiled

end LCC.AArch64.Integration
