/-
  Units with objects in memory, from the unit that Elab produced in a run of
  lcc-aarch64 to Csem, assembly and expanded assembly. Counterpart of
  LCC/Driver/Integration/ObjectTyped.lean for the Linux and Apple ABIs. The
  passes before Csem are checked for each unit. Everything after it is proved
  for all programs, so no code is executed here, not even at expansion.
-/
import LCC.AArch64.Cparser.ObjectDriverProof
import LCC.AArch64.Cfrontend.C2CObjectProgram
import LCC.AArch64.Integration.Capture
import LCC.AArch64.PipelineProof

namespace LCC.AArch64.Integration

open Cparser Cfrontend FrontendHook LCC.Cparser.Diagnostics
open Cparser.CSemantics (Objects.Returns)
open C2CProof.Objects (objectUnit objectUnit_behaviors)

variable [abi : ABI] {opts : Options} {argv : List String} {name text : String} {c : Capture}
  {N : Int} {r : Int32} {q : Asm.Program}

/-- The options of the whole pipeline. The command line is only printed. -/
def pipeline (opts : Options) (argv : List String) : Pipeline.Options :=
  { abi := abi.kind, flags := opts.flags, diagnostics := opts.diagnostics, argv }

/-- The captured run is the one of the compiler. -/
theorem Execution.parse (h : Execution opts name text c) :
    ∃ warnings, Pipeline.parse (pipeline opts argv) name text = .ok (Pipeline.source c.tr, warnings) := by
  have run := h.1
  unfold Pipeline.parse
  change ∃ w, (match FrontendHook.run opts name text with
    | r@(.ok (t, _)) => Except.ok (Pipeline.source t, diagnosticLines r)
    | r => .error (diagnosticLines r)) = _
  rw [run]
  exact ⟨_, rfl⟩

/-! ## From Csem to expanded assembly -/

/-- Exact behaviors at the three levels, all including existence. -/
structure Levels [ExternalCalls] (o : Pipeline.Options) (s : Pipeline.Source) (N : Int) (r : Int32)
    (q : Asm.Program) : Prop where
  csem : ∀ b, ProgramBehaves (Csem.semantics s.program) b ↔ b = .Terminates E0 r
  asm : ∃ p, Pipeline.compile o s = .ok p ∧ Expand.expand_program o.abi p = .ok q ∧
    ∀ rel b, ProgramBehaves (Asm.semantics o.abi rel p) b ↔ b = .Terminates E0 r
  expanded : ∀ rel b, ProgramBehaves (Expanded.semantics o.abi rel N q) b ↔ b = .Terminates E0 r

theorem levels [ExternalCalls] {o : Pipeline.Options} {s : Pipeline.Source}
    (csem : ∀ b, ProgramBehaves (Csem.semantics s.program) b ↔
      b = .Terminates E0 r)
    (compiled : Pipeline.expanded o s N = .ok q) : Levels o s N r q := by
  obtain ⟨p, before, expansion⟩ := Pipeline.expanded_inv compiled
  exact ⟨csem, ⟨p, before, expansion, fun rel =>
      (Pipeline.compile_refines rel before).exact trivial csem⟩,
    fun rel => (Pipeline.expanded_refines rel compiled).exact trivial csem⟩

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

/-- The check of the driver's C2C output against its input and tables. -/
def objectConversion (c : Capture) : Bool := objectUnit c.tr.c2cState c.tr.cAst c.tr.csyntax

/-- The compiler for `N` bytes of stack with all static checks from Elab to
    the printed program. The checks evaluate the initializers of the unit,
    but no function. -/
def compileObjects (opts : Options) (argv : List String) (name : String) (c : Capture) (N : Int) :
    Option Asm.Program :=
  if objectPasses opts name c && objectConversion c then
    (Pipeline.expanded (pipeline opts argv) (Pipeline.source c.tr) N).toOption
  else none

theorem compileObjects_iff :
    compileObjects opts argv name c N = some q ↔ objectPasses opts name c ∧ objectConversion c ∧
      Pipeline.expanded (pipeline opts argv) (Pipeline.source c.tr) N = .ok q := by
  unfold compileObjects
  cases Pipeline.expanded (pipeline opts argv) (Pipeline.source c.tr) N <;>
    simp [Except.toOption, and_assoc]

/-- The interface for a source proof. It supplies the execution and a result
    of the elaborated unit. Everything after Elab is covered, and the Csem
    part has every evaluation order. -/
theorem compileObjects_levels [ExternalCalls] (h : Execution opts name text c)
    (run : Objects.Returns c.typed r) (compiled : compileObjects opts argv name c N = some q) :
    Objects.Returns c.tr.cAst r ∧ Levels (pipeline opts argv) (Pipeline.source c.tr) N r q := by
  obtain ⟨passes, conversion, compiled⟩ := compileObjects_iff.mp compiled
  have final := h.object_transformed passes run
  exact ⟨final, levels (objectUnit_behaviors conversion final) compiled⟩

/-- The behaviors that the typed evaluation gives to a unit. -/
def ObjectBehavior (p : C.program) (b : ProgramBehavior) : Prop :=
  ∃ r, Objects.Returns p r ∧ b = .Terminates E0 r

theorem objectBehavior_iff {p : C.program} (h : Objects.Returns p r) (b : ProgramBehavior) :
    ObjectBehavior p b ↔ b = .Terminates E0 r := by
  constructor
  · rintro ⟨v, hv, rfl⟩
    rw [hv.unique h]
  · exact fun eq => ⟨r, h, eq⟩

/-- One set of behaviors for the elaborated unit, Csem, the compiler's
    assembly and the expanded assembly, whose text the compiler prints. -/
theorem compileObjects_behaviors [ExternalCalls] (h : Execution opts name text c)
    (run : Objects.Returns c.typed r) (compiled : compileObjects opts argv name c N = some q)
    (rel : Asm.Relocation) :
    ∃ p, Pipeline.compile (pipeline opts argv) (Pipeline.source c.tr) = .ok p ∧
      Expand.expand_program abi.kind p = .ok q ∧
    ∀ b, (ProgramBehaves (Csem.semantics c.tr.csyntax) b ↔ ObjectBehavior c.typed b) ∧
      (ProgramBehaves (Asm.semantics abi.kind rel p) b ↔ ObjectBehavior c.typed b) ∧
      (ProgramBehaves (Expanded.semantics abi.kind rel N q) b ↔ ObjectBehavior c.typed b) := by
  obtain ⟨_, result⟩ := compileObjects_levels h run compiled
  obtain ⟨p, before, expansion, asm⟩ := result.asm
  refine ⟨p, before, expansion, fun b => ?_⟩
  rw [objectBehavior_iff run]
  exact ⟨result.csem b, asm rel b, result.expanded rel b⟩

end LCC.AArch64.Integration
