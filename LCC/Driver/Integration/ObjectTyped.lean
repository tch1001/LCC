/-
  Units with objects in memory, from the unit that Elab produced in a
  driver execution to Csem, pre-expansion Asm and checked expanded Asm.
  The fragment has globals and statics with initializers, pointers, arrays,
  structures, unions, string literals, floating types and pointers to
  functions, besides everything that the scalar fragment has. The Csem part
  covers all evaluation orders. The output of C2C is checked for each unit,
  as are the passes before it.
-/
import LCC.Driver.Integration.ScalarTyped
import LCC.Cparser.ObjectDriverProof
import LCC.Cfrontend.C2CObjectProgram

namespace LCC.Integration

open Cparser Cfrontend Driver.FrontendHook Diagnostics
open Cparser.CSemantics (Objects.Returns)
open C2CProof.Objects (objectUnit objectUnit_behaviors)

variable {opts : Pipeline.Options} {name text : String} {c : Capture}
  {fuel fuel' : Nat} {r : Int32} {q : Asm.program}

/-- Compare the driver's actual transformation stages with the unit from
    Elab, starting from the diagnostics at that point. -/
def objectPasses (opts : Pipeline.Options) (name : String) (c : Capture) : Bool :=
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

/-- All static checks of the path from Elab to the printed program, with
    the compiler. They evaluate the initializers of the unit, but nothing
    here runs a function of it. -/
def compileObjects (opts : Pipeline.Options) (name : String) (c : Capture) (fuel : Nat) :
    Option Asm.program :=
  if objectPasses opts name c && objectConversion c then compileExpanded opts c.tr fuel else none

theorem compileObjects_iff :
    compileObjects opts name c fuel = some q ↔ objectPasses opts name c ∧ objectConversion c ∧
      compileExpanded opts c.tr fuel = some q := by
  simp [compileObjects, and_assoc]

/-- The interface for a source proof. It supplies the execution and a
    result of the elaborated unit. Everything after Elab is covered, and
    the Csem part has every evaluation order. -/
theorem compileObjects_levels [ExternalCalls] (h : Execution opts name text c)
    (run : Objects.Returns c.typed r) (compiled : compileObjects opts name c fuel = some q) :
    Objects.Returns c.tr.cAst r ∧ Levels opts c fuel r q := by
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

/-- One behavior set for the elaborated unit, Csem, the compiler's Asm and
    the printed Asm. -/
theorem compileObjects_behaviors [ExternalCalls] (h : Execution opts name text c)
    (run : Objects.Returns c.typed r) (compiled : compileObjects opts name c fuel = some q) :
    ∃ p, traceResult opts c.tr = .ok p ∧ expand opts c.tr p = .ok q ∧
    ∀ b, (ProgramBehaves (Csem.semantics c.tr.csyntax) b ↔ ObjectBehavior c.typed b) ∧
      (ProgramBehaves (Asm.semantics p) b ↔ ObjectBehavior c.typed b) ∧
      (ProgramBehaves (AsmexpandProof.semantics q) b ↔ ObjectBehavior c.typed b) := by
  obtain ⟨_, result⟩ := compileObjects_levels h run compiled
  obtain ⟨p, trace, expansion, _, before⟩ := result.asm
  refine ⟨p, trace, expansion, fun b => ?_⟩
  rw [objectBehavior_iff run]
  exact ⟨result.csem b, before b, result.expanded b⟩

/-- A larger budget keeps the code. -/
theorem compileObjects_increase (h : compileObjects opts name c fuel = some q)
    (le : fuel ≤ fuel') : compileObjects opts name c fuel' = some q := by
  obtain ⟨passes, conversion, compiled⟩ := compileObjects_iff.mp h
  obtain ⟨hg, p, trace, expand, checked⟩ := compileExpanded_iff.mp compiled
  exact compileObjects_iff.mpr ⟨passes, conversion,
    compileExpanded_iff.mpr ⟨hg, p, trace, expand, AsmexpandProof.check_mono checked le⟩⟩

end LCC.Integration
