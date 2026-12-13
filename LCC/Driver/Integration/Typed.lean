/-
  Cross-check the actual elaboration output, C-to-C output and Csyntax
  before compiling. Source-level typing is a separate obligation.
-/
import LCC.Driver.Integration.Capture
import LCC.Cparser.TransformProof
import LCC.Cfrontend.C2CProof

namespace LCC.Integration

open Cparser

def compileTyped (opts : Pipeline.Options) (c : Capture) (fuel : Nat) :
    Option (Int32 × Asm.program) := do
  if TransformProof.validate c.typed c.tr.cAst then
    let r ← Cfrontend.C2CProof.validate c.tr.cAst c.tr.csyntax
    let q ← compileExpanded opts c.tr fuel
    return (r, q)
  else none

variable {opts : Pipeline.Options} {c : Capture} {fuel : Nat} {q : Asm.program} {r : Int32}

theorem compileTyped_iff :
    compileTyped opts c fuel = some (r, q) ↔
    TransformProof.validate c.typed c.tr.cAst = true ∧
    Cfrontend.C2CProof.validate c.tr.cAst c.tr.csyntax = some r ∧
    compileExpanded opts c.tr fuel = some q := by
  simp [compileTyped, Option.bind_eq_some_iff]

/-- The verdict is shared by both typed trees, every possible order of
    Csem evaluation, and the expanded machine. -/
structure TypedResult [ExternalCalls] (c : Capture) (r : Int32) (q : Asm.program) : Prop where
  before : CSemantics.evalProgram c.typed = some r
  transformed : CSemantics.evalProgram c.tr.cAst = some r
  csem : ∀ b, ProgramBehaves (Csem.semantics c.tr.csyntax) b ↔ b = .Terminates E0 r
  expanded : ∀ b, ProgramBehaves (AsmexpandProof.semantics q) b ↔ b = .Terminates E0 r

theorem compileTyped_sound [ExternalCalls] (h : compileTyped opts c fuel = some (r, q)) :
    TypedResult c r q := by
  obtain ⟨ht, hc, he⟩ := compileTyped_iff.mp h
  obtain ⟨htyped, hsem⟩ := Cfrontend.C2CProof.validate_sound hc
  exact ⟨(TransformProof.validate_eq ht).trans htyped, htyped, hsem,
    compileExpanded_returns he (fun b => (hsem b).mp)⟩

theorem compileTyped_behavior [ExternalCalls] (h : compileTyped opts c fuel = some (r, q))
    (b : ProgramBehavior) :
    ProgramBehaves (Csem.semantics c.tr.csyntax) b ↔
    ProgramBehaves (AsmexpandProof.semantics q) b :=
  let hs := compileTyped_sound h
  (hs.csem b).trans (hs.expanded b).symm

end LCC.Integration
