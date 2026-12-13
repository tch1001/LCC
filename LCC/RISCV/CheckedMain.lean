/-
  Opt-in checked standalone entry. The guarantee starts at the generated
  Cminor program and ends at the register model. C adaptation and rendering
  of the verified block are recorded, not given independent semantics.
-/
import LCC.RISCV.TargetEntry
import LCC.RISCV.CSubset

namespace LCC.RISCV.CheckedMain

structure Artifact where
  program : Cminor.program
  code : Code
  text : String
  result : Int32

/-- Use the same parser and integer lowering as the leaf driver, requiring
    exactly one definition with an unqualified int return type. -/
def lower (t : Model) (file source : String) : Option Cminor.program := do
  let [decl] ← (Cparser.Parse.parse_preprocessed_text file source).toOption | none
  let .FUNDEF [.SpecType .Tint] _ _ _ _ := decl | none
  let ("main", fn) ← IntegerC.lowerFunction t decl | none
  guard (fn.fn_sig == signature_main)
  return ⟨[(.xH, .Gfun (.Internal fn))], [.xH], .xH⟩

/-- The adapter emits a single Sreturn. One step enters the internal
    function and the other returns. Stuck Cminor executions fail closed. -/
def compile (t : Model) (file source : String) : Option Artifact := do
  let p ← lower t file source
  let (result, _) ← Target.Cminor.execute t.target p 2
  let code ← compileEntry t p
  let text ← emitBlock t "main" code
  return ⟨p, code, text, result⟩

theorem compile_correct {t : Model} {file source : String} {a : Artifact}
    (ok : compile t file source = some a) :
    lower t file source = some a.program ∧
    compileEntry t a.program = some a.code ∧
    emitBlock t "main" a.code = some a.text ∧
    (∀ effects, ProgramBehaves (Target.Cminor.withEffects t.target effects a.program)
      (.Terminates E0 a.result)) ∧
    ∀ hw, Physical.run t a.code hw (.arg 0) = a.result.signExtend t.xlen := by
  simp only [compile, Option.bind_eq_bind, Option.bind_eq_some_iff] at ok
  obtain ⟨p, lowered, ⟨n, m⟩, exec, ok⟩ := ok
  simp only [pure, Option.some.injEq] at ok
  obtain ⟨code, gen, text, printed, rfl⟩ := ok
  exact ⟨lowered, gen, printed, fun eff => Target.Cminor.execute_sound eff exec,
    TargetCall.execute_entry gen printed exec⟩

end LCC.RISCV.CheckedMain
