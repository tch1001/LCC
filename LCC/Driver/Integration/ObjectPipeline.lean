/-
  The lanes joined for units with objects in memory: from a raw source text
  to the checked expanded Asm. The meaning of the text is given by the
  preprocessor, the grammar and the evaluation of the Cabs tree, without
  the elaborator or the compiler.
-/
import LCC.Driver.Integration.ObjectLanguage
import LCC.Driver.Integration.SourceInput
import LCC.Driver.Integration.ObjectWide
import LCC.Cparser.ObjectConsole

namespace LCC.Integration.Source

open Cparser

variable {opts : Pipeline.Options} {fuel asmFuel : Nat} {env : Preprocess.Env}
  {name source candidate : String} {c : Capture} {q : Asm.program} {r : Int32}

/-- The compiler with all checks. `candidate` is the transcript of the
    preprocessor that the compiler reads. The budgets are for the source
    and for the two Asm programs. -/
def compileObjects (opts : Pipeline.Options) (fuel asmFuel : Nat) (env : Preprocess.Env)
    (name source candidate : String) : Option (Capture × Asm.program × Int32) := do
  let (c, r) ← read objects opts fuel env name source candidate
  let q ← Integration.compileObjects opts name c asmFuel
  return (c, q, r)

theorem compileObjects_iff :
    compileObjects opts fuel asmFuel env name source candidate = some (c, q, r) ↔
      read objects opts fuel env name source candidate = some (c, r) ∧
      Integration.compileObjects opts name c asmFuel = some q := by
  simp only [compileObjects, bind, pure, Option.bind_eq_some_iff, Prod.exists]
  constructor
  · rintro ⟨_, _, h, _, h', eq⟩
    cases eq
    exact ⟨h, h'⟩
  · exact fun ⟨h, h'⟩ => ⟨_, _, h, _, h', rfl⟩

/-- The text returns `r`, and so do Csem, the Asm program and the expanded
    Asm program. Each of them has no other behavior. -/
theorem compileObjects_levels [ExternalCalls]
    (h : compileObjects opts fuel asmFuel env name source candidate = some (c, q, r)) :
    Returns objects env name source r ∧ Levels opts c asmFuel r q := by
  obtain ⟨h, compiled⟩ := compileObjects_iff.mp h
  have input := read_sound h
  exact ⟨input.sourceReturn, (Integration.compileObjects_levels input.execution
    ⟨fuel, input.typed⟩ compiled).2⟩

/-- The behaviors of a text: it terminates without events and with the exit
    value of the source evaluation. -/
def Behavior (env : Preprocess.Env) (name source : String) (b : ProgramBehavior) : Prop :=
  ∃ r, Returns objects env name source r ∧ b = .Terminates E0 r

/-- **From raw text to expanded Asm.** If all checks succeed, the expanded
    Asm program has exactly the behaviors of the source text, and there is
    one. The compiler's Asm and the program from C2C have the same ones. -/
theorem compileObjects_correct [ExternalCalls]
    (h : compileObjects opts fuel asmFuel env name source candidate = some (c, q, r)) :
    Behavior env name source (.Terminates E0 r) ∧
    ∃ p, traceResult opts c.tr = .ok p ∧ expand opts c.tr p = .ok q ∧
    ∀ b, (ProgramBehaves (Csem.semantics c.tr.csyntax) b ↔ Behavior env name source b) ∧
      (ProgramBehaves (Asm.semantics p) b ↔ Behavior env name source b) ∧
      (ProgramBehaves (AsmexpandProof.semantics q) b ↔ Behavior env name source b) := by
  obtain ⟨returns, levels⟩ := compileObjects_levels h
  obtain ⟨p, trace, expansion, _, asm⟩ := levels.asm
  have only : ∀ b, Behavior env name source b ↔ b = .Terminates E0 r := by
    intro b
    constructor
    · rintro ⟨v, hv, rfl⟩
      rw [hv.unique returns]
    · exact fun eq => ⟨r, returns, eq⟩
  refine ⟨⟨r, returns, rfl⟩, p, trace, expansion, fun b => ?_⟩
  rw [only]
  exact ⟨levels.csem b, asm b, levels.expanded b⟩

/-! ## Units that call functions of other units -/

open CSemantics.Objects (Model)
open Cfrontend.C2CProof.Objects (Agrees)

variable {X : Model} {p : Asm.program} {t : Trace}

/-- The same for a unit that calls external functions with the behavior `X`.
    The result is the Asm before expansion. -/
def compileLinked (X : Model) (opts : Pipeline.Options) (fuel : Nat) (env : Preprocess.Env)
    (name source candidate : String) : Option (Capture × Asm.program × Int32 × Trace) := do
  let (c, o) ← read (linked X) opts fuel env name source candidate
  let p ← Integration.compileLinked opts name c
  return (c, p, o)

theorem compileLinked_iff :
    compileLinked X opts fuel env name source candidate = some (c, p, r, t) ↔
      read (linked X) opts fuel env name source candidate = some (c, r, t) ∧
      Integration.compileLinked opts name c = some p := by
  simp only [compileLinked, bind, pure, Option.bind_eq_some_iff, Prod.exists]
  constructor
  · rintro ⟨_, _, _, h, _, h', eq⟩
    cases eq
    exact ⟨h, h'⟩
  · exact fun ⟨h, h'⟩ => ⟨_, _, _, h, _, h', rfl⟩

/-- The behaviors of a text whose external functions behave like `X`: it
    makes the events of the source evaluation and terminates. With `temps`,
    functions of the text can return structures. -/
def LinkedBehavior (X : Model) (env : Preprocess.Env) (name source : String)
    (b : ProgramBehavior) (temps : Bool := false) : Prop :=
  ∃ r t, Returns (linked X temps) env name source (r, t) ∧ b = .Terminates t r

/-- **From raw text to Asm, with events.** If all checks succeed and the
    external calls of CompCert agree with `X`, the compiler's Asm program has
    exactly the behaviors of the source text, and there is one. -/
theorem compileLinked_correct [ExternalCalls] (hX : Agrees X)
    (h : compileLinked X opts fuel env name source candidate = some (c, p, r, t)) :
    LinkedBehavior X env name source (.Terminates t r) ∧ traceResult opts c.tr = .ok p ∧
    ∀ b, (ProgramBehaves (Csem.semantics c.tr.csyntax) b ↔ LinkedBehavior X env name source b) ∧
      (ProgramBehaves (Asm.semantics p) b ↔ LinkedBehavior X env name source b) := by
  obtain ⟨h, compiled⟩ := compileLinked_iff.mp h
  have input := read_sound h
  obtain ⟨_, csem, asm⟩ := compileLinked_behaviors input.execution hX ⟨fuel, input.typed⟩ compiled
  have only : ∀ b, LinkedBehavior X env name source b ↔ b = .Terminates t r := by
    intro b
    constructor
    · rintro ⟨v, u, hv, rfl⟩
      cases hv.unique input.sourceReturn
      rfl
    · exact fun eq => ⟨r, t, input.sourceReturn, eq⟩
  refine ⟨⟨r, t, input.sourceReturn, rfl⟩, (Integration.compileLinked_iff.mp compiled).2.2,
    fun b => ?_⟩
  rw [only]
  exact ⟨csem b, asm b⟩

/-- An instance without a premise: the console functions of `Console.library`
    and the external calls that come with them. -/
theorem compileConsole_correct
    (h : compileLinked CSemantics.Objects.Console.model opts fuel env name source candidate =
      some (c, p, r, t)) :
    letI := CSemantics.Objects.Console.library.calls
    ∀ b, ProgramBehaves (Asm.semantics p) b ↔
      LinkedBehavior CSemantics.Objects.Console.model env name source b :=
  letI := CSemantics.Objects.Console.library.calls
  fun b => ((compileLinked_correct (.library _ honest_console) h).2.2 b).2

end LCC.Integration.Source
