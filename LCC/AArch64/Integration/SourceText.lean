/-
  From a raw C text to expanded AArch64 assembly. The meaning of the text is
  given by the preprocessor, the grammar and the evaluation of the Cabs tree
  (lane elab), without the elaborator or the compiler. `candidate` is the
  output of a preprocessor that the compiler reads; it is checked against
  the text.
-/
import LCC.AArch64.Integration.ObjectLanguage
import LCC.AArch64.Integration.ObjectTyped
import LCC.AArch64.Integration.SourceInput
import LCC.AArch64.Cparser.ObjectBuiltin
import LCC.AArch64.Cparser.ObjectConsole

namespace LCC.AArch64.Integration.Source

open LCC.Integration.Source (Returns)
open LCC.Cparser Cparser.CSemantics
open Cfrontend.C2CProof.Objects (Agrees)

variable [abi : ABI] {opts : FrontendHook.Options} {argv : List String} {fuel : Nat} {N : Int}
  {env : Preprocess.Env} {name source candidate text : String} {c : Capture}
  {q : Asm.Program} {t : Trace} {r : Int32}

/-- The compiler with all checks, for a unit that defines all functions that
    it uses. The budget is for the evaluation of the source, which gives the
    exit value. -/
def compile (opts : FrontendHook.Options) (argv : List String) (fuel : Nat) (N : Int)
    (env : Preprocess.Env) (name source candidate : String) :
    Option (Capture × Asm.Program × Int32) := do
  let (c, r) ← read objects opts fuel env name source candidate
  let q ← compileObjects opts argv name c N
  return (c, q, r)

/-- The same for a unit that calls functions with the meaning `X`. The
    result has the events of these calls. -/
def compileWith (X : Objects.Model) (opts : FrontendHook.Options) (argv : List String)
    (fuel : Nat) (N : Int) (env : Preprocess.Env) (name source candidate : String) :
    Option (Capture × Asm.Program × Int32 × Trace) := do
  let (c, r) ← read (linked X) opts fuel env name source candidate
  let q ← compileLinked opts argv name c N
  return (c, q, r)

/-- The compiler up to the assembly before expansion. It needs no bound for
    the stack. -/
def compileAsm (X : Objects.Model) (opts : FrontendHook.Options) (argv : List String)
    (fuel : Nat) (env : Preprocess.Env) (name source candidate : String) :
    Option (Capture × Asm.Program × Int32 × Trace) := do
  let (c, r) ← read (linked X) opts fuel env name source candidate
  let p ← Integration.compileAsm opts argv name c
  return (c, p, r)

theorem compile_iff :
    compile opts argv fuel N env name source candidate = some (c, q, r) ↔
      read objects opts fuel env name source candidate = some (c, r) ∧
      compileObjects opts argv name c N = some q := by
  simp only [compile, bind, pure, Option.bind_eq_some_iff, Prod.exists]
  constructor
  · rintro ⟨_, _, h, _, h', eq⟩
    cases eq
    exact ⟨h, h'⟩
  · exact fun ⟨h, h'⟩ => ⟨_, _, h, _, h', rfl⟩

theorem compileWith_iff {X : Objects.Model} :
    compileWith X opts argv fuel N env name source candidate = some (c, q, r, t) ↔
      read (linked X) opts fuel env name source candidate = some (c, r, t) ∧
      compileLinked opts argv name c N = some q := by
  simp only [compileWith, bind, pure, Option.bind_eq_some_iff, Prod.exists]
  constructor
  · rintro ⟨_, _, _, h, _, h', eq⟩
    cases eq
    exact ⟨h, h'⟩
  · exact fun ⟨h, h'⟩ => ⟨_, _, _, h, _, h', rfl⟩

theorem compileAsm_iff {X : Objects.Model} :
    compileAsm X opts argv fuel env name source candidate = some (c, q, r, t) ↔
      read (linked X) opts fuel env name source candidate = some (c, r, t) ∧
      Integration.compileAsm opts argv name c = some q := by
  simp only [compileAsm, bind, pure, Option.bind_eq_some_iff, Prod.exists]
  constructor
  · rintro ⟨_, _, _, h, _, h', eq⟩
    cases eq
    exact ⟨h, h'⟩
  · exact fun ⟨h, h'⟩ => ⟨_, _, _, h, _, h', rfl⟩

/-- What the compiler does with an accepted text: it reads the transcript,
    and the text that it prints is that of the program `q`. -/
structure Compiled (opts : FrontendHook.Options) (argv : List String) (name candidate : String)
    (c : Capture) (N : Int) (q : Asm.Program) : Prop where
  parse : ∃ warnings, Pipeline.parse (pipeline opts argv) name candidate =
    .ok (Pipeline.source c.tr, warnings)
  expanded : Pipeline.expanded (pipeline opts argv) (Pipeline.source c.tr) N = .ok q
  assembly : ∀ out, Pipeline.assembly (pipeline opts argv) (Pipeline.source c.tr) = .ok out ↔
    PrintAsm.print_program (Pipeline.printer (pipeline opts argv) (Pipeline.source c.tr)) q = .ok out

theorem Compiled.of_checked {conversion : Bool} (h : Execution opts name candidate c)
    (compiled : compileChecked opts argv name c conversion N = some q) :
    Compiled opts argv name candidate c N q := by
  obtain ⟨_, _, compiled⟩ := compileChecked_iff.mp compiled
  refine ⟨h.parse, compiled, fun out => ?_⟩
  rw [Pipeline.expanded_assembly compiled]
  split <;> simp_all

variable [ExternalCalls]

/-- **From a raw text to expanded AArch64 assembly.** If all checks succeed,
    the text returns `r`, and the expanded program has one behavior: it
    terminates without events and with the exit value `r`. The same holds
    for CompCert C and for the assembly before expansion. -/
theorem compile_correct
    (h : compile opts argv fuel N env name source candidate = some (c, q, r)) :
    Returns objects env name source r ∧ Compiled opts argv name candidate c N q ∧
      Levels (pipeline opts argv) (Pipeline.source c.tr) N (.Terminates E0 r) q := by
  obtain ⟨h, compiled⟩ := compile_iff.mp h
  have input := read_sound h
  exact ⟨input.sourceReturn, .of_checked input.execution compiled,
    compileObjects_levels input.execution ⟨fuel, input.typed⟩ compiled⟩

/-- The same for a unit that calls external functions, if the semantics of
    external calls gives them the meaning `X`, as `Library.calls` does for
    the functions of a library of models. -/
theorem compileWith_correct {X : Objects.Model} (hX : Agrees X)
    (h : compileWith X opts argv fuel N env name source candidate = some (c, q, r, t)) :
    Returns (linked X) env name source (r, t) ∧ Compiled opts argv name candidate c N q ∧
      Levels (pipeline opts argv) (Pipeline.source c.tr) N (.Terminates t r) q := by
  obtain ⟨h, compiled⟩ := compileWith_iff.mp h
  have input := read_sound h
  exact ⟨input.sourceReturn, .of_checked input.execution compiled,
    compileLinked_levels input.execution hX ⟨fuel, input.typed⟩ compiled⟩

/-- The same up to the assembly before expansion. For a program whose stack
    has no static bound, `AsmLevels.expanded` adds the expanded program, with
    the premise that the stack is large enough. -/
theorem compileAsm_correct {X : Objects.Model} (hX : Agrees X)
    (h : compileAsm X opts argv fuel env name source candidate = some (c, q, r, t)) :
    Returns (linked X) env name source (r, t) ∧
      (∃ warnings, Pipeline.parse (pipeline opts argv) name candidate =
        .ok (Pipeline.source c.tr, warnings)) ∧
      AsmLevels (pipeline opts argv) (Pipeline.source c.tr) (.Terminates t r) q := by
  obtain ⟨h, compiled⟩ := compileAsm_iff.mp h
  have input := read_sound h
  exact ⟨input.sourceReturn, input.execution.parse,
    compileAsm_levels input.execution hX ⟨fuel, input.typed⟩ compiled⟩

/-- The console functions of lane typed and the builtin functions as external
    functions. This instance of the semantics leaves no premise. -/
def console : Objects.Library := Objects.Library.builtins Objects.Console.library

theorem console_agrees : @Agrees console.calls console.model :=
  letI := console.calls
  .library console

/-- The behaviors of a text. -/
def Behavior (env : Preprocess.Env) (name source : String) (b : ProgramBehavior) : Prop :=
  ∃ r, Returns objects env name source r ∧ b = .Terminates E0 r

/-- The behaviors of the text and of the expanded program are the same. -/
theorem compile_behaviors
    (h : compile opts argv fuel N env name source candidate = some (c, q, r))
    (rel : Asm.Relocation) (b : ProgramBehavior) :
    ProgramBehaves (Expanded.semantics abi.kind rel N q) b ↔ Behavior env name source b := by
  obtain ⟨returns, _, levels⟩ := compile_correct h
  refine (levels.expanded rel b).trans ⟨?_, ?_⟩
  · exact fun eq => ⟨r, returns, eq⟩
  · rintro ⟨v, hv, rfl⟩
    rw [hv.unique returns]

end LCC.AArch64.Integration.Source
