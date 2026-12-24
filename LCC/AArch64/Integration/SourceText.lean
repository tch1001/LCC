/-
  From a raw C text to expanded AArch64 assembly. The meaning of the text is
  given by the preprocessor, the grammar and the evaluation of the Cabs tree
  (lane elab), without the elaborator or the compiler. `candidate` is the
  output of a preprocessor that the compiler reads; it is checked against
  the text.
-/
import LCC.AArch64.Integration.ObjectLanguage
import LCC.AArch64.Integration.ObjectStack
import LCC.AArch64.Integration.SourceInput

namespace LCC.AArch64.Integration.Source

open LCC.Integration.Source (Returns)
open LCC.Cparser Cparser.CSemantics
open Cfrontend.C2CProof.Objects (Plain baseAtom)

variable [abi : ABI] {opts : FrontendHook.Options} {argv : List String} {fuel : Nat} {N : Int}
  {env : Preprocess.Env} {name source candidate : String} {c : Capture}
  {q q' : Asm.Program} {t : Trace} {r : Int32} {temps late : Bool} {α β : Type}

/-- Read and check the text, then compile the captured unit. The budget is
    for the evaluation of the source, which gives the result. -/
def through (L : LCC.Integration.Source.Language α) (stage : Capture → Option β) (opts : FrontendHook.Options)
    (fuel : Nat) (env : Preprocess.Env) (name source candidate : String) :
    Option (Capture × β × α) := do
  let (c, r) ← read L opts fuel env name source candidate
  let q ← stage c
  return (c, q, r)

theorem through_iff {L : LCC.Integration.Source.Language α} {stage : Capture → Option β} {p : β} {r : α} :
    through L stage opts fuel env name source candidate = some (c, p, r) ↔
      read L opts fuel env name source candidate = some (c, r) ∧ stage c = some p := by
  simp only [through, bind, pure, Option.bind_eq_some_iff, Prod.exists]
  constructor
  · rintro ⟨_, _, h, _, h', eq⟩
    cases eq
    exact ⟨h, h'⟩
  · exact fun ⟨h, h'⟩ => ⟨_, _, h, _, h', rfl⟩

/-- The compiler with all checks for `N` bytes of stack. The unit defines all
    functions that it uses. -/
def compile (opts : FrontendHook.Options) (argv : List String) (fuel : Nat) (N : Int)
    (env : Preprocess.Env) (name source candidate : String) :
    Option (Capture × Asm.Program × Int32) :=
  through objects (compileObjects opts argv name · N) opts fuel env name source candidate

/-- The same for a unit that calls functions with the meaning `X`. The
    result has the events of these calls. With `temps`, functions of the
    unit can return structures. Without `late`, `X` need not be local. -/
def compileWith (X : Objects.Model) (opts : FrontendHook.Options) (argv : List String)
    (fuel : Nat) (N : Int) (env : Preprocess.Env) (name source candidate : String) (temps : Bool := false)
    (late : Bool := true) : Option (Capture × Asm.Program × Int32 × Trace) :=
  through (linked X temps) (compileLinked opts argv name · N temps late) opts fuel env name source candidate

/-- The same for a unit with calls like `printf("%d", x)`. The result has the
    code with an import for each kind of such a call, and the unit's code. -/
def compileCalls (X : Objects.Model) (opts : FrontendHook.Options) (argv : List String)
    (fuel : Nat) (N : Int) (env : Preprocess.Env) (name source candidate : String) (temps : Bool := false)
    (late : Bool := true) : Option (Capture × (Asm.Program × Asm.Program) × Int32 × Trace) :=
  through (linked X temps) (compileWide (Pipeline.expanded (pipeline opts argv) · N) opts name · temps late)
    opts fuel env name source candidate

/-- The same for programs without a static bound of the stack, such as
    recursive ones. A run of the Mach form, with at most this number of
    steps, must show that `N` bytes are enough. -/
def compileRun (X : Objects.Model) (opts : FrontendHook.Options) (argv : List String)
    (fuel steps : Nat) (N : Int) (env : Preprocess.Env) (name source candidate : String) (temps : Bool := false)
    (late : Bool := true) : Option (Capture × (Asm.Program × Asm.Program) × Int32 × Trace) :=
  through (linked X temps) (Integration.compileRun X opts argv name · steps N temps late)
    opts fuel env name source candidate

theorem scan_linked (X Y : Objects.Model) :
    scan (linked X temps) opts env name source candidate = scan (linked Y temps) opts env name source candidate := by
  have : (linked X temps).validate = (linked Y temps).validate := by cases temps <;> rfl
  unfold scan shared
  rw [this]

/-- `compileCalls` without a run of the program. The checks do not depend on
    the external functions. -/
def translate (opts : FrontendHook.Options) (argv : List String) (N : Int) (env : Preprocess.Env)
    (name source candidate : String) (temps : Bool := false) (late : Bool := true) :
    Option (Capture × Asm.Program × Asm.Program) := do
  let c ← scan (linked .none temps) opts env name source candidate
  return (c, ← compileWide (Pipeline.expanded (pipeline opts argv) · N) opts name c temps late)

/-- The compiler up to the assembly before expansion. It needs no bound for
    the stack and accepts every builtin function. -/
def compileAsm (X : Objects.Model) (opts : FrontendHook.Options) (argv : List String)
    (fuel : Nat) (env : Preprocess.Env) (name source candidate : String) (temps : Bool := false)
    (late : Bool := true) : Option (Capture × Asm.Program × Int32 × Trace) :=
  through (linked X temps) (Integration.compileAsm opts argv name · temps late) opts fuel env name source candidate

def compileCallsAsm (X : Objects.Model) (opts : FrontendHook.Options) (argv : List String)
    (fuel : Nat) (env : Preprocess.Env) (name source candidate : String) (temps : Bool := false)
    (late : Bool := true) : Option (Capture × (Asm.Program × Asm.Program) × Int32 × Trace) :=
  through (linked X temps) (compileWide (Pipeline.compile (pipeline opts argv)) opts name · temps late)
    opts fuel env name source candidate

/-- What the driver does with an accepted text: it reads the transcript, and
    the text that it prints is that of the program `q`. -/
structure Compiled (opts : FrontendHook.Options) (argv : List String) (name candidate : String)
    (c : Capture) (N : Int) (q : Asm.Program) : Prop where
  parse : ∃ warnings, Pipeline.parse (pipeline opts argv) name candidate =
    .ok (Pipeline.source c.tr, warnings)
  expanded : Pipeline.expanded (pipeline opts argv) (Pipeline.source c.tr) N = .ok q
  assembly : ∀ out, Pipeline.assembly (pipeline opts argv) (Pipeline.source c.tr) = .ok out ↔
    PrintAsm.print_program (Pipeline.printer (pipeline opts argv) (Pipeline.source c.tr)) q = .ok out

theorem Compiled.of_expanded (h : Execution opts name candidate c)
    (compiled : Pipeline.expanded (pipeline opts argv) (Pipeline.source c.tr) N = .ok q) :
    Compiled opts argv name candidate c N q := by
  refine ⟨h.parse, compiled, fun out => ?_⟩
  rw [Pipeline.expanded_assembly compiled]
  split <;> simp_all

theorem Compiled.of_checked {ok : Bool} (h : Execution opts name candidate c)
    (compiled : compileChecked opts argv c ok N = some q) :
    Compiled opts argv name candidate c N q :=
  .of_expanded h (compileChecked_iff.mp compiled).2

variable [ExternalCalls]

/-- **From a raw text to expanded AArch64 assembly.** If all checks succeed,
    the text returns `r`, and the expanded program has one behavior: it
    terminates without events and with the exit value `r`. The same holds
    for CompCert C and for the assembly before expansion. -/
theorem compile_correct
    (h : compile opts argv fuel N env name source candidate = some (c, q, r)) :
    Returns objects env name source r ∧ Compiled opts argv name candidate c N q ∧
      Levels (pipeline opts argv) (Pipeline.source c.tr) N (.Terminates E0 r) q := by
  obtain ⟨h, compiled⟩ := through_iff.mp h
  have input := read_sound h
  exact ⟨input.sourceReturn, .of_checked input.execution compiled,
    compileObjects_levels input.execution ⟨fuel, input.typed⟩ compiled⟩

/-- The same for a unit that calls external functions, if the semantics of
    external calls gives them the meaning `X`, as `Library.calls` does for
    the functions of a library of models. -/
theorem compileWith_correct {X : Objects.Model} (hX : Serves X late)
    (h : compileWith X opts argv fuel N env name source candidate temps late = some (c, q, r, t)) :
    Returns (linked X temps) env name source (r, t) ∧ Compiled opts argv name candidate c N q ∧
      Levels (pipeline opts argv) (Pipeline.source c.tr) N (.Terminates t r) q := by
  obtain ⟨h, compiled⟩ := through_iff.mp h
  have input := read_sound h
  exact ⟨input.sourceReturn, .of_checked input.execution compiled,
    compileLinked_levels input.execution hX (unitBehaves_iff.mpr ⟨fuel, input.typed⟩) compiled⟩

/-- The same for calls like `printf("%d", x)`. The theorem on behaviors is
    about `q'`, the code with an import for each kind of such a call; `q`, the
    code that is printed, is `q'` with the declared names. -/
theorem compileCalls_correct {X : Objects.Model} (hX : Serves X late) (hP : Plain X)
    (h : compileCalls X opts argv fuel N env name source candidate temps late = some (c, (q', q), r, t)) :
    Returns (linked X temps) env name source (r, t) ∧ Compiled opts argv name candidate c N q ∧
      restore (baseAtom c.tr.c2cState c.tr.cAst) (importsOf c.tr) q' = q ∧
      Levels (pipeline opts argv) (wideSource c.tr) N (.Terminates t r) q' := by
  obtain ⟨h, compiled⟩ := through_iff.mp h
  have input := read_sound h
  obtain ⟨expanded, names, levels⟩ :=
    compileWide_levels input.execution hX hP (unitBehaves_iff.mpr ⟨fuel, input.typed⟩) compiled
  exact ⟨input.sourceReturn, .of_expanded input.execution expanded, names, levels⟩

/-- The same with a run that finds the stack. `q` is what the driver prints,
    but the driver does not say that `N` bytes are enough. -/
theorem compileRun_correct {X : Objects.Model} (hX : Serves X late) (hP : Plain X) {steps : Nat}
    (h : compileRun X opts argv fuel steps N env name source candidate temps late = some (c, (q', q), r, t)) :
    Returns (linked X temps) env name source (r, t) ∧
      (∃ warnings, Pipeline.parse (pipeline opts argv) name candidate =
        .ok (Pipeline.source c.tr, warnings)) ∧
      Pipeline.unbounded (pipeline opts argv) (Pipeline.source c.tr) = .ok q ∧
      restore (baseAtom c.tr.c2cState c.tr.cAst) (importsOf c.tr) q' = q ∧
      Levels (pipeline opts argv) (wideSource c.tr) N (.Terminates t r) q' := by
  obtain ⟨h, compiled⟩ := through_iff.mp h
  have input := read_sound h
  exact ⟨input.sourceReturn, input.execution.parse,
    compileRun_levels input.execution hX hP (unitBehaves_iff.mpr ⟨fuel, input.typed⟩) compiled⟩

/-- The same up to the assembly before expansion. For a program whose stack
    has no static bound, `AsmLevels.expanded` adds the expanded program, with
    the premise that the stack is large enough. -/
theorem compileAsm_correct {X : Objects.Model} (hX : Serves X late)
    (h : compileAsm X opts argv fuel env name source candidate temps late = some (c, q, r, t)) :
    Returns (linked X temps) env name source (r, t) ∧
      (∃ warnings, Pipeline.parse (pipeline opts argv) name candidate =
        .ok (Pipeline.source c.tr, warnings)) ∧
      AsmLevels (pipeline opts argv) (Pipeline.source c.tr) (.Terminates t r) q := by
  obtain ⟨h, compiled⟩ := through_iff.mp h
  have input := read_sound h
  exact ⟨input.sourceReturn, input.execution.parse,
    compileAsm_levels input.execution hX (unitBehaves_iff.mpr ⟨fuel, input.typed⟩) compiled⟩

theorem compileCallsAsm_correct {X : Objects.Model} (hX : Serves X late) (hP : Plain X)
    (h : compileCallsAsm X opts argv fuel env name source candidate temps late = some (c, (q', q), r, t)) :
    Returns (linked X temps) env name source (r, t) ∧
      (∃ warnings, Pipeline.parse (pipeline opts argv) name candidate =
        .ok (Pipeline.source c.tr, warnings)) ∧
      Pipeline.compile (pipeline opts argv) (Pipeline.source c.tr) = .ok q ∧
      restore (baseAtom c.tr.c2cState c.tr.cAst) (importsOf c.tr) q' = q ∧
      AsmLevels (pipeline opts argv) (wideSource c.tr) (.Terminates t r) q' := by
  obtain ⟨h, compiled⟩ := through_iff.mp h
  have input := read_sound h
  exact ⟨input.sourceReturn, input.execution.parse,
    compileWideAsm_levels input.execution hX hP (unitBehaves_iff.mpr ⟨fuel, input.typed⟩) compiled⟩

/-- **From a raw text to expanded assembly, without running it.** The text may
    call external functions with any meaning `X`. If it then ends with the
    events `t` and the exit value `r`, so does the expanded program, and it
    has no other behavior. -/
theorem translate_correct {X : Objects.Model} (hX : Serves X late) (hP : Plain X)
    (h : translate opts argv N env name source candidate temps late = some (c, q', q))
    (run : Returns (linked X temps) env name source (r, t)) :
    Compiled opts argv name candidate c N q ∧
      restore (baseAtom c.tr.c2cState c.tr.cAst) (importsOf c.tr) q' = q ∧
      Levels (pipeline opts argv) (wideSource c.tr) N (.Terminates t r) q' := by
  obtain ⟨_, scanned, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, compiled, eq⟩ := Option.bind_eq_some_iff.mp h
  cases eq
  obtain ⟨n, input⟩ := scan_input ((scan_linked X .none).trans scanned) run
  obtain ⟨expanded, names, levels⟩ :=
    compileWide_levels input.execution hX hP (unitBehaves_iff.mpr ⟨n, input.typed⟩) compiled
  exact ⟨.of_expanded input.execution expanded, names, levels⟩

/-! ## The premises can be met

  With the console functions and the builtin functions of `console` as
  external functions, no premise is left but the checks of the compiler. -/

omit [ExternalCalls] in
theorem compileConsole_correct
    (h : compileCalls console.model opts argv fuel N env name source candidate temps late = some (c, (q', q), r, t)) :
    letI := console.calls
    Returns (linked console.model temps) env name source (r, t) ∧ Compiled opts argv name candidate c N q ∧
      restore (baseAtom c.tr.c2cState c.tr.cAst) (importsOf c.tr) q' = q ∧
      Levels (pipeline opts argv) (wideSource c.tr) N (.Terminates t r) q' :=
  letI := console.calls
  compileCalls_correct (serves agrees_console) plain_console_builtins h

/-! ## Behaviors -/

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
