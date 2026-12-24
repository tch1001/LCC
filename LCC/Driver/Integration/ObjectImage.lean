/-
  All lanes joined for units with objects in memory: from a raw source text
  to the bytes of a linked image. The meaning of the text is given by the
  preprocessor, the grammar and the evaluation of the Cabs tree. The meaning
  of the image is the execution of its machine code on x86-64, where the
  functions of other units obey the calling convention and behave like the
  library `L`. The compiler, the assembler and the linker are not trusted.
-/
import LCC.Driver.Integration.ObjectPipeline
import LCC.Driver.Integration.ObjectWide
import LCC.X86.Binary.Calls.ImageExternal
import LCC.X86.Binary.Pipeline

namespace LCC.Integration.Source

open Cparser
open CSemantics.Objects (Library)
open Cfrontend.C2CProof.Objects (Honest Plain)
open AsmexpandProof.Open (meaning)
open Binary.Calls (Image Image.parts Answers checkImageWith)

variable {L : Library} {opts : Pipeline.Options} {fuel asmFuel : Nat} {env : Preprocess.Env}
  {name source candidate : String} {exe : ByteArray} {i : Image} {depth : Nat} {t : Trace} {r : Int32}
  {c : Capture} {q' q : Asm.program} {temps : Bool}

/-- The compiler with all checks, for units that call functions of the
    library `L`, also with arguments beyond the parameters as in
    `printf("%d", x)`. The result has the trace of the compiler run, the
    exit value, the events, and the expanded Asm twice: with an import for
    each kind of such a call, and as the compiler prints it. With `temps`,
    functions of the text can return structures. -/
def compileText (L : Library) (opts : Pipeline.Options) (fuel asmFuel : Nat) (env : Preprocess.Env)
    (name source candidate : String) (temps : Bool := false) :
    Option (Capture × Int32 × Trace × Asm.program × Asm.program) := do
  let (c, r, t) ← read (linked L.model temps) opts fuel env name source candidate
  let (q', q) ← compileWideExpanded L opts name c asmFuel temps
  return (c, r, t, q', q)

/-- **From raw text to expanded Asm, with events.** If all checks succeed,
    the source text has exactly one behavior: it terminates with the events
    `t` and the exit value `r`. The program `q'` has the same behavior and
    no other one. `q` is what the compiler prints for the text. It is the
    code of `q'` with the declared names of the functions that it calls. -/
theorem compileText_correct (hL : Honest L) (hP : Plain L.model)
    (h : compileText L opts fuel asmFuel env name source candidate temps = some (c, r, t, q', q)) :
    (∀ b, LinkedBehavior L.model env name source b temps ↔ b = .Terminates t r) ∧
    (∀ b, ProgramBehaves (AsmexpandProof.Open.semantics (meaning L) q') b ↔
      LinkedBehavior L.model env name source b temps) ∧
    ∃ p, traceResult opts c.tr = .ok p ∧ expand opts c.tr p = .ok q ∧
      restore (Cfrontend.C2CProof.Objects.baseAtom c.tr.c2cState c.tr.cAst) (importsOf c.tr) q' = q := by
  simp only [compileText, bind, pure, Option.bind_eq_some_iff, Prod.exists] at h
  obtain ⟨c', r', t', h, p', p, compiled, eq⟩ := h
  cases eq
  have input := read_sound h
  obtain ⟨p, trace, expansion, restored, asm⟩ :=
    compileWideExpanded_behaviors input.execution hL hP (unitBehaves_iff.mpr ⟨fuel, input.typed⟩) compiled
  have only : ∀ b, LinkedBehavior L.model env name source b temps ↔ b = .Terminates t r := by
    refine fun b => ⟨?_, fun eq => ⟨r, t, input.sourceReturn, eq⟩⟩
    rintro ⟨v, u, hv, rfl⟩
    cases hv.unique input.sourceReturn
    rfl
  exact ⟨only, fun b => (asm b).trans (only b).symm, p, trace, expansion, restored⟩

/-- An instance without a premise, with the console functions and the builtin
    functions. -/
theorem compileConsoleText_correct
    (h : compileText console opts fuel asmFuel env name source candidate temps =
      some (c, r, t, q', q)) (b : ProgramBehavior) :
    ProgramBehaves (AsmexpandProof.Open.semantics (meaning console) q') b ↔
      LinkedBehavior console.model env name source b temps :=
  (compileText_correct (.builtins _) plain_console_builtins h).2.1 b

/-! ## Images -/

/-- The compiler with all checks, and the check of an image. `candidate` is
    the transcript of the preprocessor that the compiler reads. The result
    has the image with its expanded Asm program and symbol names, the exit
    value, the events and the stack depth. -/
def compileImage (L : Library) (opts : Pipeline.Options) (fuel asmFuel : Nat) (env : Preprocess.Env)
    (name source candidate : String) (exe : ByteArray) (temps : Bool := false) :
    Option (Image × Int32 × Trace × Nat) := do
  let (c, r, t, q, _) ← compileText L opts fuel asmFuel env name source candidate temps
  let names := Binary.names (withImports c.tr (importsOf c.tr)).c2cState.atoms
  let depth ← checkImageWith (meaning L) names q exe asmFuel
  return (⟨names, q, exe⟩, r, t, depth)

/-- **From raw text to machine code.** If all checks succeed, the source text
    has exactly one behavior: it terminates with the events `t` and the exit
    value `r`. The machine code in `exe` does the same, for every caller,
    load address and choice of undefined flags and for all functions of
    other units that behave like `L`: it runs through fixed addresses,
    makes the events `t` and returns `r`. `Answers.unique` says that no
    other execution exists. -/
theorem compileImage_correct (hL : Honest L) (hP : Plain L.model)
    (h : compileImage L opts fuel asmFuel env name source candidate exe temps = some (i, r, t, depth)) :
    i.exe = exe ∧ (∀ b, LinkedBehavior L.model env name source b temps ↔ b = .Terminates t r) ∧
    ∃ pcs, Answers (meaning L) i.parts depth pcs t r := by
  simp only [compileImage, bind, pure, Option.bind_eq_some_iff, Prod.exists] at h
  obtain ⟨c, r', t', q', q, h, d, checked, eq⟩ := h
  cases eq
  obtain ⟨only, asm, _⟩ := compileText_correct hL hP h
  exact ⟨rfl, only, Binary.Calls.checkImageWith_terminates checked
    ((asm _).mpr ((only _).mpr rfl))⟩

/-- Callers exist, for every load address below 2^45 unless the image has
    absolute addresses. -/
theorem compileImage_inhabited
    (h : compileImage L opts fuel asmFuel env name source candidate exe temps = some (i, r, t, depth))
    {bias sp ra : Nat} (still : i.parts.fixed → bias = 0) (low : bias ≤ 2^45) (room : 2^46 + depth ≤ sp)
    (high : sp + 8 < 2^64) (hra : ra < 2^64) (s : Binary.Calls.State) :
    ∃ s', Binary.Calls.Caller i.parts bias depth s' ∧ Binary.Calls.Framed sp ra s s' := by
  simp only [compileImage, bind, pure, Option.bind_eq_some_iff, Prod.exists] at h
  obtain ⟨_, _, _, _, _, _, _, checked, eq⟩ := h
  cases eq
  exact Binary.Calls.checkImageWith_inhabited checked still low room high hra s

/-- An instance without a premise, with the console functions and the builtin
    functions. -/
theorem compileConsoleImage_correct
    (h : compileImage console opts fuel asmFuel env name source candidate exe temps =
      some (i, r, t, depth)) :
    i.exe = exe ∧
    (∀ b, LinkedBehavior console.model env name source b temps ↔ b = .Terminates t r) ∧
    ∃ pcs, Answers (meaning console) i.parts depth pcs t r :=
  compileImage_correct (.builtins _) plain_console_builtins h

end LCC.Integration.Source
