/-
  From a raw source text to the bytes of a linked image, without running a
  program. `ObjectImage` evaluates the text to find its events and result.
  Here only static checks decide, and the theorem speaks about every run:
  whatever the text does with a library, the compiled code does the same.
  The library is not an input of the checks.
-/
import LCC.Driver.Integration.ObjectImage
import LCC.Driver.Integration.ObjectStatic

namespace LCC.Integration.Source

open Cparser
open CSemantics.Objects (Library Model)
open Cfrontend.C2CProof.Objects (Honest Plain)
open AsmexpandProof.Open (meaning)
open Binary.Calls (Image Image.parts Answers checkImage checkImage_answers)

variable {L : Library} {opts : Pipeline.Options} {env : Preprocess.Env}
  {name source candidate : String} {exe : ByteArray} {i : Image} {t : Trace} {r : Int32}
  {c : Capture} {p' q' q : Asm.program} {temps : Bool}

/-- The compiler with static checks of all stages. The result has the trace
    of the compiler run and the expanded Asm twice, as for `compileText`. -/
def translateText (opts : Pipeline.Options) (env : Preprocess.Env) (name source candidate : String)
    (temps : Bool := false) : Option (Capture × Asm.program × Asm.program) := do
  let c ← scan (linked Model.none temps) opts env name source candidate
  let (q', q) ← compileStatic opts name c temps
  return (c, q', q)

/-- **From raw text to expanded Asm, for every library.** If the text
    terminates with the events `t` and the exit value `r`, then this is the
    only behavior of `q'`. `q` is what the compiler prints for the text. It
    is the code of `q'` with the declared names of the functions that it
    calls. The stack has a fixed size. -/
theorem translateText_correct (h : translateText opts env name source candidate temps = some (c, q', q))
    (hL : Honest L) (hP : Plain L.model) (run : Returns (linked L.model temps) env name source (r, t)) :
    (∀ b, ProgramBehaves (AsmexpandProof.Open.semantics (meaning L) q') b ↔ b = .Terminates t r) ∧
    ∃ p, traceResult opts c.tr = .ok p ∧ expand opts c.tr p = .ok q ∧
      restore (Cfrontend.C2CProof.Objects.baseAtom c.tr.c2cState c.tr.cAst) (importsOf c.tr) q' = q := by
  simp only [translateText, bind, pure, Option.bind_eq_some_iff, Prod.exists] at h
  obtain ⟨c', h, p', p, compiled, eq⟩ := h
  cases eq
  obtain ⟨n, input⟩ := scan_input ((scan_congr (L := linked L.model temps) (L' := linked Model.none temps) rfl).trans h) run
  obtain ⟨p, trace, expansion, restored, asm⟩ :=
    compileStatic_behaviors compiled input.execution hL hP (unitBehaves_iff.mpr ⟨n, input.typed⟩)
  exact ⟨asm, p, trace, expansion, restored⟩

/-- The same with behaviors on both sides, for a text that has one. -/
theorem translateText_behaviors (h : translateText opts env name source candidate temps = some (c, q', q))
    (hL : Honest L) (hP : Plain L.model) (defined : ∃ b, LinkedBehavior L.model env name source b temps)
    (b : ProgramBehavior) :
    ProgramBehaves (AsmexpandProof.Open.semantics (meaning L) q') b ↔
      LinkedBehavior L.model env name source b temps := by
  obtain ⟨_, r, t, run, rfl⟩ := defined
  refine ((translateText_correct h hL hP run).1 b).trans ⟨fun eq => ⟨r, t, run, eq⟩, ?_⟩
  rintro ⟨v, u, hv, rfl⟩
  cases hv.unique run
  rfl

/-! ## Programs without a bound on the stack -/

/-- The same checks without a static bound on the stack, for example for
    recursive functions. -/
def translateCode (opts : Pipeline.Options) (env : Preprocess.Env) (name source candidate : String)
    (temps : Bool := false) : Option (Capture × Asm.program × Asm.program) := do
  let c ← scan (linked Model.none temps) opts env name source candidate
  let (q', q) ← compileCode opts name c temps
  return (c, q', q)

/-- **From raw text to expanded Asm without a bound on the stack.** Whenever
    the text terminates with the events `t` and the exit value `r`, this is
    the only behavior of `q'`, or `q'` runs out of stack after a part of `t`. -/
theorem translateCode_correct (h : translateCode opts env name source candidate temps = some (c, q', q))
    (hL : Honest L) (hP : Plain L.model) (run : Returns (linked L.model temps) env name source (r, t)) :
    ((∀ b, ProgramBehaves (AsmexpandProof.Open.semantics (meaning L) q') b ↔ b = .Terminates t r) ∨
      ∃ t₁ t₂, t = t₁ ++ t₂ ∧ AsmexpandProof.Open.Overflows (meaning L) q' t₁) ∧
    ∃ p, traceResult opts c.tr = .ok p ∧ expand opts c.tr p = .ok q ∧
      restore (Cfrontend.C2CProof.Objects.baseAtom c.tr.c2cState c.tr.cAst) (importsOf c.tr) q' = q := by
  simp only [translateCode, bind, pure, Option.bind_eq_some_iff, Prod.exists] at h
  obtain ⟨c', h, p', p, compiled, eq⟩ := h
  cases eq
  obtain ⟨n, input⟩ := scan_input ((scan_congr (L := linked L.model temps) (L' := linked Model.none temps) rfl).trans h) run
  obtain ⟨p, trace, expansion, restored, asm⟩ :=
    compileCode_behaviors compiled input.execution hL hP (unitBehaves_iff.mpr ⟨n, input.typed⟩)
  exact ⟨asm, p, trace, expansion, restored⟩

/-! ## Copies of structures

CompCert copies a small structure with loads and stores through a register,
which has no value in between if the bytes are not all defined or not
aligned. The marks say where the code does this, and there the two steps
copy bytes. `translateText` and `translateCode` accept only units without
such copies. -/

/-- As `translateText`, for units with small copies too. The second part of
    the result is the program before the expansion, which gives the marks. -/
def translateRaw (opts : Pipeline.Options) (env : Preprocess.Env) (name source candidate : String)
    (temps : Bool := false) : Option (Capture × Asm.program × Asm.program × Asm.program) := do
  let c ← scan (linked Model.none temps) opts env name source candidate
  return (c, ← compileStaticRaw opts name c temps)

/-- As `translateCode`, for units with small copies too. -/
def translateCodeRaw (opts : Pipeline.Options) (env : Preprocess.Env) (name source candidate : String)
    (temps : Bool := false) : Option (Capture × Asm.program × Asm.program × Asm.program) := do
  let c ← scan (linked Model.none temps) opts env name source candidate
  return (c, ← compileCodeRaw opts name c temps)

/-- **From raw text to expanded Asm, for every library:** if the text
    terminates with the events `t` and the exit value `r`, then this is the
    only behavior of `q'`, on a stack of fixed size. -/
theorem translateRaw_correct (h : translateRaw opts env name source candidate temps = some (c, p', q', q))
    (hL : Honest L) (hP : Plain L.model) (run : Returns (linked L.model temps) env name source (r, t)) :
    (∀ b, ProgramBehaves (AsmexpandProof.Raw.semantics (meaning L) (AsmexpandProof.Static.marks p') q') b ↔
      b = .Terminates t r) ∧
    ∃ p, traceResult opts c.tr = .ok p ∧ expand opts c.tr p = .ok q ∧
      restore (Cfrontend.C2CProof.Objects.baseAtom c.tr.c2cState c.tr.cAst) (importsOf c.tr) q' = q := by
  simp only [translateRaw, bind, pure, Option.bind_eq_some_iff] at h
  obtain ⟨c', h, _, compiled, eq⟩ := h
  cases eq
  obtain ⟨n, input⟩ := scan_input ((scan_congr (L := linked L.model temps) (L' := linked Model.none temps) rfl).trans h) run
  obtain ⟨p, trace, expansion, restored, asm⟩ :=
    compileStaticRaw_behaviors compiled input.execution hL hP (unitBehaves_iff.mpr ⟨n, input.typed⟩)
  exact ⟨asm, p, trace, expansion, restored⟩

/-- **The same without a bound on the stack:** this is the only behavior of
    `q'`, or `q'` runs out of stack after a part of `t`. -/
theorem translateCodeRaw_correct
    (h : translateCodeRaw opts env name source candidate temps = some (c, p', q', q))
    (hL : Honest L) (hP : Plain L.model) (run : Returns (linked L.model temps) env name source (r, t)) :
    ((∀ b, ProgramBehaves (AsmexpandProof.Raw.semantics (meaning L) (AsmexpandProof.Static.marks p') q') b ↔
        b = .Terminates t r) ∨
      ∃ t₁ t₂, t = t₁ ++ t₂ ∧
        AsmexpandProof.Raw.Overflows (meaning L) (AsmexpandProof.Static.marks p') q' t₁) ∧
    ∃ p, traceResult opts c.tr = .ok p ∧ expand opts c.tr p = .ok q ∧
      restore (Cfrontend.C2CProof.Objects.baseAtom c.tr.c2cState c.tr.cAst) (importsOf c.tr) q' = q := by
  simp only [translateCodeRaw, bind, pure, Option.bind_eq_some_iff] at h
  obtain ⟨c', h, _, compiled, eq⟩ := h
  cases eq
  obtain ⟨n, input⟩ := scan_input ((scan_congr (L := linked L.model temps) (L' := linked Model.none temps) rfl).trans h) run
  obtain ⟨p, trace, expansion, restored, asm⟩ :=
    compileCodeRaw_behaviors compiled input.execution hL hP (unitBehaves_iff.mpr ⟨n, input.typed⟩)
  exact ⟨asm, p, trace, expansion, restored⟩

/-! ## Images -/

/-- Bytes of stack below the return address of `main`: 8 megabytes, as Linux
    gives to a process. -/
def stackDepth : Nat := 8388600

/-- The compiler and the check of an image. No program runs. -/
def translateImage (opts : Pipeline.Options) (env : Preprocess.Env) (name source candidate : String)
    (exe : ByteArray) (temps : Bool := false) : Option Image := do
  let (c, q, _) ← translateText opts env name source candidate temps
  let names := Binary.names (withImports c.tr (importsOf c.tr)).c2cState.atoms
  if checkImage names q exe then return ⟨names, q, exe⟩ else none

/-- **From raw text to machine code, for every library.** The checks do not
    run the text or the image. Whenever the text terminates with the events
    `t` and the exit value `r`, the machine code in `exe` makes the events
    `t` and returns `r`, for every caller with `stackDepth` bytes of stack,
    every load address and choice of undefined flags, and all functions of
    other units that behave like `L`. -/
theorem translateImage_correct (h : translateImage opts env name source candidate exe temps = some i)
    (hL : Honest L) (hP : Plain L.model) (run : Returns (linked L.model temps) env name source (r, t)) :
    i.exe = exe ∧ ∃ pcs, Answers (meaning L) i.parts stackDepth pcs t r := by
  simp only [translateImage, bind, pure, Option.bind_eq_some_iff, Prod.exists] at h
  obtain ⟨c, q', q, h, checked⟩ := h
  split at checked <;> cases checked
  rename_i ok
  exact ⟨rfl, checkImage_answers ok (((translateText_correct h hL hP run).1 _).mpr rfl)
    (Binary.Calls.External.Enough.full _ _)⟩

/-- As `translateImage`, without a bound on the stack. -/
def translateCodeImage (opts : Pipeline.Options) (env : Preprocess.Env) (name source candidate : String)
    (exe : ByteArray) (temps : Bool := false) : Option (Image × Asm.program) := do
  let (c, q, _) ← translateCode opts env name source candidate temps
  let names := Binary.names (withImports c.tr (importsOf c.tr)).c2cState.atoms
  if checkImage names q exe then return (⟨names, q, exe⟩, q) else none

/-- **The same for images:** the machine code has the events and the result of
    the text, or the expanded Asm in it needs more stack than `stackDepth`. -/
theorem translateCodeImage_correct
    (h : translateCodeImage opts env name source candidate exe temps = some (i, q'))
    (hL : Honest L) (hP : Plain L.model) (run : Returns (linked L.model temps) env name source (r, t)) :
    i.exe = exe ∧ ((∃ pcs, Answers (meaning L) i.parts stackDepth pcs t r) ∨
      ∃ t₁ t₂, t = t₁ ++ t₂ ∧ AsmexpandProof.Open.Overflows (meaning L) q' t₁) := by
  simp only [translateCodeImage, bind, pure, Option.bind_eq_some_iff, Prod.exists] at h
  obtain ⟨c, q', q, h, checked⟩ := h
  split at checked <;> cases checked
  rename_i ok
  refine ⟨rfl, (translateCode_correct h hL hP run).1.imp (fun only => ?_) id⟩
  exact checkImage_answers ok ((only _).mpr rfl) (Binary.Calls.External.Enough.full _ _)

end LCC.Integration.Source
