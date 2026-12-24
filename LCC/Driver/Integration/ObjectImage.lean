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
open Cfrontend.C2CProof.Objects (Plain)
open AsmexpandProof.Open (meaning)
open Binary.Calls (Image Image.parts Answers checkImageWith)

variable {L : Library} {opts : Pipeline.Options} {fuel asmFuel : Nat} {env : Preprocess.Env}
  {name source candidate : String} {exe : ByteArray} {i : Image} {depth : Nat} {t : Trace} {r : Int32}

/-- The compiler with all checks, and the check of an image. `candidate` is
    the transcript of the preprocessor that the compiler reads. The result
    has the image with its expanded Asm program and symbol names, the exit
    value, the events and the stack depth. -/
def compileImage (L : Library) (opts : Pipeline.Options) (fuel asmFuel : Nat) (env : Preprocess.Env)
    (name source candidate : String) (exe : ByteArray) : Option (Image × Int32 × Trace × Nat) := do
  let (c, r, t) ← read (linked L.model) opts fuel env name source candidate
  let (q, _) ← compileWideExpanded L opts name c asmFuel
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
theorem compileImage_correct (hP : Plain L.model)
    (h : compileImage L opts fuel asmFuel env name source candidate exe = some (i, r, t, depth)) :
    i.exe = exe ∧ (∀ b, LinkedBehavior L.model env name source b ↔ b = .Terminates t r) ∧
    ∃ pcs, Answers (meaning L) i.parts depth pcs t r := by
  simp only [compileImage, bind, pure, Option.bind_eq_some_iff, Prod.exists] at h
  obtain ⟨c, r', t', h, q', q, compiled, d, checked, eq⟩ := h
  cases eq
  have input := read_sound h
  obtain ⟨_, _, _, _, asm⟩ :=
    compileWideExpanded_behaviors input.execution hP ⟨fuel, input.typed⟩ compiled
  refine ⟨rfl, fun b => ⟨?_, fun eq => ⟨r, t, input.sourceReturn, eq⟩⟩,
    Binary.Calls.checkImageWith_terminates checked ((asm _).mpr rfl)⟩
  rintro ⟨v, u, hv, rfl⟩
  cases hv.unique input.sourceReturn
  rfl

/-- Callers exist, for every load address below 2^45 unless the image has
    absolute addresses. -/
theorem compileImage_inhabited
    (h : compileImage L opts fuel asmFuel env name source candidate exe = some (i, r, t, depth))
    {bias sp ra : Nat} (still : i.parts.fixed → bias = 0) (low : bias ≤ 2^45) (room : 2^46 + depth ≤ sp)
    (high : sp + 8 < 2^64) (hra : ra < 2^64) (s : Binary.Calls.State) :
    ∃ s', Binary.Calls.Caller i.parts bias depth s' ∧ Binary.Calls.Framed sp ra s s' := by
  simp only [compileImage, bind, pure, Option.bind_eq_some_iff, Prod.exists] at h
  obtain ⟨_, _, _, _, _, _, _, _, checked, eq⟩ := h
  cases eq
  exact Binary.Calls.checkImageWith_inhabited checked still low room high hra s

/-- An instance without a premise, with the console functions. -/
theorem compileConsoleImage_correct
    (h : compileImage CSemantics.Objects.Console.library opts fuel asmFuel env name source candidate exe =
      some (i, r, t, depth)) :
    i.exe = exe ∧
    (∀ b, LinkedBehavior CSemantics.Objects.Console.model env name source b ↔ b = .Terminates t r) ∧
    ∃ pcs, Answers (meaning CSemantics.Objects.Console.library) i.parts depth pcs t r :=
  compileImage_correct plain_console h

end LCC.Integration.Source
