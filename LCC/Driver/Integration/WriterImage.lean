/-
  From a raw source text to the bytes of a linked image, for units that call
  functions which write memory, such as `memcpy` and `strcpy`, and also
  `malloc` and `free`.

  The functions are a parameter of the theorem (`W`). In the source, W says
  what they do, and in the machine they are code of the environment with a
  contract about argument words and bytes (`Obeys`). One run of the expanded
  Asm is part of the check. It shows that accesses through pointers and the
  writes of the functions stay in the data of the program, that `free` gets
  the start of a block, and that the stack suffices.
-/
import LCC.Driver.Integration.HeapImage
import LCC.Driver.Integration.ObjectWriter
import LCC.X86.Binary.Calls.Perform

namespace LCC.Integration.Source

open Cparser
open CSemantics.Objects (Writer Strings.console)
open Cfrontend.C2CProof.Objects (Plain)
open AsmexpandProof (Strict.Step Strict.terminates_of_write Strict.star_of_write Open.change start)
open AsmexpandProof.Static (marks)
open Binary.Calls (Image Image.parts Image.imports Answers Performs composable checkImageWrites checkImageWrites_terminates)
open Binary.Calls.External (survey survey_sound)

variable {W : Writer} {opts : Pipeline.Options} {env : Preprocess.Env}
  {name source candidate : String} {exe : ByteArray} {i : Image} {t : Trace} {r : Int32} {temps : Bool}

/-- The checks of `translateHeapCode`, which know nothing about the
    functions, and the check of the image with one run of at most `fuel`
    steps. The second part of the result is the depth of its stack. -/
def translateWriterImage (W : Writer) (opts : Pipeline.Options) (env : Preprocess.Env)
    (name source candidate : String) (exe : ByteArray) (fuel : Nat) (temps : Bool := false) :
    Option (Image × Nat) := do
  let (c, p', q, _) ← translateHeapCode opts env name source candidate temps
  let names := Binary.names (withImports c.tr (importsOf c.tr)).c2cState.atoms
  let depth ← checkImageWrites W (marks p') names q exe fuel
  let _ ← survey (fun s => !lost q s) (.writes W) q fuel (marks p')
  return (⟨names, q, exe⟩, depth)

/-- **From raw text to machine code, with functions that read and write
    memory.** If the text returns `r` with the events `t`, then the machine
    code of the image has these events and this result for every caller, load
    address and undefined flag, with all functions that obey the contract of
    `W` (`Answers`). There a call of `malloc` can return a null pointer, and
    then nothing more is claimed. -/
theorem translateWriterImage_correct {fuel depth : Nat}
    (h : translateWriterImage W opts env name source candidate exe fuel temps = some (i, depth))
    (hW : HonestModel W.model) (hP : Plain W.model)
    (run : Returns (linked (Cparser.CSemantics.Objects.heap W.model) temps) env name source (r, t)) :
    i.exe = exe ∧ ∃ pcs, Answers (.writes W) i.parts depth pcs t r := by
  simp only [translateWriterImage, bind, pure, Option.bind_eq_some_iff, Prod.exists] at h
  obtain ⟨c, p', q', q, h, d, checked, d', good, eq⟩ := h
  cases eq
  refine ⟨rfl, ?_⟩
  have never : ∀ {s t' u}, start q' = some s →
      Smallstep.Star (Strict.Step (Open.change W) (marks p')) (Genv.globalenv q') s t' u → lost q' u = false :=
    fun start star => by simpa using (survey_sound good).2 _ ⟨_, _, start, star⟩
  rcases (translateHeapCode_writer h hW hP run).1 with only | ⟨t₁, t₂, _, s, u, start, star, full⟩
  · rcases Strict.terminates_of_write ((only _).mpr rfl) with runs | ⟨s, t', u, start, star, bad⟩
    · exact checkImageWrites_terminates checked runs
    · simpa [lost, misused_iff.mpr bad] using never start star
  · rcases Strict.star_of_write star with star | ⟨t', v, star, bad⟩
    · simpa [lost, exhausted_of full] using never start star
    · simpa [lost, misused_iff.mpr bad] using never start star

/-- The theorem for the functions of `string.h`, `stdio.h` and `stdlib.h` in
    `Strings.console`. Nothing about them is left to show here but that the C
    library obeys their contract. -/
theorem translateWriterImage_strings {fuel depth : Nat}
    (h : translateWriterImage Strings.console opts env name source candidate exe fuel temps = some (i, depth))
    (run : Returns (linked (Cparser.CSemantics.Objects.heap Strings.console.model) temps) env name source (r, t)) :
    i.exe = exe ∧ ∃ pcs, Answers (.writes Strings.console) i.parts depth pcs t r :=
  translateWriterImage_correct h honest_strings plain_strings run

/-- **Without an assumption about the C library.** If the file also imports
    each function under one signature, then for every caller with an aligned
    stack and every arena of free memory there are functions that obey the
    contract, and with them the bytes return `r` with the events `t`, unless
    the arena was too small for a call of `malloc` (`Performs`). -/
theorem translateWriterImage_performs {fuel depth : Nat}
    (h : translateWriterImage Strings.console opts env name source candidate exe fuel temps = some (i, depth))
    (hi : composable i.imports = true)
    (run : Returns (linked (Cparser.CSemantics.Objects.heap Strings.console.model) temps) env name source (r, t)) :
    i.exe = exe ∧ ∃ pcs, Answers (.writes Strings.console) i.parts depth pcs t r ∧
      Performs (.writes Strings.console) i.parts depth pcs t r := by
  obtain ⟨same, pcs, all⟩ := translateWriterImage_strings h run
  exact ⟨same, pcs, all, fun _ _ caller aligned _ _ new flags => all.strings hi caller aligned new flags⟩

end LCC.Integration.Source
