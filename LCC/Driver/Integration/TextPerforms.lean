/-
  The image theorems of `ObjectText` and `HeapImage` without a premise about
  the C library, for the functions of `Console.library` (`printf`, `putchar`,
  `puts`, …) with `malloc` and `free`.

  `Answers` says what the bytes do with every caller and all functions that
  obey the contract of the library. With one more check on the imports of
  the file (`shareable`), machine's `Answers.allocator` gives functions that
  obey it, for every caller with an aligned stack and every arena of free
  memory. So the bytes do return the result of the text with its events, or
  the arena was too small for a call of `malloc` (`Performs`). For functions
  that write memory, see `translateWriterImage_performs`.
-/
import LCC.Driver.Integration.WriterImage

namespace LCC.Integration.Source

open Cparser
open CSemantics.Objects (Console.library)
open AsmexpandProof.Open (meaning)
open Binary.Calls (Image Image.parts Image.imports Answers Performs shareable)

variable {opts : Pipeline.Options} {env : Preprocess.Env}
  {name source candidate : String} {exe : ByteArray} {i : Image} {t : Trace} {r : Int32} {temps : Bool}

/-- What holds with all functions that obey the contract holds with some. -/
theorem Performs.console {depth : Nat} {pcs : List Nat}
    (all : Answers (meaning Console.library) i.parts depth pcs t r) (hi : shareable i.imports = true) :
    Performs (meaning Console.library) i.parts depth pcs t r :=
  fun _ _ caller aligned _ _ new flags => all.allocator hi caller aligned new flags

/-- **From raw text to machine code, without a run and without a premise
    about the C library**, for units with a static bound on the stack. -/
theorem translateImageRaw_performs (h : translateImageRaw opts env name source candidate exe temps = some i)
    (hi : shareable i.imports = true)
    (run : Returns (linked Console.library.model temps) env name source (r, t)) :
    i.exe = exe ∧ ∃ pcs, Answers (meaning Console.library) i.parts stackDepth pcs t r ∧
      Performs (meaning Console.library) i.parts stackDepth pcs t r := by
  obtain ⟨same, pcs, all⟩ := translateImageRaw_correct h honest_console plain_console run
  exact ⟨same, pcs, all, Performs.console all hi⟩

/-- The same with `malloc`, for units that do not import `free`. -/
theorem translateHeapImageStatic_performs
    (h : translateHeapImageStatic opts env name source candidate exe temps = some i)
    (hi : shareable i.imports = true)
    (run : Returns (linked (CSemantics.Objects.heap Console.library.model) temps) env name source (r, t)) :
    i.exe = exe ∧ ∃ pcs, Answers (meaning Console.library) i.parts stackDepth pcs t r ∧
      Performs (meaning Console.library) i.parts stackDepth pcs t r := by
  obtain ⟨same, pcs, all⟩ := translateHeapImageStatic_correct h honest_console plain_console run
  exact ⟨same, pcs, all, Performs.console all hi⟩

/-- The same after one run of the expanded Asm, with `malloc` and `free` and
    without a static bound on the stack. -/
theorem translateHeapImageWith_performs {fuel depth : Nat}
    (h : translateHeapImageWith Console.library opts env name source candidate exe fuel temps = some (i, depth))
    (hi : shareable i.imports = true)
    (run : Returns (linked (CSemantics.Objects.heap Console.library.model) temps) env name source (r, t)) :
    i.exe = exe ∧ ∃ pcs, Answers (meaning Console.library) i.parts depth pcs t r ∧
      Performs (meaning Console.library) i.parts depth pcs t r := by
  obtain ⟨same, pcs, all⟩ := translateHeapImageWith_correct h honest_console plain_console run
  exact ⟨same, pcs, all, Performs.console all hi⟩

end LCC.Integration.Source
