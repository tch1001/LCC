/-
  From a raw source text to a loaded file.

  The theorems of `TextPerforms` and `WriterImage` speak about a `Caller`: a
  state in which the functions, constants and variables of the image are in
  memory as the tables of the checker say. Machine's `Booted` says the same
  in terms of the file: its segments are mapped at a load bias, RIP is at the
  symbol `main`, and there is room below RSP. `Starts` is the conclusion for
  all such states with an aligned stack and an arena of free memory: there
  are external functions which obey the contract of the library, and with
  them the bytes run to the return address of the caller of `main` with the
  events and the result of the text, or up to a call of `malloc` for which
  the arena is too small.

  So what is left as a premise is: the checks accepted the text with the
  output of the compiler and the linked file, the imports of the file can be
  served together, and the text returns.
-/
import LCC.Driver.Integration.TextPerforms
import LCC.X86.Binary.Calls.Loader

namespace LCC.Integration.Source

open Cparser
open CSemantics.Objects (Console.library Strings.console)
open AsmexpandProof (Raw.Step Strict.Step Strict.terminates_of_write Strict.star_of_write Open.change start)
open AsmexpandProof.Open (meaning)
open AsmexpandProof.Heap (terminates_raw star_raw)
open AsmexpandProof.Static (marks)
open Binary (word)
open Binary.Calls (Image Image.parts Image.imports Starts Launches Booted Arena State rsp segments shareable composable
  checkImageRaw_starts checkImageRawWith_starts checkImageWrites_starts checkImageRaw_bootable
  checkImageServed_bootable checkImageRaw_launches checkImageRawWith_launches checkImageWrites_launches)
open Binary.Calls.External (survey_sound)

variable {opts : Pipeline.Options} {env : Preprocess.Env}
  {name source candidate : String} {exe : ByteArray} {i : Image} {t : Trace} {r : Int32} {temps : Bool}

/-- **From raw text to a loaded file, without a run**, for units with a
    static bound on the stack that call `printf`, `putchar`, `puts`, … -/
theorem translateImageRaw_starts (h : translateImageRaw opts env name source candidate exe temps = some i)
    (hi : shareable i.imports = true)
    (run : Returns (linked Console.library.model temps) env name source (r, t)) :
    i.exe = exe ∧ ∃ pcs, Starts (meaning Console.library) i stackDepth pcs t r := by
  simp only [translateImageRaw, bind, pure, Option.bind_eq_some_iff, Prod.exists] at h
  obtain ⟨c, p', q', q, h, checked⟩ := h
  split at checked <;> cases checked
  rename_i ok
  exact ⟨rfl, checkImageRaw_starts ok hi
    (((translateRaw_correct h honest_console plain_console run).1 _).mpr rfl)
    (Binary.Calls.External.Enough.full _ _ _)⟩

/-- **After one run of the expanded Asm**, for units in which an access
    through a pointer cannot be bounded without it. The stack that the run
    needed is `depth`. As in `translateImageWith_correct`, the conclusion has
    the case that the expanded Asm runs out of the stack of CompCert's Asm
    after a part of the events; `translateHeapImageWith_starts` excludes it
    with a second check. -/
theorem translateImageWith_starts {fuel depth : Nat}
    (h : translateImageWith Console.library opts env name source candidate exe fuel temps = some (i, depth))
    (hi : shareable i.imports = true)
    (run : Returns (linked Console.library.model temps) env name source (r, t)) :
    i.exe = exe ∧ ((∃ pcs, Starts (meaning Console.library) i depth pcs t r) ∨
      ∃ p' t₁ t₂, t = t₁ ++ t₂ ∧
        AsmexpandProof.Raw.Overflows (meaning Console.library) (marks p') i.program t₁) := by
  simp only [translateImageWith, bind, pure, Option.bind_eq_some_iff, Prod.exists] at h
  obtain ⟨c, p', q', q, h, d, checked, eq⟩ := h
  cases eq
  refine ⟨rfl, (translateCodeRaw_correct h honest_console plain_console run).1.imp (fun only => ?_)
    fun over => ⟨p', over⟩⟩
  exact checkImageRawWith_starts checked hi ((only _).mpr rfl)

/-- The same with `malloc`, for units that do not import `free`. -/
theorem translateHeapImageStatic_starts
    (h : translateHeapImageStatic opts env name source candidate exe temps = some i)
    (hi : shareable i.imports = true)
    (run : Returns (linked (CSemantics.Objects.heap Console.library.model) temps) env name source (r, t)) :
    i.exe = exe ∧ ∃ pcs, Starts (meaning Console.library) i stackDepth pcs t r := by
  simp only [translateHeapImageStatic, bind, pure, Option.bind_eq_some_iff, Prod.exists] at h
  obtain ⟨c, p', q', q, h, checked⟩ := h
  split at checked <;> cases checked
  rename_i ok
  obtain ⟨ok, no⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨rfl, ?_⟩
  rcases terminates_raw (((translateHeap_correct h honest_console plain_console run).1 _).mpr rfl) with
    runs | ⟨s, t', u, start, star, bad⟩
  · exact checkImageRaw_starts ok hi runs (Binary.Calls.External.Enough.full _ _ _)
  · exact absurd bad (freeless_uses no u)

/-- The same after one run of the expanded Asm, with `malloc` and `free` and
    without a static bound on the stack. -/
theorem translateHeapImageWith_starts {fuel depth : Nat}
    (h : translateHeapImageWith Console.library opts env name source candidate exe fuel temps = some (i, depth))
    (hi : shareable i.imports = true)
    (run : Returns (linked (CSemantics.Objects.heap Console.library.model) temps) env name source (r, t)) :
    i.exe = exe ∧ ∃ pcs, Starts (meaning Console.library) i depth pcs t r := by
  simp only [translateHeapImageWith, bind, pure, Option.bind_eq_some_iff, Prod.exists] at h
  obtain ⟨c, p', q', q, h, d, checked, d', good, eq⟩ := h
  cases eq
  refine ⟨rfl, ?_⟩
  have never : ∀ {s t' u}, start q' = some s →
      Smallstep.Star (Raw.Step (meaning Console.library) (marks p')) (Genv.globalenv q') s t' u →
        lost q' u = false :=
    fun start star => by simpa using (survey_sound good).2 _ ⟨_, _, start, star⟩
  rcases (translateHeapCode_correct h honest_console plain_console run).1 with
    only | ⟨t₁, t₂, _, s, u, start, star, full⟩
  · rcases terminates_raw ((only _).mpr rfl) with runs | ⟨s, t', u, start, star, bad⟩
    · exact checkImageRawWith_starts checked hi runs
    · simpa [lost, misused_iff.mpr bad] using never start star
  · rcases star_raw star with star | ⟨t', v, star, bad⟩
    · simpa [lost, exhausted_of full] using never start star
    · simpa [lost, misused_iff.mpr bad] using never start star

/-- **From raw text to a loaded file, with functions that write memory**
    (`memcpy`, `strcpy`, `sprintf`, … of `Strings.console`), `malloc` and
    `free`, after one run of the expanded Asm. -/
theorem translateWriterImage_starts {fuel depth : Nat}
    (h : translateWriterImage Strings.console opts env name source candidate exe fuel temps = some (i, depth))
    (hi : composable i.imports = true)
    (run : Returns (linked (CSemantics.Objects.heap Strings.console.model) temps) env name source (r, t)) :
    i.exe = exe ∧ ∃ pcs, Starts (.writes Strings.console) i depth pcs t r := by
  simp only [translateWriterImage, bind, pure, Option.bind_eq_some_iff, Prod.exists] at h
  obtain ⟨c, p', q', q, h, d, checked, d', good, eq⟩ := h
  cases eq
  refine ⟨rfl, ?_⟩
  have never : ∀ {s t' u}, start q' = some s →
      Smallstep.Star (Strict.Step (Open.change Strings.console) (marks p')) (Genv.globalenv q') s t' u →
        lost q' u = false :=
    fun start star => by simpa using (survey_sound good).2 _ ⟨_, _, start, star⟩
  rcases (translateHeapCode_writer h honest_strings plain_strings run).1 with
    only | ⟨t₁, t₂, _, s, u, start, star, full⟩
  · rcases Strict.terminates_of_write ((only _).mpr rfl) with runs | ⟨s, t', u, start, star, bad⟩
    · exact checkImageWrites_starts checked hi runs
    · simpa [lost, misused_iff.mpr bad] using never start star
  · rcases Strict.star_of_write star with star | ⟨t', v, star, bad⟩
    · simpa [lost, exhausted_of full] using never start star
    · simpa [lost, misused_iff.mpr bad] using never start star

/-! ## The premise of `Starts` can be met

For an accepted image there is a state after loading, with an aligned stack
at any address `sp` above 2^46 and an arena of any size above it. A file of
type ET_EXEC is not moved. -/

theorem translateImageRaw_bootable (h : translateImageRaw opts env name source candidate exe temps = some i)
    {bias depth sp A N : Nat} (still : word i.exe 16 2 = 2 → bias = 0) (low : bias ≤ 2^45)
    (below : ∀ g ∈ segments i.exe, bias + g.addr + g.size ≤ sp - depth) (room : 2^46 + depth ≤ sp)
    (above : sp + 8 ≤ A) (size : 16 ≤ N) (high : A + N < 2^64) (s : State) :
    ∃ s', Booted i bias depth s' ∧ Arena i.parts bias depth A N s' ∧ (s'.regs rsp).toNat = sp := by
  simp only [translateImageRaw, bind, pure, Option.bind_eq_some_iff, Prod.exists] at h
  obtain ⟨c, p', q', q, h, checked⟩ := h
  split at checked <;> cases checked
  rename_i ok
  exact checkImageRaw_bootable ok still low below room above size high s

theorem translateWriterImage_bootable {W : CSemantics.Objects.Writer} {fuel k : Nat}
    (h : translateWriterImage W opts env name source candidate exe fuel temps = some (i, k))
    {bias depth sp A N : Nat} (still : word i.exe 16 2 = 2 → bias = 0) (low : bias ≤ 2^45)
    (below : ∀ g ∈ segments i.exe, bias + g.addr + g.size ≤ sp - depth) (room : 2^46 + depth ≤ sp)
    (above : sp + 8 ≤ A) (size : 16 ≤ N) (high : A + N < 2^64) (s : State) :
    ∃ s', Booted i bias depth s' ∧ Arena i.parts bias depth A N s' ∧ (s'.regs rsp).toNat = sp := by
  simp only [translateWriterImage, bind, pure, Option.bind_eq_some_iff, Prod.exists] at h
  obtain ⟨c, p', q', q, h, d, checked, d', good, eq⟩ := h
  cases eq
  exact checkImageServed_bootable checked still low below room above size high s

/-! ## The same without the word `Arena`

`Starts` asks for an `Arena`, which speaks of the tables of the checker.
Machine's `Launches` asks instead, in terms of the file and the first state:
a region `[A, A + N)` of at least 16 bytes, with `A + 16` in its first word,
apart from the segments of the file and from the stack region. The theorems
above hold with it; the proofs are the same up to the last step. -/

/-- No run by the checker; `printf`, `putchar`, `puts`, … -/
theorem translateImageRaw_launches (h : translateImageRaw opts env name source candidate exe temps = some i)
    (hi : shareable i.imports = true)
    (run : Returns (linked Console.library.model temps) env name source (r, t)) :
    i.exe = exe ∧ ∃ pcs, Launches (meaning Console.library) i stackDepth pcs t r := by
  simp only [translateImageRaw, bind, pure, Option.bind_eq_some_iff, Prod.exists] at h
  obtain ⟨c, p', q', q, h, checked⟩ := h
  split at checked <;> cases checked
  rename_i ok
  exact ⟨rfl, checkImageRaw_launches ok hi
    (((translateRaw_correct h honest_console plain_console run).1 _).mpr rfl)
    (Binary.Calls.External.Enough.full _ _ _)⟩

/-- After one run of the expanded Asm; the case of a stack overflow of the
    expanded Asm is left, as in `translateImageWith_starts`. -/
theorem translateImageWith_launches {fuel depth : Nat}
    (h : translateImageWith Console.library opts env name source candidate exe fuel temps = some (i, depth))
    (hi : shareable i.imports = true)
    (run : Returns (linked Console.library.model temps) env name source (r, t)) :
    i.exe = exe ∧ ((∃ pcs, Launches (meaning Console.library) i depth pcs t r) ∨
      ∃ p' t₁ t₂, t = t₁ ++ t₂ ∧
        AsmexpandProof.Raw.Overflows (meaning Console.library) (marks p') i.program t₁) := by
  simp only [translateImageWith, bind, pure, Option.bind_eq_some_iff, Prod.exists] at h
  obtain ⟨c, p', q', q, h, d, checked, eq⟩ := h
  cases eq
  refine ⟨rfl, (translateCodeRaw_correct h honest_console plain_console run).1.imp (fun only => ?_)
    fun over => ⟨p', over⟩⟩
  exact checkImageRawWith_launches checked hi ((only _).mpr rfl)

/-- With `malloc`, without `free`, no run by the checker. -/
theorem translateHeapImageStatic_launches
    (h : translateHeapImageStatic opts env name source candidate exe temps = some i)
    (hi : shareable i.imports = true)
    (run : Returns (linked (CSemantics.Objects.heap Console.library.model) temps) env name source (r, t)) :
    i.exe = exe ∧ ∃ pcs, Launches (meaning Console.library) i stackDepth pcs t r := by
  simp only [translateHeapImageStatic, bind, pure, Option.bind_eq_some_iff, Prod.exists] at h
  obtain ⟨c, p', q', q, h, checked⟩ := h
  split at checked <;> cases checked
  rename_i ok
  obtain ⟨ok, no⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨rfl, ?_⟩
  rcases terminates_raw (((translateHeap_correct h honest_console plain_console run).1 _).mpr rfl) with
    runs | ⟨s, t', u, start, star, bad⟩
  · exact checkImageRaw_launches ok hi runs (Binary.Calls.External.Enough.full _ _ _)
  · exact absurd bad (freeless_uses no u)

/-- With `malloc` and `free`, after one run; no case of an overflow. -/
theorem translateHeapImageWith_launches {fuel depth : Nat}
    (h : translateHeapImageWith Console.library opts env name source candidate exe fuel temps = some (i, depth))
    (hi : shareable i.imports = true)
    (run : Returns (linked (CSemantics.Objects.heap Console.library.model) temps) env name source (r, t)) :
    i.exe = exe ∧ ∃ pcs, Launches (meaning Console.library) i depth pcs t r := by
  simp only [translateHeapImageWith, bind, pure, Option.bind_eq_some_iff, Prod.exists] at h
  obtain ⟨c, p', q', q, h, d, checked, d', good, eq⟩ := h
  cases eq
  refine ⟨rfl, ?_⟩
  have never : ∀ {s t' u}, start q' = some s →
      Smallstep.Star (Raw.Step (meaning Console.library) (marks p')) (Genv.globalenv q') s t' u →
        lost q' u = false :=
    fun start star => by simpa using (survey_sound good).2 _ ⟨_, _, start, star⟩
  rcases (translateHeapCode_correct h honest_console plain_console run).1 with
    only | ⟨t₁, t₂, _, s, u, start, star, full⟩
  · rcases terminates_raw ((only _).mpr rfl) with runs | ⟨s, t', u, start, star, bad⟩
    · exact checkImageRawWith_launches checked hi runs
    · simpa [lost, misused_iff.mpr bad] using never start star
  · rcases star_raw star with star | ⟨t', v, star, bad⟩
    · simpa [lost, exhausted_of full] using never start star
    · simpa [lost, misused_iff.mpr bad] using never start star

/-- With functions that write memory, `malloc` and `free`, after one run. -/
theorem translateWriterImage_launches {fuel depth : Nat}
    (h : translateWriterImage Strings.console opts env name source candidate exe fuel temps = some (i, depth))
    (hi : composable i.imports = true)
    (run : Returns (linked (CSemantics.Objects.heap Strings.console.model) temps) env name source (r, t)) :
    i.exe = exe ∧ ∃ pcs, Launches (.writes Strings.console) i depth pcs t r := by
  simp only [translateWriterImage, bind, pure, Option.bind_eq_some_iff, Prod.exists] at h
  obtain ⟨c, p', q', q, h, d, checked, d', good, eq⟩ := h
  cases eq
  refine ⟨rfl, ?_⟩
  have never : ∀ {s t' u}, start q' = some s →
      Smallstep.Star (Strict.Step (Open.change Strings.console) (marks p')) (Genv.globalenv q') s t' u →
        lost q' u = false :=
    fun start star => by simpa using (survey_sound good).2 _ ⟨_, _, start, star⟩
  rcases (translateHeapCode_writer h honest_strings plain_strings run).1 with
    only | ⟨t₁, t₂, _, s, u, start, star, full⟩
  · rcases Strict.terminates_of_write ((only _).mpr rfl) with runs | ⟨s, t', u, start, star, bad⟩
    · exact checkImageWrites_launches checked hi runs
    · simpa [lost, misused_iff.mpr bad] using never start star
  · rcases Strict.star_of_write star with star | ⟨t', v, star, bad⟩
    · simpa [lost, exhausted_of full] using never start star
    · simpa [lost, misused_iff.mpr bad] using never start star

end LCC.Integration.Source
