/-
  The number of bytes of stack is no property of an executable file.

  `Source.translateAny` and `Source.translateHeapAny` get a number `N`, and
  their theorems are about processes with `N` bytes of stack. How many bytes a
  process has, is known when it starts: it depends on the limits that the user
  set and on the size of the environment. The compiler gives the same file for
  each number, so the theorems hold for all numbers at once
  (`translateAny_every`, `translateHeapAny_every`).

  `translateAny_linux` and `translateHeapAny_linux` are about the process with
  the rights to memory that Linux gives it (`LinuxPages`), so nothing is left
  that the reader has to know about `Executable.Rights`.
-/
import LCC.AArch64.LinuxPages
import LCC.AArch64.Integration.SourceHeapOverflow
import LCC.AArch64.Integration.SourceOverflow

namespace LCC.AArch64.Machine.Elf

theorem Started.mono {f : ByteArray} {M N : Nat} {s : MState} (h : Started f M s) (le : N ≤ M) : Started f N s :=
  let ⟨⟨e, he, pc, segments⟩, aligned⟩ := h
  ⟨⟨e, he, pc, fun g hg => ⟨by have := (segments g hg).1; omega, (segments g hg).2⟩⟩, aligned⟩

theorem startable_mono {f : ByteArray} {M N : Nat} (h : startable f M) (le : N ≤ M) : startable f N := by
  obtain ⟨e, he, h⟩ := (Option.any_eq_true ..).mp h
  refine (Option.any_eq_true ..).mpr ⟨e, he, ?_⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h ⊢
  exact ⟨h.1, fun g hg => by have := h.2 g hg; omega⟩

end LCC.AArch64.Machine.Elf

namespace LCC.AArch64.Pipeline

/-- Two stages that agree for all oracles give the same result. -/
theorem withOracles_same {T : Type} {o : Options} {s : Source} {t : T}
    {stage stage' : [ABI] → [CompilerOptions] → [SimplExpr.FreshIdentOracle] →
      [Selection.IfConversionHeuristic] → [Inlining.InliningOracle] →
      [Allocation.RegallocOracle] → Asmgen.Symbols → Csyntax.program → Res T}
    (h : withOracles o s stage = .ok t)
    (same : ∀ (_ : CompilerOptions) (_ : SimplExpr.FreshIdentOracle) (_ : Selection.IfConversionHeuristic)
      (_ : Inlining.InliningOracle) (_ : Allocation.RegallocOracle),
      @stage ⟨o.abi⟩ _ _ _ _ _ (symbols o s) s.program = .ok t → @stage' ⟨o.abi⟩ _ _ _ _ _ (symbols o s) s.program = .ok t) :
    withOracles o s stage' = .ok t := by
  unfold withOracles at h ⊢
  split at h
  · rename_i ok
    cases h
    simp only [same _ _ _ _ _ ok]
  · contradiction

end LCC.AArch64.Pipeline

namespace LCC.AArch64.Integration
open Smallstep Machine Expand Executable Target

variable [abi : ABI] [CompilerOptions] [SimplExpr.FreshIdentOracle]
  [Selection.IfConversionHeuristic] [RTLgen.BranchPredictionOracle] [Inlining.InliningOracle]
  [Linearize.EnumerationOracle] [Allocation.RegallocOracle]
variable {syms : Asmgen.Symbols} {M N G : Nat} {p : Csyntax.program} {q : Linear.program} {f : ByteArray} {s : MState}

theorem anyLinear_stack (h : anyLinear syms M q = .ok (f, G)) (al : N % 16 = 0) (started : Elf.Started f N s) :
    anyLinear syms N q = .ok (f, G) := by
  obtain ⟨mp, stacked, h'⟩ := bind_ok.mp h
  obtain ⟨written, free, services⟩ := anyLinear_inv h
  exact bind_ok.mpr ⟨mp, stacked, bind_ok.mpr ⟨f, linear_resize written al started, by simp only [services mp stacked, if_true, free]⟩⟩

omit [CompilerOptions] [SimplExpr.FreshIdentOracle] [Selection.IfConversionHeuristic] [RTLgen.BranchPredictionOracle]
  [Inlining.InliningOracle] [Linearize.EnumerationOracle] [Allocation.RegallocOracle] in
theorem anyHeapLinear_stack (h : anyHeapLinear syms M q = .ok (f, G)) (al : N % 16 = 0) (started : Elf.Started f N s) :
    anyHeapLinear syms N q = .ok (f, G) := by
  obtain ⟨mp, stacked, h'⟩ := bind_ok.mp h
  obtain ⟨written, free, services⟩ := anyHeapLinear_inv h
  exact bind_ok.mpr ⟨mp, stacked, bind_ok.mpr ⟨f, heap_resize written al started, by simp only [services mp stacked, if_true, free]⟩⟩

theorem anyStack_stack (h : anyStack syms M p = .ok (f, G)) (al : N % 16 = 0) (started : Elf.Started f N s) :
    anyStack syms N p = .ok (f, G) :=
  let ⟨q, lowered, h⟩ := bind_ok.mp h
  bind_ok.mpr ⟨q, lowered, anyLinear_stack h al started⟩

theorem anyHeap_stack (h : anyHeap syms M p = .ok (f, G)) (al : N % 16 = 0) (started : Elf.Started f N s) :
    anyHeap syms N p = .ok (f, G) :=
  let ⟨q, lowered, h⟩ := bind_ok.mp h
  bind_ok.mpr ⟨q, lowered, anyHeapLinear_stack h al started⟩

theorem anyStack_pages (h : anyStack syms M p = .ok (f, G)) : Elf.checkPages f :=
  let ⟨_, _, h⟩ := bind_ok.mp h
  let ⟨_, _, _, _, written⟩ := ofLinear_ok.mp (anyLinear_inv h).1
  Elf.write_pages written

theorem anyHeap_pages (h : anyHeap syms M p = .ok (f, G)) : Elf.checkPages f :=
  let ⟨_, _, h⟩ := bind_ok.mp h
  let ⟨_, _, _, _, written⟩ := ofLinearHeap_ok.mp (anyHeapLinear_inv h).1
  Elf.write_pages written

end LCC.AArch64.Integration

namespace LCC.AArch64.Integration.Source

open LCC.Integration.Source (Returns)
open LCC.Cparser Cparser.CSemantics
open Machine Smallstep Executable

variable [abi : ABI] {opts : FrontendHook.Options} {argv : List String} {M N G : Nat} {temps : Bool}
  {env : Preprocess.Env} {name source candidate : String} {c : Capture} {f : ByteArray}
  {t : Trace} {r status : Int32} {bytes : List Int32}

omit abi in
theorem ok_of_toOption {ε α : Type} {x : Except ε α} {a : α} (h : x.toOption = some a) : x = .ok a := by
  cases x <;> cases h
  rfl

/-- The compiler writes the same file for each size of the stack with which
    Linux can start it. -/
theorem translateAny_stack (h : translateAny opts argv M env name source candidate temps = some (c, f, G))
    (al : N % 16 = 0) (start : Elf.startable f (N + G)) :
    translateAny opts argv N env name source candidate temps = some (c, f, G) := by
  obtain ⟨c', scanned, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, built, eq⟩ := Option.bind_eq_some_iff.mp h
  cases eq
  obtain ⟨_, ok, built⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨_, _, built⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨⟨f', G'⟩, compiled, built⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨_, _, eq⟩ := Option.bind_eq_some_iff.mp built
  cases eq
  obtain ⟨s, started⟩ := Elf.started_exists start
  have := Pipeline.withOracles_same (stage' := fun syms p => anyStack syms N p) (ok_of_toOption compiled)
    fun _ _ _ _ _ h => anyStack_stack h al (started.mono (Nat.le_add_right N G))
  refine Option.bind_eq_some_iff.mpr ⟨_, scanned, Option.bind_eq_some_iff.mpr ⟨(f, G), ?_, rfl⟩⟩
  exact Option.bind_eq_some_iff.mpr ⟨_, ok, Option.bind_eq_some_iff.mpr ⟨(), by simp [al], Option.bind_eq_some_iff.mpr
    ⟨(f, G), by rw [this]; rfl, Option.bind_eq_some_iff.mpr ⟨(), by simp [start], rfl⟩⟩⟩⟩

theorem translateHeapAny_stack (h : translateHeapAny opts argv M env name source candidate temps = some (c, f, G))
    (al : N % 16 = 0) (start : Elf.startable f (N + G)) :
    translateHeapAny opts argv N env name source candidate temps = some (c, f, G) := by
  obtain ⟨c', scanned, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, built, eq⟩ := Option.bind_eq_some_iff.mp h
  cases eq
  obtain ⟨_, ok, built⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨_, _, built⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨⟨f', G'⟩, compiled, built⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨_, _, eq⟩ := Option.bind_eq_some_iff.mp built
  cases eq
  obtain ⟨s, started⟩ := Elf.started_exists start
  have := Pipeline.withOracles_same (stage' := fun syms p => anyHeap syms N p) (ok_of_toOption compiled)
    fun _ _ _ _ _ h => anyHeap_stack h al (started.mono (Nat.le_add_right N G))
  refine Option.bind_eq_some_iff.mpr ⟨_, scanned, Option.bind_eq_some_iff.mpr ⟨(f, G), ?_, rfl⟩⟩
  exact Option.bind_eq_some_iff.mpr ⟨_, ok, Option.bind_eq_some_iff.mpr ⟨(), by simp [al], Option.bind_eq_some_iff.mpr
    ⟨(f, G), by rw [this]; rfl, Option.bind_eq_some_iff.mpr ⟨(), by simp [start], rfl⟩⟩⟩⟩

/-- **`translateAny_correct` for all sizes of the stack.** The user need not
    know the size when the file is written. -/
theorem translateAny_every (h : translateAny opts argv M env name source candidate temps = some (c, f, G))
    (run : Returns (linked device.model temps) env name source (r, t)) (out : outcome r t = some (bytes, status)) :
    ∀ N, N % 16 = 0 → Elf.startable f (N + G) → RunsAny f N G bytes status :=
  fun _ al start => translateAny_correct (translateAny_stack h al start) run out

/-- **`translateHeapAny_correct` for all sizes of the stack.** -/
theorem translateHeapAny_every (h : translateHeapAny opts argv M env name source candidate temps = some (c, f, G))
    (run : Returns (linked deviceHeap temps) env name source (r, t)) (out : outcome r t = some (bytes, status)) :
    ∀ N, N % 16 = 0 → Elf.startable f (N + G) → RunsHeapAny f N G bytes status :=
  fun _ al start => translateHeapAny_correct (translateHeapAny_stack h al start) run out

theorem translateAny_pages (h : translateAny opts argv M env name source candidate temps = some (c, f, G)) : Elf.checkPages f := by
  obtain ⟨c', -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, built, eq⟩ := Option.bind_eq_some_iff.mp h
  cases eq
  obtain ⟨_, -, built⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨_, -, built⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨⟨f', G'⟩, compiled, built⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨_, _, eq⟩ := Option.bind_eq_some_iff.mp built
  cases eq
  exact Pipeline.withOracles_inv (ok_of_toOption compiled) fun _ _ _ _ _ h => anyStack_pages h

theorem translateHeapAny_pages (h : translateHeapAny opts argv M env name source candidate temps = some (c, f, G)) : Elf.checkPages f := by
  obtain ⟨c', -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, built, eq⟩ := Option.bind_eq_some_iff.mp h
  cases eq
  obtain ⟨_, -, built⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨_, -, built⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨⟨f', G'⟩, compiled, built⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨_, _, eq⟩ := Option.bind_eq_some_iff.mp built
  cases eq
  exact Pipeline.withOracles_inv (ok_of_toOption compiled) fun _ _ _ _ _ h => anyHeap_pages h

/-- The executable file `f` on Linux, with pages of `P` bytes. It can be
    started with `N` bytes of stack, the margin `G` and a page below them. Each
    process that starts so writes `bytes` and ends with `status`, or it writes
    the first of these bytes and then faults, since `Bad` holds: it needs more
    memory than it has. The memory from the first stack pointer to `top`
    belongs to the process too, with its arguments and environment. -/
structure Linux (f : ByteArray) (P N G : Nat) (Bad : Address → MState → Prop) (bytes : List Int32) (status : Int32) : Prop where
  starts : ∃ s, Elf.Started f (N + G + P) s
  only : ∀ s, Elf.Started f (N + G + P) s → ∀ top, s.sp.toNat ≤ top → ∀ symbols b,
    ProgramBehaves (running (Elf.pages P f N top s.sp) symbols s) b → possible_behavior writing b →
      WritesUntil (Elf.pages P f N top s.sp) symbols s (fun u => Bad s.sp u ∧ Faults (Elf.pages P f N top s.sp) u) bytes status b

/-- **From a raw C text to a process on Linux.** The text writes `bytes` and
    exits with `status`. No premise about the size of the stack, and none about the
    rights of the process but that Linux gives them page by page. -/
theorem translateAny_linux (h : translateAny opts argv M env name source candidate temps = some (c, f, G))
    (run : Returns (linked device.model temps) env name source (r, t)) (out : outcome r t = some (bytes, status))
    {P N : Nat} (page : PageSize P) (al : N % 16 = 0) (start : Elf.startable f (N + G + P)) :
    Linux f P N G (fun sp => Overflows f N (N + G) sp) bytes status where
  starts := Elf.started_exists start
  only _ started _ above symbols b hb possible :=
    (translateAny_every h run out N al (Elf.startable_mono start (Nat.le_add_right ..))).only _ (started.mono (Nat.le_add_right ..)) _
      (pages_rights (translateAny_pages h) page started above) symbols b hb possible

/-- **The same for a text that calls `malloc` and `free`.** The process may end
    in a call of `malloc` too, when its arena of one gigabyte has no room. -/
theorem translateHeapAny_linux (h : translateHeapAny opts argv M env name source candidate temps = some (c, f, G))
    (run : Returns (linked deviceHeap temps) env name source (r, t)) (out : outcome r t = some (bytes, status))
    {P N : Nat} (page : PageSize P) (al : N % 16 = 0) (start : Elf.startable f (N + G + P)) :
    Linux f P N G (fun sp => Exhausted f N (N + G) sp) bytes status where
  starts := Elf.started_exists start
  only _ started _ above symbols b hb possible :=
    (translateHeapAny_every h run out N al (Elf.startable_mono start (Nat.le_add_right ..))).only _ (started.mono (Nat.le_add_right ..)) _
      (pages_rights (translateHeapAny_pages h) page started above) symbols b hb possible

end LCC.AArch64.Integration.Source
