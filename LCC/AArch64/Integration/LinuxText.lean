/-
  From a raw C text to the process that Linux makes.

  `translateAny_signal` and `translateHeapAny_signal` are about a process whose
  rights are those of the file and of the stack (`Elf.pages`), and they have
  the premise `Elf.startable`, a check of the file. A process on Linux has more
  memory than that: the kernel maps the vDSO and its data. And each file that
  the compiler writes can be started (`Elf.starts` of `LinuxPages`).

  `translateAny_process` and `translateHeapAny_process` say the same for the
  rights `Elf.linux`: the pages of the file, the stack, and any `other` memory
  that is not at address 0 and not just below the stack (`Aside`). In place of
  the check of the file they have a bound: the stack, the margin and a page
  are at most `2 ^ 46` bytes.

  `translateExecutable_process` and `translateHeapExecutable_process` are the
  same step for texts with a static bound for the stack. There the process
  does exactly what the text does, whatever else the kernel has mapped.
-/
import LCC.AArch64.Integration.Signal

namespace LCC.AArch64.Machine.Elf

/-- A file that passed the two checks of the writer can be started with any
    stack of at most `2 ^ 46` bytes. -/
theorem startable_of_room {f : ByteArray} {N : Nat} (pages : checkPages f = true) (room : checkRoom f = true)
    (le : N ≤ 2 ^ 46) : startable f N = true := by
  cases he : parse f with
  | none => rw [checkPages, he] at pages; contradiction
  | some e =>
    rw [checkPages, he] at pages
    rw [checkRoom, he] at room
    simp only [Option.any_some, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at pages room
    rw [startable, he]
    simp only [Option.any_some, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    exact ⟨pages.2.imp fun h => h.imp (fun h => by omega) (fun h => by omega), fun g hg => by have := room g hg; omega⟩

end LCC.AArch64.Machine.Elf

namespace LCC.AArch64.Integration
open Smallstep Machine Expand Executable Target

variable [abi : ABI] [CompilerOptions] [SimplExpr.FreshIdentOracle]
  [Selection.IfConversionHeuristic] [RTLgen.BranchPredictionOracle] [Inlining.InliningOracle]
  [Linearize.EnumerationOracle] [Allocation.RegallocOracle]
variable {syms : Asmgen.Symbols} {M G : Nat} {p : Csyntax.program} {f : ByteArray}

theorem anyStack_room (h : anyStack syms M p = .ok (f, G)) : Elf.checkRoom f :=
  let ⟨_, _, h⟩ := bind_ok.mp h
  let ⟨_, _, _, _, written⟩ := ofLinear_ok.mp (anyLinear_inv h).1
  Elf.write_room written

theorem anyHeap_room (h : anyHeap syms M p = .ok (f, G)) : Elf.checkRoom f :=
  let ⟨_, _, h⟩ := bind_ok.mp h
  let ⟨_, _, _, _, written⟩ := ofLinearHeap_ok.mp (anyHeapLinear_inv h).1
  Elf.write_room written

end LCC.AArch64.Integration

namespace LCC.AArch64.Integration.Source

open LCC.Integration.Source (Returns)
open LCC.Cparser Cparser.CSemantics
open Machine Smallstep Executable

/-- The executable file `f` in a process on Linux, with pages of `P` bytes,
    `N` bytes of stack and the margin `G`. Linux can start it. Each process
    that starts so, whatever else the kernel has mapped (`other`, see `Aside`),
    writes `bytes` and ends with `status`, or it writes the first of these
    bytes and then an instruction accesses memory to which the process has no
    right, in a state `Bad`. Linux ends the process with a signal then. -/
structure OnLinux (f : ByteArray) (P N G : Nat) (Bad : Address → MState → Prop) (bytes : List Int32)
    (status : Int32) : Prop where
  starts : ∃ s, Elf.Started f (N + G + P) s
  only : ∀ s, Elf.Started f (N + G + P) s → ∀ top, s.sp.toNat ≤ top → ∀ other, Aside N G s.sp other → ∀ symbols b,
    ProgramBehaves (running (Elf.linux P f N top s.sp other) symbols s) b → possible_behavior writing b →
      WritesUntil (Elf.linux P f N top s.sp other) symbols s
        (fun u => Bad s.sp u ∧ ¬ Allowed (Elf.linux P f N top s.sp other) u) bytes status b

variable [abi : ABI] {opts : FrontendHook.Options} {argv : List String} {M G : Nat} {temps : Bool}
  {env : Preprocess.Env} {name source candidate : String} {c : Capture} {f : ByteArray}
  {t : Trace} {r status : Int32} {bytes : List Int32}

theorem translateAny_room (h : translateAny opts argv M env name source candidate temps = some (c, f, G)) : Elf.checkRoom f := by
  obtain ⟨c', -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, built, eq⟩ := Option.bind_eq_some_iff.mp h
  cases eq
  obtain ⟨_, -, built⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨_, -, built⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨⟨f', G'⟩, compiled, built⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨_, _, eq⟩ := Option.bind_eq_some_iff.mp built
  cases eq
  exact Pipeline.withOracles_inv (ok_of_toOption compiled) fun _ _ _ _ _ h => anyStack_room h

theorem translateHeapAny_room (h : translateHeapAny opts argv M env name source candidate temps = some (c, f, G)) : Elf.checkRoom f := by
  obtain ⟨c', -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, built, eq⟩ := Option.bind_eq_some_iff.mp h
  cases eq
  obtain ⟨_, -, built⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨_, -, built⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨⟨f', G'⟩, compiled, built⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨_, _, eq⟩ := Option.bind_eq_some_iff.mp built
  cases eq
  exact Pipeline.withOracles_inv (ok_of_toOption compiled) fun _ _ _ _ _ h => anyHeap_room h

/-- Linux can start each file that `translateAny` writes, with any stack of at
    most `2 ^ 46` bytes. -/
theorem translateAny_startable (h : translateAny opts argv M env name source candidate temps = some (c, f, G))
    {N : Nat} (le : N ≤ 2 ^ 46) : Elf.startable f N :=
  Elf.startable_of_room (translateAny_pages h) (translateAny_room h) le

theorem translateHeapAny_startable (h : translateHeapAny opts argv M env name source candidate temps = some (c, f, G))
    {N : Nat} (le : N ≤ 2 ^ 46) : Elf.startable f N :=
  Elf.startable_of_room (translateHeapAny_pages h) (translateHeapAny_room h) le

/-- **From a raw C text to the process that Linux makes.** The text writes
    `bytes` and exits with `status`. The process writes the same and exits
    with the same status, or it writes the first of these bytes and then an
    instruction accesses memory below its stack, to which it has no right. No
    premise about the stack that the program needs, about the rights of the
    process or about the file: the compiler has written it, and the process has
    at most `2 ^ 46` bytes of stack. -/
theorem translateAny_process (h : translateAny opts argv M env name source candidate temps = some (c, f, G))
    (run : Returns (linked device.model temps) env name source (r, t)) (out : outcome r t = some (bytes, status))
    {P N : Nat} (page : PageSize P) (al : N % 16 = 0) (le : N + G + P ≤ 2 ^ 46) :
    OnLinux f P N G (fun sp => Overflows f N (N + G) sp) bytes status where
  starts := Elf.started_exists (translateAny_startable h le)
  only s started _ above _ aside symbols b hb possible :=
    have rights := linux_rights (translateAny_pages h) page started above aside
    ((translateAny_every h run out N al (translateAny_startable h (Nat.le_trans (Nat.le_add_right ..) le))).only s
      (started.mono (Nat.le_add_right ..)) _ rights symbols b hb possible).weaken
      fun _ bad => ⟨bad.1, rights.overflows_access bad.1⟩

/-- **The same for a text that calls `malloc` and `free`.** The access is
    below the stack, or it is the store at address 0 with which `malloc` ends
    the process when its arena has no room. -/
theorem translateHeapAny_process (h : translateHeapAny opts argv M env name source candidate temps = some (c, f, G))
    (run : Returns (linked deviceHeap temps) env name source (r, t)) (out : outcome r t = some (bytes, status))
    {P N : Nat} (page : PageSize P) (al : N % 16 = 0) (le : N + G + P ≤ 2 ^ 46) :
    OnLinux f P N G (fun sp => Exhausted f N (N + G) sp) bytes status where
  starts := Elf.started_exists (translateHeapAny_startable h le)
  only s started _ above _ aside symbols b hb possible :=
    have rights := linux_rights (translateHeapAny_pages h) page started above aside
    ((translateHeapAny_every h run out N al (translateHeapAny_startable h (Nat.le_trans (Nat.le_add_right ..) le))).only s
      (started.mono (Nat.le_add_right ..)) _ rights symbols b hb possible).weaken
      fun _ bad => ⟨bad.1, rights.exhausted_access bad.1⟩

/-! ## Texts with a static bound for the stack -/

attribute [local instance] Elf.caller

variable {N : Nat} {how : Enough}

/-- `Runs` for the process that Linux makes, with pages of `P` bytes: its
    rights are the pages of the file, the stack, and any `other` memory. Linux
    can start the file, and each process that starts so writes `bytes`, ends
    with `status` and does nothing else. -/
structure RunsOnLinux (f : ByteArray) (P N : Nat) (bytes : List Int32) (status : Int32) : Prop where
  starts : ∃ s, Elf.Started f (N + P) s
  only : ∀ s, Elf.Started f (N + P) s → ∀ top, s.sp.toNat ≤ top → ∀ other symbols b,
    ProgramBehaves (running (Elf.linux P f N top s.sp other) symbols s) b ∧ possible_behavior writing b ↔
      b = .Terminates (writes bytes) status

/-- `RunsHeap` for the process that Linux makes. The `other` memory is not
    writable at address 0. The process may stop early in a call of `malloc`
    that finds no room, by a store at address 0. -/
structure RunsHeapOnLinux (f : ByteArray) (P N : Nat) (bytes : List Int32) (status : Int32) : Prop where
  starts : ∃ s, Elf.Started f (N + P) s
  only : ∀ s, Elf.Started f (N + P) s → ∀ top, s.sp.toNat ≤ top → ∀ other, ¬ other.writable 0 → ∀ symbols b,
    ProgramBehaves (running (Elf.linux P f N top s.sp other) symbols s) b → possible_behavior writing b →
      WritesUntil (Elf.linux P f N top s.sp other) symbols s
        (fun u => HeapFull (Elf.zones f N s.sp) u ∧ ¬ Allowed (Elf.linux P f N top s.sp other) u) bytes status b

omit abi in
/-- The rights of the process on Linux, without a margin below the stack. -/
theorem linux_plain {P top : Nat} {s : MState} {other : Zones} (pages : Elf.checkPages f = true) (page : PageSize P)
    (started : Elf.Started f (N + P) s) (above : s.sp.toNat ≤ top) (null : ¬ other.writable 0) :
    Rights f N 0 s.sp (Elf.linux P f N top s.sp other) :=
  (pages_rights (G := 0) pages page started above).union null fun _ _ _ => by omega

omit abi in
theorem Runs.onLinux {P : Nat} (h : Runs f N bytes status) (pages : Elf.checkPages f = true) (room : Elf.checkRoom f = true)
    (page : PageSize P) (le : N + P ≤ 2 ^ 46) : RunsOnLinux f P N bytes status where
  starts := Elf.started_exists (Elf.startable_of_room pages room le)
  only s started _ above other symbols b :=
    have rights : Rights f N 0 s.sp (Elf.pages P f N _ s.sp) := pages_rights (G := 0) pages page started above
    h.only s (started.mono (Nat.le_add_right ..)) (Elf.linux P f N _ s.sp other)
      ⟨fun x h => .inl (rights.le.readable x h), fun x h => .inl (rights.le.writable x h),
        fun x h => .inl (rights.le.executable x h)⟩ symbols b

omit abi in
theorem RunsHeap.onLinux {P : Nat} (h : RunsHeap f N bytes status) (pages : Elf.checkPages f = true)
    (room : Elf.checkRoom f = true) (page : PageSize P) (le : N + P ≤ 2 ^ 46) : RunsHeapOnLinux f P N bytes status where
  starts := Elf.started_exists (Elf.startable_of_room pages room le)
  only s started _ above _ null symbols b hb possible :=
    have rights := linux_plain pages page started above null
    (h.only s (started.mono (Nat.le_add_right ..)) _ rights.le rights.null symbols b hb possible).weaken
      fun _ bad => ⟨bad.1, rights.exhausted_access (.inr bad.1)⟩

theorem build_written (built : build opts argv name N how temps c = some f) : Elf.checkPages f = true ∧ Elf.checkRoom f = true := by
  obtain ⟨_, -, built⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨q, -, linked⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨i, -, -, -, written, -⟩ := link_inv linked
  exact ⟨Elf.write_pages written, Elf.write_room written⟩

theorem buildHeap_written (built : buildHeap opts argv name N how temps c = some f) :
    Elf.checkPages f = true ∧ Elf.checkRoom f = true := by
  obtain ⟨_, -, built⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨q, -, linked⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨i, -, -, -, written, -⟩ := linkHeap_inv linked
  exact ⟨Elf.write_pages written, Elf.write_room written⟩

/-- **From a raw C text with a static bound for the stack to the process that
    Linux makes.** Whatever the text writes before it calls `exit`, the process
    writes the same, ends with the same status and does nothing else. The
    premise `fits` is empty, unless the compiler was told not to look for a
    bound. Nothing is asked of the memory that the kernel maps besides the
    file and the stack. -/
theorem translateExecutable_process
    (h : translateExecutable opts argv N how env name source candidate temps = some (c, f))
    (fits : letI := device.calls; how = .assumed → Pipeline.FitsStack (pipeline opts argv) (whole c.tr) N)
    (run : Returns (linked device.model temps) env name source (r, t)) (out : outcome r t = some (bytes, status))
    {P : Nat} (page : PageSize P) (le : N + P ≤ 2 ^ 46) : RunsOnLinux f P N bytes status := by
  have runs := translateExecutable_correct h fits run out
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, built, eq⟩ := Option.bind_eq_some_iff.mp h
  cases eq
  exact runs.onLinux (build_written built).1 (build_written built).2 page le

/-- **The same for a text that calls `malloc` and `free`.** The process does
    what the text does, or the beginning of it up to a call of `malloc` that
    finds no room in the arena; it ends there by a store at address 0. -/
theorem translateHeapExecutable_process
    (h : translateHeapExecutable opts argv N how env name source candidate temps = some (c, f))
    (fits : letI := device.calls; how = .assumed → Pipeline.FitsStack (pipeline opts argv) (whole c.tr) N)
    (run : Returns (linked deviceHeap temps) env name source (r, t)) (out : outcome r t = some (bytes, status))
    {P : Nat} (page : PageSize P) (le : N + P ≤ 2 ^ 46) : RunsHeapOnLinux f P N bytes status := by
  have runs := translateHeapExecutable_correct h fits run out
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, built, eq⟩ := Option.bind_eq_some_iff.mp h
  cases eq
  exact runs.onLinux (buildHeap_written built).1 (buildHeap_written built).2 page le

end LCC.AArch64.Integration.Source
