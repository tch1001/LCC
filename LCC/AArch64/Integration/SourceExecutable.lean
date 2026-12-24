/-
  From a raw C text to an executable file for Linux on AArch64. The text
  defines all functions that it uses, except for `putchar`, `exit` and
  builtin functions. The preprocessor and the front end are those of
  SourceText. The compiler, the encoder, the linker and the writer of the ELF
  file are those of Executable. No other tool takes part. The kernel is
  described by `Machine.Kernel` and `Elf.Started`.
-/
import LCC.AArch64.Executable
import LCC.AArch64.Integration.ObjectStack
import LCC.AArch64.Integration.ProcessOverflow
import LCC.AArch64.Integration.SourceText

namespace LCC.AArch64.Machine.Elf

/-- The parts of the file are at different places in memory, and there is room
    for `N` bytes of stack above them. -/
def startable (f : ByteArray) (N : Nat) : Bool :=
  (parse f).any fun e => decide (e.segments.Pairwise fun a b =>
      a.address + a.size ≤ b.address ∨ b.address + b.size ≤ a.address) &&
    e.segments.all fun g => decide (g.address + g.size + N ≤ 2 ^ 47)

theorem segment_unique {f : ByteArray} {l : List Segment} {g : Segment} {x : Nat} {v : BitVec 8}
    (apart : l.Pairwise fun (a b : Segment) => a.address + a.size ≤ b.address ∨ b.address + b.size ≤ a.address)
    (hg : g ∈ l) (h : g.byte f x = some v) : l.findSome? (·.byte f x) = some v := by
  induction apart with
  | nil => contradiction
  | @cons a l other _ ih =>
    rw [List.findSome?_cons]
    rcases List.mem_cons.mp hg with rfl | hg
    · rw [h]
    · have : a.byte f x = none := by
        have range : ∀ (g : Segment) v, g.byte f x = some v → g.address ≤ x ∧ x < g.address + g.size := by
          intro g v h
          unfold Segment.byte at h
          split at h
          · assumption
          · contradiction
        cases h' : a.byte f x with
        | none => rfl
        | some w =>
          have := range g v h
          have := range a w h'
          rcases other g hg with o | o <;> omega
      rw [this]
      exact ih hg

/-- Linux can start such a file. -/
theorem started_exists {f : ByteArray} {N : Nat} (h : startable f N) : ∃ s, Started f N s := by
  obtain ⟨e, he, h⟩ := (Option.any_eq_true ..).mp h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  let s : MState := ⟨fun _ => 0, BitVec.ofNat 64 (2 ^ 47), BitVec.ofNat 64 e.entry, fun _ => 0, ⟨false, false, false, false⟩,
    fun x => (e.segments.findSome? (·.byte f x.toNat)).getD 0⟩
  refine ⟨s, ⟨e, he, rfl, fun g hg => ⟨h.2 g hg, fun x v hv => ?_⟩⟩,
    show (BitVec.ofNat 64 (2 ^ 47)).toNat % 16 = 0 by decide⟩
  change (e.segments.findSome? (·.byte f x.toNat)).getD 0 = v
  rw [segment_unique h.1 hg hv]
  rfl

end LCC.AArch64.Machine.Elf

namespace LCC.AArch64.Integration.Source

open LCC.Integration.Source (Returns)
open LCC.Cparser Cparser.CSemantics
open Machine

attribute [local instance] Elf.caller

/-- How to find out whether `N` bytes of stack are enough. -/
inductive Enough where
  /-- By the static bound of the call graph. -/
  | bound
  /-- By a run of the program before Stacking, which must end in so many
      steps. -/
  | run (steps : Nat)
  /-- Not at all. -/
  | assumed

variable [abi : ABI] {opts : FrontendHook.Options} {argv : List String} {fuel N : Nat} {how : Enough} {temps : Bool}
  {env : Preprocess.Env} {name source candidate : String} {c : Capture} {f : ByteArray}
  {q : Asm.Program} {t : Trace} {r status : Int32} {bytes : List Int32}

/-- The unit as a whole program. No name is visible outside, so that the
    functions that it declares and does not use disappear. -/
def whole (tr : FrontendHook.Translation) : Pipeline.Source :=
  let s := Pipeline.source tr
  { s with program := { s.program with prog_public := [] } }

/-- Expanded code for `N` bytes of stack. -/
def expand (o : Pipeline.Options) (s : Pipeline.Source) (N : Nat) : Enough → Option Asm.Program
  | .bound => (Pipeline.expanded o s N).toOption
  | how => do
    guard (N % 16 = 0 ∧ (N : Int) ≤ POfs.max_unsigned)
    if let .run steps := how then guard ((← Stack.need device.model steps o s) ≤ N)
    (Pipeline.unbounded o s).toOption

/-- An executable file of the program, if it needs nothing but `putchar` and
    `exit`, whose code comes with the loader. -/
def link (align : Ident → Nat) (N : Nat) (q : Asm.Program) : Option ByteArray := do
  guard (onlyServices q && onlyStubs q)
  let i ← load q align Elf.codeStart N Machine.stub
  let f ← Elf.write i
  guard (Elf.startable f N)
  return f

/-- All stages after the front end, with their checks. -/
def build (opts : FrontendHook.Options) (argv : List String) (name : String) (N : Nat) (how : Enough) (temps : Bool)
    (c : Capture) : Option ByteArray := do
  guard (linkedPasses opts name c temps (whole c.tr).program)
  link (Pipeline.symbols (pipeline opts argv) (whole c.tr)).alignment N (← expand (pipeline opts argv) (whole c.tr) N how)

/-- The compiler for `N` bytes of stack. The last results are the bytes that
    the program writes, and its exit status. -/
def compileExecutable (opts : FrontendHook.Options) (argv : List String) (fuel N : Nat) (how : Enough)
    (env : Preprocess.Env) (name source candidate : String) (temps : Bool := false) :
    Option (Capture × ByteArray × List Int32 × Int32) := do
  let (c, f, r, t) ← through (linked device.model temps) (build opts argv name N how temps) opts fuel env name source candidate
  let out ← outcome r t
  return (c, f, out)

omit abi in
theorem link_inv {align : Ident → Nat} (h : link align N q = some f) : ∃ i, onlyServices q ∧ onlyStubs q ∧
    load q align Elf.codeStart N Machine.stub = some i ∧ Elf.write i = some f ∧ Elf.startable f N := by
  obtain ⟨_, ok, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨i, loads, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨f', written, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, start, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  have ok := Bool.and_eq_true_iff.mp (guarded ok)
  exact ⟨i, ok.1, ok.2, loads, written, guarded start⟩

theorem expand_exact {o : Pipeline.Options} {s : Pipeline.Source} (ho : o.abi = abi.kind) (h : expand o s N how = some q) :
    letI := device.calls
    (how = .assumed → Pipeline.FitsStack o s N) →
    (∀ b, ProgramBehaves (Csem.semantics s.program) b ↔ b = .Terminates t r) → ∀ rel : Asm.Relocation,
    ProgramBehaves (Expanded.semantics o.abi rel N q) (.Terminates t r) := by
  letI := device.calls
  intro fits csem rel
  have result : ∀ {e : Except String Asm.Program}, e.toOption = some q → e = .ok q := by
    intro e h
    cases e <;> cases h
    rfl
  have free : Pipeline.FitsStack o s N → N % 16 = 0 ∧ (N : Int) ≤ POfs.max_unsigned → (Pipeline.unbounded o s).toOption = some q →
      ProgramBehaves (Expanded.semantics o.abi rel N q) (.Terminates t r) := fun fits size h =>
    ((Pipeline.unbounded_refines rel (result h) (by omega) (Int.natCast_nonneg _) size.2 fits).exact
      (beh := .Terminates t r) trivial csem _).mpr rfl
  cases how with
  | bound => exact ((levels (beh := .Terminates t r) trivial csem (result h)).expanded rel _).mpr rfl
  | run steps =>
    obtain ⟨_, size, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, le, h⟩ := Option.bind_eq_some_iff.mp h
    exact free (Stack.need_fits (serves (late := true) agrees_device) ho hb (guarded le)).2 (guarded size) h
  | assumed =>
    obtain ⟨_, size, h⟩ := Option.bind_eq_some_iff.mp h
    exact free (fits rfl) (guarded size) h

/-- An executable file that behaves like the text. Linux can start it. With a
    kernel that writes every byte, each process that it starts from the file
    writes `bytes`, one by one, ends with `status` and does nothing else. The
    process may have any rights `zones` to memory that include those of the
    file and `N` bytes of stack: Linux gives rights to whole pages. -/
structure Runs (f : ByteArray) (N : Nat) (bytes : List Int32) (status : Int32) : Prop where
  starts : ∃ s, Elf.Started f N s
  only : ∀ s, Elf.Started f N s → ∀ zones, (Elf.zones f N s.sp).Le zones → ∀ symbols b,
    ProgramBehaves (running zones symbols s) b ∧ possible_behavior writing b ↔
      b = .Terminates (writes bytes) status

theorem build_correct (built : build opts argv name N how temps c = some f)
    (fits : letI := device.calls; how = .assumed → Pipeline.FitsStack (pipeline opts argv) (whole c.tr) N)
    (input : Input (linked device.model temps) opts fuel env name source candidate c (r, t))
    (out : outcome r t = some (bytes, status)) : Runs f N bytes status := by
  letI := device.calls
  obtain ⟨_, ok, built⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨q, expanded, linked⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨i, services, stubs, loads, written, start⟩ := link_inv linked
  have csem := linked_csem input.execution (serves agrees_device) (unitBehaves_iff.mpr ⟨fuel, input.typed⟩) (guarded ok)
  exact ⟨Elf.started_exists start, fun s started zones le symbols => only_more_rights le
    (process_exact (expand_exact rfl expanded fits csem) out services loads stubs written started symbols)⟩

/-- **From a raw C text to an executable file.** If all checks succeed, the
    text writes `bytes` and calls `exit` with `status`, and the file does the
    same. The premise about the stack is empty, unless the compiler was told
    not to look for a bound. -/
theorem compileExecutable_correct
    (h : compileExecutable opts argv fuel N how env name source candidate temps = some (c, f, bytes, status))
    (fits : letI := device.calls; how = .assumed → Pipeline.FitsStack (pipeline opts argv) (whole c.tr) N) :
    (∃ r t, Returns (linked device.model temps) env name source (r, t) ∧ outcome r t = some (bytes, status)) ∧
      Runs f N bytes status := by
  obtain ⟨⟨c', f', r, t⟩, h, out⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, out, eq⟩ := Option.bind_eq_some_iff.mp out
  cases eq
  obtain ⟨h, built⟩ := through_iff.mp h
  have input := read_sound h
  exact ⟨⟨r, t, input.sourceReturn, out⟩, build_correct built fits input out⟩

/-- The compiler without a run of the text. -/
def translateExecutable (opts : FrontendHook.Options) (argv : List String) (N : Nat) (how : Enough)
    (env : Preprocess.Env) (name source candidate : String) (temps : Bool := false) : Option (Capture × ByteArray) := do
  let c ← scan (linked .none temps) opts env name source candidate
  return (c, ← build opts argv name N how temps c)

/-- **The same without running the text.** Whatever the text writes before it
    calls `exit`, the file writes the same and ends with the same status. -/
theorem translateExecutable_correct
    (h : translateExecutable opts argv N how env name source candidate temps = some (c, f))
    (fits : letI := device.calls; how = .assumed → Pipeline.FitsStack (pipeline opts argv) (whole c.tr) N)
    (run : Returns (linked device.model temps) env name source (r, t)) (out : outcome r t = some (bytes, status)) :
    Runs f N bytes status := by
  obtain ⟨_, scanned, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, built, eq⟩ := Option.bind_eq_some_iff.mp h
  cases eq
  obtain ⟨_, input⟩ := scan_input ((scan_linked device.model .none).trans scanned) run
  exact build_correct built fits input out

end LCC.AArch64.Integration.Source
