/-
  From a raw C text to an executable file for Linux on AArch64. The text
  defines all functions that it uses, except for `putchar`, `exit` and
  builtin functions. The preprocessor and the front end are those of
  SourceText. The compiler, the encoder, the linker and the writer of the ELF
  file are those of Executable. No other tool takes part. The kernel is
  described by `Machine.Kernel` and `Elf.Started`.
-/
import LCC.AArch64.Executable
import LCC.AArch64.Integration.Process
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
  refine ⟨s, ⟨e, he, rfl, fun g hg => ⟨h.2 g hg, fun x v hv => ?_⟩⟩, fun _ => rfl,
    show (BitVec.ofNat 64 (2 ^ 47)).toNat % 16 = 0 by decide⟩
  change (e.segments.findSome? (·.byte f x.toNat)).getD 0 = v
  rw [segment_unique h.1 hg hv]
  rfl

end LCC.AArch64.Machine.Elf

namespace LCC.AArch64.Integration.Source

open LCC.Integration.Source (Returns)
open LCC.Cparser Cparser.CSemantics
open Machine
open Cfrontend.C2CProof.Objects (linkedUnit linkedUnit_behaviors)

variable [abi : ABI] {opts : FrontendHook.Options} {argv : List String} {fuel N : Nat} {check : Bool}
  {env : Preprocess.Env} {name source candidate : String} {c : Capture} {f : ByteArray}
  {q : Asm.Program} {t : Trace} {r status : Int32} {bytes : List Int32}

/-- The unit as a whole program. No name is visible outside, so that the
    functions that it declares and does not use disappear. -/
def whole (tr : FrontendHook.Translation) : Pipeline.Source :=
  let s := Pipeline.source tr
  { s with program := { s.program with prog_public := [] } }

/-- Expanded code for `N` bytes of stack. `check` asks for a static bound of
    the stack. -/
def expand (o : Pipeline.Options) (s : Pipeline.Source) (N : Nat) (check : Bool) : Option Asm.Program :=
  if check then (Pipeline.expanded o s N).toOption
  else if N % 16 = 0 ∧ (N : Int) ≤ POfs.max_unsigned then (Pipeline.unbounded o s).toOption
  else none

/-- An executable file of the program, if it needs nothing but `putchar` and
    `exit`, whose code comes with the loader. -/
def link (N : Nat) (q : Asm.Program) : Option ByteArray := do
  guard (onlyServices q && onlyStubs q)
  let i ← load q Elf.codeStart N Machine.stub
  let f ← Elf.write i
  guard (Elf.startable f N)
  return f

/-- All stages after the front end, with their checks. -/
def build (opts : FrontendHook.Options) (argv : List String) (name : String) (N : Nat) (check : Bool)
    (c : Capture) : Option ByteArray := do
  guard (objectPasses opts name c && linkedUnit c.tr.c2cState c.tr.cAst (whole c.tr).program)
  link N (← expand (pipeline opts argv) (whole c.tr) N check)

/-- The compiler for `N` bytes of stack. The last results are the bytes that
    the program writes, and its exit status. -/
def compileExecutable (opts : FrontendHook.Options) (argv : List String) (fuel N : Nat) (check : Bool)
    (env : Preprocess.Env) (name source candidate : String) : Option (Capture × ByteArray × List Int32 × Int32) := do
  let (c, f, _, t) ← through (linked device.model) (build opts argv name N check) opts fuel env name source candidate
  let out ← outcome t
  return (c, f, out)

omit abi in
private theorem guarded {b : Bool} {u : Unit} (h : (guard b : Option Unit) = some u) : b := by
  cases b with
  | false => cases h
  | true => rfl

omit abi in
theorem link_inv (h : link N q = some f) : ∃ i, onlyServices q ∧ onlyStubs q ∧
    load q Elf.codeStart N Machine.stub = some i ∧ Elf.write i = some f ∧ Elf.startable f N := by
  obtain ⟨_, ok, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨i, loads, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨f', written, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, start, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  have ok := Bool.and_eq_true_iff.mp (guarded ok)
  exact ⟨i, ok.1, ok.2, loads, written, guarded start⟩

theorem expand_exact [ExternalCalls] {o : Pipeline.Options} {s : Pipeline.Source} (h : expand o s N check = some q)
    (fits : check = false → Pipeline.FitsStack o s N)
    (csem : ∀ b, ProgramBehaves (Csem.semantics s.program) b ↔ b = .Terminates t r) (rel : Asm.Relocation) :
    ProgramBehaves (Expanded.semantics o.abi rel N q) (.Terminates t r) := by
  unfold expand at h
  split at h
  · have ok : Pipeline.expanded o s N = .ok q := by
      cases e : Pipeline.expanded o s N <;> rw [e] at h <;> cases h
      rfl
    exact ((levels (beh := .Terminates t r) trivial csem ok).expanded rel _).mpr rfl
  · split at h <;> try contradiction
    rename_i unchecked size
    have ok : Pipeline.unbounded o s = .ok q := by
      cases e : Pipeline.unbounded o s <;> rw [e] at h <;> cases h
      rfl
    exact ((Pipeline.unbounded_refines rel ok (by omega) (Int.natCast_nonneg _) size.2
      (fits (by simpa using unchecked))).exact (beh := .Terminates t r) trivial csem _).mpr rfl

/-- **From a raw C text to an executable file.** If all checks succeed, the
    text writes `bytes` and calls `exit` with `status`. Linux can start the
    file, and with a kernel that writes every byte, each process that it
    starts from the file writes these bytes, one by one, ends with this status
    and does nothing else. If the static bound of the stack was not asked for,
    the premise is that executions of the program fit. -/
theorem compileExecutable_correct
    (h : compileExecutable opts argv fuel N check env name source candidate = some (c, f, bytes, status))
    (fits : letI := device.calls; check = false → Pipeline.FitsStack (pipeline opts argv) (whole c.tr) N) :
    (∃ r t, Returns (linked device.model) env name source (r, t) ∧ outcome t = some (bytes, status)) ∧
      (∃ s, Elf.Started f N s) ∧
      ∀ s, Elf.Started f N s → ∀ symbols b,
        ProgramBehaves (running symbols s) b ∧ possible_behavior writing b ↔ b = .Terminates (writes bytes) status := by
  letI := device.calls
  obtain ⟨⟨c', f', r, t⟩, h, out⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, out, eq⟩ := Option.bind_eq_some_iff.mp out
  cases eq
  obtain ⟨h, built⟩ := through_iff.mp h
  have input := read_sound h
  obtain ⟨_, ok, built⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨q, expanded, linked⟩ := Option.bind_eq_some_iff.mp built
  have ok := Bool.and_eq_true_iff.mp (guarded ok)
  obtain ⟨i, services, stubs, loads, written, start⟩ := link_inv linked
  have csem := linkedUnit_behaviors ok.2 agrees_device
    (input.execution.object_linked ok.1 agrees_device.natural ⟨fuel, input.typed⟩)
  exact ⟨⟨r, t, input.sourceReturn, out⟩, Elf.started_exists start, fun s started symbols b =>
    process_exact (expand_exact expanded fits csem) out services loads stubs (Elf.started_launch written started) symbols b⟩

end LCC.AArch64.Integration.Source
