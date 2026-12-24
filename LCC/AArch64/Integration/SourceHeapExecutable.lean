/-
  From a raw C text that calls `malloc` and `free` to an executable file for
  Linux on AArch64. The text declares the two functions and does not define
  them. Their code comes with the loader, like that of `putchar` and `exit`.

  The typed semantics of the text gives them the meaning of CompCert, in which
  `malloc` always succeeds. The process has an arena of one gigabyte. So it
  does what the text does, or it does the beginning of it until the arena has
  no room for a block, and then it faults.
-/
import LCC.AArch64.Integration.ProcessHeap
import LCC.AArch64.Integration.SourceExecutable
import LCC.AArch64.Integration.SourceHeap

namespace LCC.AArch64.Integration.Source

open LCC.Integration.Source (Returns)
open LCC.Cparser Cparser.CSemantics
open Machine Smallstep Executable

attribute [local instance] Elf.caller

variable [abi : ABI] {opts : FrontendHook.Options} {argv : List String} {fuel N : Nat} {how : Enough} {temps : Bool}
  {env : Preprocess.Env} {name source candidate : String} {c : Capture} {f : ByteArray}
  {q : Asm.Program} {t : Trace} {r status : Int32} {bytes : List Int32}

/-- `putchar`, `exit`, `malloc` and `free`, with all builtin functions. -/
def deviceHeap : Objects.Model := Objects.heap device.model

theorem serves_device : @Serves device.calls deviceHeap false :=
  letI := device.calls
  serves_heap agrees_device

/-- Expanded code for `N` bytes of stack, as `expand`. -/
def expandHeap (o : Pipeline.Options) (s : Pipeline.Source) (N : Nat) : Enough → Option Asm.Program
  | .bound => (Pipeline.expanded o s N).toOption
  | how => do
    guard (N % 16 = 0 ∧ (N : Int) ≤ POfs.max_unsigned)
    if let .run steps := how then guard ((← Stack.need deviceHeap steps o s) ≤ N)
    (Pipeline.unbounded o s).toOption

/-- An executable file with an arena. -/
def linkHeap (align : Ident → Nat) (N : Nat) (q : Asm.Program) : Option ByteArray := do
  guard (onlyHeapServices q && onlyHeap q)
  let i ← load q align Elf.codeStart N heapStub
  let f ← Elf.write i true
  guard (Elf.startable f N)
  return f

/-- All stages after the front end, with their checks. -/
def buildHeap (opts : FrontendHook.Options) (argv : List String) (name : String) (N : Nat) (how : Enough) (temps : Bool)
    (c : Capture) : Option ByteArray := do
  guard (linkedPasses opts name c temps (whole c.tr).program (late := false))
  linkHeap (Pipeline.symbols (pipeline opts argv) (whole c.tr)).alignment N (← expandHeap (pipeline opts argv) (whole c.tr) N how)

/-- The compiler for `N` bytes of stack. The text is not run. -/
def translateHeapExecutable (opts : FrontendHook.Options) (argv : List String) (N : Nat) (how : Enough)
    (env : Preprocess.Env) (name source candidate : String) (temps : Bool := false) : Option (Capture × ByteArray) := do
  let c ← scan (linked .none temps) opts env name source candidate
  return (c, ← buildHeap opts argv name N how temps c)

/-- The compiler with a run of the text. The last results are the bytes that
    the text writes, and its exit status. -/
def compileHeapExecutable (opts : FrontendHook.Options) (argv : List String) (fuel N : Nat) (how : Enough)
    (env : Preprocess.Env) (name source candidate : String) (temps : Bool := false) :
    Option (Capture × ByteArray × List Int32 × Int32) := do
  let (c, f, r, t) ← through (linked deviceHeap temps) (buildHeap opts argv name N how temps) opts fuel env name source candidate
  let out ← outcome r t
  return (c, f, out)

omit abi in
theorem linkHeap_inv {align : Ident → Nat} (h : linkHeap align N q = some f) : ∃ i, onlyHeapServices q ∧ onlyHeap q ∧
    load q align Elf.codeStart N heapStub = some i ∧ Elf.write i true = some f ∧ Elf.startable f N := by
  obtain ⟨_, ok, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨i, loads, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨f', written, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, start, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  have ok := Bool.and_eq_true_iff.mp (guarded ok)
  exact ⟨i, ok.1, ok.2, loads, written, guarded start⟩

theorem expandHeap_exact {o : Pipeline.Options} {s : Pipeline.Source} (ho : o.abi = abi.kind) (h : expandHeap o s N how = some q) :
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
    exact free (Stack.need_fits serves_device ho hb (guarded le)).2 (guarded size) h
  | assumed =>
    obtain ⟨_, size, h⟩ := Option.bind_eq_some_iff.mp h
    exact free (fits rfl) (guarded size) h

/-- An executable file that behaves like the text as long as `malloc` finds
    room. Linux can start it with `N` bytes of stack. With a kernel that writes
    every byte, each process that it starts from the file writes `bytes`, one by
    one, ends with `status` and does nothing else, or it writes the first of
    these bytes and ends in a call of `malloc` for which the arena has no room.
    The process may have any rights `zones` that include those of the file and
    of the stack, but not that to write at address 0, where such a call faults. -/
structure RunsHeap (f : ByteArray) (N : Nat) (bytes : List Int32) (status : Int32) : Prop where
  starts : ∃ s, Elf.Started f N s
  only : ∀ s, Elf.Started f N s → ∀ zones, (Elf.zones f N s.sp).Le zones → ¬ zones.writable 0 → ∀ symbols b,
    ProgramBehaves (running zones symbols s) b → possible_behavior writing b →
      WritesUntil zones symbols s (fun u => HeapFull (Elf.zones f N s.sp) u ∧ Faults zones u) bytes status b

theorem buildHeap_correct (built : buildHeap opts argv name N how temps c = some f)
    (fits : letI := device.calls; how = .assumed → Pipeline.FitsStack (pipeline opts argv) (whole c.tr) N)
    (input : Input (linked deviceHeap temps) opts fuel env name source candidate c (r, t))
    (out : outcome r t = some (bytes, status)) : RunsHeap f N bytes status := by
  letI := device.calls
  obtain ⟨_, ok, built⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨q, expanded, linked⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨i, services, only, loads, written, start⟩ := linkHeap_inv linked
  have csem := linked_csem input.execution serves_device (unitBehaves_iff.mpr ⟨fuel, input.typed⟩) (guarded ok)
  exact ⟨Elf.started_exists start, fun s started zones le null symbols b hb possible => .more_rights le
    (fun _ full => (⟨le, fun _ _ _ => by omega, null⟩ : Rights f N 0 s.sp zones).exhausted (.inr full))
    (fun _ h possible => process_heap (expandHeap_exact rfl expanded fits csem) out services loads only written started symbols h possible)
    hb possible⟩

/-- **From a raw C text with `malloc` and `free` to an executable file.**
    Whatever the text writes before it calls `exit`, the process writes the
    same and ends with the same status, or it ends earlier, where the arena
    has no room for a block. The premise about the stack is empty, unless the
    compiler was told not to look for a bound. -/
theorem translateHeapExecutable_correct
    (h : translateHeapExecutable opts argv N how env name source candidate temps = some (c, f))
    (fits : letI := device.calls; how = .assumed → Pipeline.FitsStack (pipeline opts argv) (whole c.tr) N)
    (run : Returns (linked deviceHeap temps) env name source (r, t)) (out : outcome r t = some (bytes, status)) :
    RunsHeap f N bytes status := by
  obtain ⟨_, scanned, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, built, eq⟩ := Option.bind_eq_some_iff.mp h
  cases eq
  obtain ⟨_, input⟩ := scan_input ((scan_linked deviceHeap .none).trans scanned) run
  exact buildHeap_correct built fits input out

/-- **The same with a run of the text**, which gives the bytes and the status. -/
theorem compileHeapExecutable_correct
    (h : compileHeapExecutable opts argv fuel N how env name source candidate temps = some (c, f, bytes, status))
    (fits : letI := device.calls; how = .assumed → Pipeline.FitsStack (pipeline opts argv) (whole c.tr) N) :
    (∃ r t, Returns (linked deviceHeap temps) env name source (r, t) ∧ outcome r t = some (bytes, status)) ∧
      RunsHeap f N bytes status := by
  obtain ⟨⟨c', f', r, t⟩, h, out⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, out, eq⟩ := Option.bind_eq_some_iff.mp out
  cases eq
  obtain ⟨h, built⟩ := through_iff.mp h
  have input := read_sound h
  exact ⟨⟨r, t, input.sourceReturn, out⟩, buildHeap_correct built fits input out⟩

end LCC.AArch64.Integration.Source
