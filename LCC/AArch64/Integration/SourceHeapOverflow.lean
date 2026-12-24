/-
  From a raw C text that calls `malloc` and `free` to an executable file, for
  programs that may need any amount of memory.

  `Source.translateHeapExecutable` wants to know that the stack is large
  enough, `Source.translateAny` wants a text without a heap. Here nothing is
  checked or assumed about either: the process does the same as the text, or
  it does the beginning of it until it needs more stack than it has or
  `malloc` finds no room, and then it faults.
-/
import LCC.AArch64.Integration.ProcessHeapOverflow
import LCC.AArch64.Integration.SourceHeapExecutable

namespace LCC.AArch64.Integration.Source

open LCC.Integration.Source (Returns)
open LCC.Cparser Cparser.CSemantics
open Machine Smallstep

attribute [local instance] Elf.caller

variable [abi : ABI] {opts : FrontendHook.Options} {argv : List String} {N G : Nat} {temps : Bool}
  {env : Preprocess.Env} {name source candidate : String} {c : Capture} {f : ByteArray}
  {t : Trace} {r status : Int32} {bytes : List Int32}

/-- All stages after the front end, with their checks. The number is that of
    `Executable.margin`. -/
def buildHeapAny (opts : FrontendHook.Options) (argv : List String) (name : String) (N : Nat) (temps : Bool)
    (c : Capture) : Option (ByteArray × Nat) := do
  guard (linkedPasses opts name c temps (whole c.tr).program (late := false))
  guard (N % 16 = 0)
  let (f, G) ← (Pipeline.withOracles (pipeline opts argv) (whole c.tr) fun syms p => anyHeap syms N p).toOption
  guard (Elf.startable f (N + G))
  return (f, G)

/-- The compiler. The text is not run. -/
def translateHeapAny (opts : FrontendHook.Options) (argv : List String) (N : Nat)
    (env : Preprocess.Env) (name source candidate : String) (temps : Bool := false) : Option (Capture × ByteArray × Nat) := do
  let c ← scan (linked .none temps) opts env name source candidate
  return (c, ← buildHeapAny opts argv name N temps c)

/-- An executable file that behaves like the text as long as its memory is
    enough. Linux can start it with `N` bytes of stack, and `G` bytes below that
    belong to nobody. With a kernel that writes every byte, each process that
    it starts from the file writes `bytes`, one by one, ends with `status` and
    does nothing else, or it writes the first of these bytes and ends with an
    access to one of the `G` bytes below its stack, or in a call of `malloc`
    for which the arena has no room. For the rights `zones` of the process see
    `Executable.Rights`. -/
structure RunsHeapAny (f : ByteArray) (N G : Nat) (bytes : List Int32) (status : Int32) : Prop where
  starts : ∃ s, Elf.Started f (N + G) s
  only : ∀ s, Elf.Started f (N + G) s → ∀ zones, Executable.Rights f N G s.sp zones → ∀ symbols b,
    ProgramBehaves (running zones symbols s) b → possible_behavior writing b →
      WritesUntil zones symbols s (fun u => Executable.Exhausted f N (N + G) s.sp u ∧ Faults zones u) bytes status b

/-- **From a raw C text with `malloc` and `free` to an executable file, for any
    memory.** Whatever the text writes before it calls `exit`, the process
    writes the same and ends with the same status, or it ends earlier, where
    it needs more than `N` bytes of stack or more than its arena. There is no
    premise about its memory. -/
theorem translateHeapAny_correct (h : translateHeapAny opts argv N env name source candidate temps = some (c, f, G))
    (run : Returns (linked deviceHeap temps) env name source (r, t)) (out : outcome r t = some (bytes, status)) :
    RunsHeapAny f N G bytes status := by
  obtain ⟨_, scanned, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, built, eq⟩ := Option.bind_eq_some_iff.mp h
  cases eq
  obtain ⟨_, input⟩ := scan_input ((scan_linked deviceHeap .none).trans scanned) run
  obtain ⟨_, ok, built⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨_, al, built⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨⟨f', G'⟩, compiled, built⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨_, start, eq⟩ := Option.bind_eq_some_iff.mp built
  cases eq
  have csem := letI := device.calls; linked_csem input.execution serves_device (unitBehaves_iff.mpr ⟨_, input.typed⟩) (guarded ok)
  refine ⟨Elf.started_exists (guarded start), fun s started zones rights symbols b hb possible => ?_⟩
  cases e : Pipeline.withOracles (pipeline opts argv) (whole c.tr) (fun syms p => anyHeap syms N p) <;> rw [e] at compiled <;> cases compiled
  refine Pipeline.withOracles_inv e fun _ _ _ _ _ compiled => ?_
  exact .more_rights rights.le (fun _ => rights.exhausted)
    (fun _ h possible => process_heap_any compiled (guarded al) csem out started symbols h possible) hb possible

end LCC.AArch64.Integration.Source
