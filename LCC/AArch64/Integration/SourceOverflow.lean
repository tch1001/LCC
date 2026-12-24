/-
  From a raw C text to an executable file, for programs that may need any
  amount of stack.

  `Source.translateExecutable` wants to know that the stack is large enough,
  from the call graph, from a run of the program, or as a premise. Here
  nothing is checked or assumed about it: the process does the same as the
  text, or it does the beginning of it until it needs more stack than it has,
  and then it faults.
-/
import LCC.AArch64.Integration.ProcessOverflow
import LCC.AArch64.Integration.SourceExecutable

namespace LCC.AArch64.Integration.Source

open LCC.Integration.Source (Returns)
open LCC.Cparser Cparser.CSemantics
open Machine Smallstep

attribute [local instance] Elf.caller

variable [abi : ABI] {opts : FrontendHook.Options} {argv : List String} {fuel N G : Nat} {temps : Bool}
  {env : Preprocess.Env} {name source candidate : String} {c : Capture} {f : ByteArray}
  {t : Trace} {r status : Int32} {bytes : List Int32}

/-- All stages after the front end, with their checks. The number is that of
    `Executable.margin`. -/
def buildAny (opts : FrontendHook.Options) (argv : List String) (name : String) (N : Nat) (temps : Bool)
    (c : Capture) : Option (ByteArray × Nat) := do
  guard (linkedPasses opts name c temps (whole c.tr).program)
  guard (N % 16 = 0)
  let (f, G) ← (Pipeline.withOracles (pipeline opts argv) (whole c.tr) fun syms p => anyStack syms N p).toOption
  guard (Elf.startable f (N + G))
  return (f, G)

/-- The compiler. The text is not run. -/
def translateAny (opts : FrontendHook.Options) (argv : List String) (N : Nat)
    (env : Preprocess.Env) (name source candidate : String) (temps : Bool := false) : Option (Capture × ByteArray × Nat) := do
  let c ← scan (linked .none temps) opts env name source candidate
  return (c, ← buildAny opts argv name N temps c)

/-- An executable file that behaves like the text as long as the stack is
    large enough. Linux can start it with `N` bytes of stack, and `G` bytes
    below that belong to nobody. With a kernel that writes every byte, each
    process that it starts from the file writes `bytes`, one by one, ends with
    `status` and does nothing else, or it writes the first of these bytes and
    ends with an access to one of the `G` bytes below its stack. For the rights
    `zones` of the process see `Executable.Rights`. -/
structure RunsAny (f : ByteArray) (N G : Nat) (bytes : List Int32) (status : Int32) : Prop where
  starts : ∃ s, Elf.Started f (N + G) s
  only : ∀ s, Elf.Started f (N + G) s → ∀ zones, Executable.Rights f N G s.sp zones → ∀ symbols b,
    ProgramBehaves (running zones symbols s) b → possible_behavior writing b →
      WritesUntil zones symbols s (fun u => Executable.Overflows f N (N + G) s.sp u ∧ Faults zones u) bytes status b

/-- **From a raw C text to an executable file, for any stack.** Whatever the
    text writes before it calls `exit`, the process writes the same and ends
    with the same status, or it needs more than `N` bytes of stack and ends
    there. No premise about the stack. -/
theorem translateAny_correct (h : translateAny opts argv N env name source candidate temps = some (c, f, G))
    (run : Returns (linked device.model temps) env name source (r, t)) (out : outcome r t = some (bytes, status)) :
    RunsAny f N G bytes status := by
  obtain ⟨_, scanned, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, built, eq⟩ := Option.bind_eq_some_iff.mp h
  cases eq
  obtain ⟨_, input⟩ := scan_input ((scan_linked device.model .none).trans scanned) run
  obtain ⟨_, ok, built⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨_, al, built⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨⟨f', G'⟩, compiled, built⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨_, start, eq⟩ := Option.bind_eq_some_iff.mp built
  cases eq
  have csem := letI := device.calls; linked_csem input.execution (serves agrees_device) (unitBehaves_iff.mpr ⟨_, input.typed⟩) (guarded ok)
  refine ⟨Elf.started_exists (guarded start), fun s started zones rights symbols b hb possible => ?_⟩
  cases e : Pipeline.withOracles (pipeline opts argv) (whole c.tr) (fun syms p => anyStack syms N p) <;> rw [e] at compiled <;> cases compiled
  refine Pipeline.withOracles_inv e fun _ _ _ _ _ compiled => ?_
  exact process_linux compiled (guarded al) csem out started rights symbols hb possible

end LCC.AArch64.Integration.Source
