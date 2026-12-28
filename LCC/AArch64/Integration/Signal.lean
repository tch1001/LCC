/-
  How a process with too little memory ends.

  `translateAny_linux` and `translateHeapAny_linux` say that such a process
  `Faults`. That leaves two cases open: an instruction accesses memory without
  the right, for which Linux ends the process with a signal, or a system call
  names a buffer that the process may not use, for which the kernel returns an
  error that the model does not describe. With `Rights.overflows_access` and
  `Rights.exhausted_access` of `LinuxProcess` it is always the first case. So
  the theorems from the raw text need nothing about the kernel beyond the
  signal.
-/
import LCC.AArch64.Integration.AnyStack

namespace LCC.AArch64.Integration
open Machine Smallstep

/-- A process that stops early in a state `Bad` stops in a state `Bad'`, if
    every state `Bad` is `Bad'`. -/
theorem WritesUntil.weaken {zones : Zones} {symbols : Senv.T} {s : MState} {Bad Bad' : MState → Prop}
    {bytes : List Int32} {status : Int32} {b : ProgramBehavior}
    (h : WritesUntil zones symbols s Bad bytes status b) (sub : ∀ u, Bad u → Bad' u) :
    WritesUntil zones symbols s Bad' bytes status b :=
  Or.imp_right (fun ⟨first, rest, u, e, eb, run, bad⟩ => ⟨first, rest, u, e, eb, run, sub u bad⟩) h

end LCC.AArch64.Integration

namespace LCC.AArch64.Integration.Source

open LCC.Integration.Source (Returns)
open LCC.Cparser Cparser.CSemantics
open Machine Smallstep Executable

/-- `Linux` with the way in which the process stops early: at an instruction
    that accesses memory to which the process has no right. Linux then sends
    a signal, which ends the process. -/
structure LinuxSignal (f : ByteArray) (P N G : Nat) (Bad : Address → MState → Prop) (bytes : List Int32)
    (status : Int32) : Prop where
  starts : ∃ s, Elf.Started f (N + G + P) s
  only : ∀ s, Elf.Started f (N + G + P) s → ∀ top, s.sp.toNat ≤ top → ∀ symbols b,
    ProgramBehaves (running (Elf.pages P f N top s.sp) symbols s) b → possible_behavior writing b →
      WritesUntil (Elf.pages P f N top s.sp) symbols s
        (fun u => Bad s.sp u ∧ ¬ Allowed (Elf.pages P f N top s.sp) u) bytes status b

/-- It says more than `Linux`. -/
theorem LinuxSignal.linux {f : ByteArray} {P N G : Nat} {Bad : Address → MState → Prop} {bytes : List Int32}
    {status : Int32} (h : LinuxSignal f P N G Bad bytes status) : Linux f P N G Bad bytes status where
  starts := h.starts
  only s started top above symbols b hb possible :=
    (h.only s started top above symbols b hb possible).weaken fun _ bad => ⟨bad.1, .access bad.2⟩

variable [abi : ABI] {opts : FrontendHook.Options} {argv : List String} {M G : Nat} {temps : Bool}
  {env : Preprocess.Env} {name source candidate : String} {c : Capture} {f : ByteArray}
  {t : Trace} {r status : Int32} {bytes : List Int32}

/-- **From a raw C text to a process on Linux, with the signal.** The process
    writes what the text writes and exits with its status, or it writes the
    first of these bytes and then an instruction accesses memory below the
    stack, to which the process has no right. -/
theorem translateAny_signal (h : translateAny opts argv M env name source candidate temps = some (c, f, G))
    (run : Returns (linked device.model temps) env name source (r, t)) (out : outcome r t = some (bytes, status))
    {P N : Nat} (page : PageSize P) (al : N % 16 = 0) (start : Elf.startable f (N + G + P)) :
    LinuxSignal f P N G (fun sp => Overflows f N (N + G) sp) bytes status where
  starts := Elf.started_exists start
  only s started top above symbols b hb possible :=
    ((translateAny_linux h run out page al start).only s started top above symbols b hb possible).weaken
      fun _ bad => ⟨bad.1, (pages_rights (translateAny_pages h) page started above).overflows_access bad.1⟩

/-- **The same for a text that calls `malloc` and `free`.** The access is
    below the stack, or it is the store at address 0 with which `malloc` ends
    the process when its arena has no room. -/
theorem translateHeapAny_signal (h : translateHeapAny opts argv M env name source candidate temps = some (c, f, G))
    (run : Returns (linked deviceHeap temps) env name source (r, t)) (out : outcome r t = some (bytes, status))
    {P N : Nat} (page : PageSize P) (al : N % 16 = 0) (start : Elf.startable f (N + G + P)) :
    LinuxSignal f P N G (fun sp => Exhausted f N (N + G) sp) bytes status where
  starts := Elf.started_exists start
  only s started top above symbols b hb possible :=
    ((translateHeapAny_linux h run out page al start).only s started top above symbols b hb possible).weaken
      fun _ bad => ⟨bad.1, (pages_rights (translateHeapAny_pages h) page started above).exhausted_access bad.1⟩

end LCC.AArch64.Integration.Source
