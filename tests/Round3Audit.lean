/- Run with lake env lean tests/Round3Audit.lean
   or, for files that the compilers wrote (tests/round3-audit.sh does it):
     lake env lean --run tests/Round3Audit.lean (arm|aarch64) FILE STACK

   Checks for the audit of the round-3 headline theorems
   (docs/progress/Round3-audit.md). Three kinds:

   1. The axioms of every headline theorem.
   2. Closed forms: each theorem again with every premise discharged that the
      library can discharge, so that what is left is what a user has to
      provide. If one of these stops to elaborate, the audit is out of date.
   3. Existence: the premises that describe a machine (`Caller`, `Started`,
      an obeying environment) have instances, so no theorem is empty.
-/
import LCC

open LCC

/-! ## 1. Axioms -/

#print axioms LCC.Integration.Source.translateText_correct
#print axioms LCC.Integration.Source.translateImage_correct
#print axioms LCC.Integration.Source.translateRaw_correct
#print axioms LCC.Integration.Source.translateImageRaw_correct
#print axioms LCC.Integration.Source.translateHeap_correct
#print axioms LCC.AArch64.Compiler.transf_c_program_correct
#print axioms LCC.AArch64.Compiler.separate_transf_c_program_correct
#print axioms LCC.AArch64.ExpandedCompiler.transf_c_program_correct
#print axioms LCC.AArch64.ExpandedCompiler.compile_correct
#print axioms LCC.AArch64.ExpandedCompiler.separate_compile_correct
#print axioms LCC.AArch64.ExpandedCompiler.transf_c_units_correct
#print axioms LCC.AArch64.Integration.process_exact
#print axioms LCC.AArch64.Integration.process_linux
#print axioms LCC.AArch64.Integration.Source.compileExecutable_correct
#print axioms LCC.AArch64.Integration.Source.translateExecutable_correct
#print axioms LCC.AArch64.Integration.Source.translateAny_linux
#print axioms LCC.AArch64.Integration.Source.translateHeapAny_linux
#print axioms LCC.ARM.ExpandedC.build_backward
#print axioms LCC.ARM.Pipeline.executable_correct
#print axioms LCC.ARM.Pipeline.Units.executable_correct
#print axioms LCC.ARM.Pipeline.run_stack_syscalls
#print axioms LCC.ARM.Pipeline.hosted_correct
#print axioms LCC.ARM.Pipeline.Units.hosted_correct
#print axioms LCC.Integration.Source.translateImageRaw_performs
#print axioms LCC.Integration.Source.translateHeapImageWith_performs
#print axioms LCC.Integration.Source.translateWriterImage_performs
#print axioms LCC.Integration.Source.translateImageRaw_starts
#print axioms LCC.Integration.Source.translateHeapImageStatic_starts
#print axioms LCC.Integration.Source.translateHeapImageWith_starts
#print axioms LCC.Integration.Source.translateWriterImage_starts
#print axioms LCC.Integration.Source.translateImageRaw_bootable
#print axioms LCC.Binary.Calls.checkImageRaw_runs
#print axioms LCC.Binary.Calls.Booted.exists
-- Read for the audit, not tested by it (entry 4, addendum; "Not reached").
#print axioms LCC.AArch64.Executable.linux_program
#print axioms LCC.AArch64.Executable.linux_heap_program
#print axioms LCC.AArch64.Executable.linux_units_program
#print axioms LCC.AArch64.Executable.linux_units_heap_program
#print axioms LCC.Binary.Calls.Answers.until

/-! ## 2. x86-64: from the raw text to the image -/

namespace LCC.Audit.X86

open LCC.Integration LCC.Integration.Source
open LCC.Cfrontend.C2CProof.Objects (Honest Plain)
open LCC.Binary.Calls

/-- The console library with the builtin functions satisfies both premises
    about the library. -/
theorem library : Honest console ∧ Plain console.model :=
  ⟨Honest.builtins _, plain_console_builtins⟩

/-- **Closed form of `translateImageRaw_correct`.** Two computations are
    left: the checker accepts the image for the text, and the evaluator gives
    the text a value within some budget. Both are run by
    `tests/integration/TextCorpus.lean`. -/
theorem image {opts : Pipeline.Options} {env : Cparser.Preprocess.Env} {name source candidate : String}
    {exe : ByteArray} {temps : Bool} {i : Image} {n : Nat} {r : Int32} {t : Trace}
    (checked : translateImageRaw opts env name source candidate exe temps = some i)
    (value : observe (linked console.model temps) env name source n = some (r, t)) :
    i.exe = exe ∧ ∃ pcs, Answers (AsmexpandProof.Open.meaning console) i.parts stackDepth pcs t r :=
  translateImageRaw_correct checked library.1 library.2 (observe_sound value)

/-- The same for the expanded assembly: its only behaviour is that of the text. -/
theorem text {opts : Pipeline.Options} {env : Cparser.Preprocess.Env} {name source candidate : String}
    {temps : Bool} {c : Capture} {p' q' q : Asm.program} {n : Nat} {r : Int32} {t : Trace}
    (checked : translateRaw opts env name source candidate temps = some (c, p', q', q))
    (value : observe (linked console.model temps) env name source n = some (r, t)) (b : ProgramBehavior) :
    ProgramBehaves (AsmexpandProof.Raw.semantics (AsmexpandProof.Open.meaning console)
      (AsmexpandProof.Static.marks p') q') b ↔ b = .Terminates t r :=
  (translateRaw_correct checked library.1 library.2 (observe_sound value)).1 b

-- The machine of `Answers` exists: a caller for every accepted image, and
-- console functions that obey the contract.
#check @checkImageRaw_inhabited
#check @Answers.console
#print axioms checkImageRaw_inhabited
#print axioms Answers.console

/-- **Closed form of `translateImageRaw_starts`.** Beside the two
    computations, what is left is that the imports can be served together. -/
theorem starts {opts : Pipeline.Options} {env : Cparser.Preprocess.Env} {name source candidate : String}
    {exe : ByteArray} {temps : Bool} {i : Image} {n : Nat} {r : Int32} {t : Trace}
    (checked : translateImageRaw opts env name source candidate exe temps = some i)
    (shared : shareable i.imports = true)
    (value : observe (linked Cparser.CSemantics.Objects.Console.library.model temps) env name source n = some (r, t)) :
    i.exe = exe ∧ ∃ pcs, Starts (AsmexpandProof.Open.meaning Cparser.CSemantics.Objects.Console.library) i
      stackDepth pcs t r :=
  translateImageRaw_starts checked shared (observe_sound value)

/-- **The premises of `Starts` hold together for an accepted image**, so its
    conclusion is used: for a stack pointer that is 8 modulo 16, above 2^46
    and above the segments, and an arena above it, there is a state after
    loading, and with it external functions that obey the contract. -/
theorem started {opts : Pipeline.Options} {env : Cparser.Preprocess.Env} {name source candidate : String}
    {exe : ByteArray} {temps : Bool} {i : Image} {n : Nat} {r : Int32} {t : Trace}
    (checked : translateImageRaw opts env name source candidate exe temps = some i)
    (shared : shareable i.imports = true)
    (value : observe (linked Cparser.CSemantics.Objects.Console.library.model temps) env name source n = some (r, t))
    {sp A N : Nat} (below : ∀ g ∈ segments i.exe, 0 + g.addr + g.size ≤ sp - stackDepth)
    (room : 2^46 + stackDepth ≤ sp) (aligned : sp % 16 = 8) (above : sp + 8 ≤ A) (size : 16 ≤ N)
    (high : A + N < 2^64) (s₀ : State) (flags : Nat → Flags) :
    ∃ s, Booted i 0 stackDepth s ∧ (s.regs rsp).toNat = sp ∧
      ∃ call, Obeys (AsmexpandProof.Open.meaning Cparser.CSemantics.Objects.Console.library) i.parts (arena A N)
        0 stackDepth s call := by
  obtain ⟨-, pcs, h⟩ := starts checked shared value
  obtain ⟨s, b, ar, hsp⟩ := translateImageRaw_bootable checked (bias := 0) (depth := stackDepth)
    (fun _ => rfl) (by omega) below room above size high s₀
  obtain ⟨call, obeys, -⟩ := h 0 s b (by rw [hsp]; exact aligned) A N ar flags
  exact ⟨s, b, hsp, call, obeys⟩

end LCC.Audit.X86

/-! ## 3. AArch64: from the raw text to a process -/

namespace LCC.Audit.AArch64

open LCC.AArch64 LCC.AArch64.Integration LCC.AArch64.Integration.Source
open LCC.Integration.Source (Returns)

/-- **Closed form of `compileExecutable_correct`** with the static bound on
    the stack: one computation is left. -/
theorem executable [ABI] {opts : FrontendHook.Options} {argv : List String} {fuel N : Nat}
    {env : Cparser.Preprocess.Env} {name source candidate : String} {temps : Bool} {c : Capture}
    {f : ByteArray} {bytes : List Int32} {status : Int32}
    (h : compileExecutable opts argv fuel N .bound env name source candidate temps = some (c, f, bytes, status)) :
    (∃ r t, Returns (linked device.model temps) env name source (r, t) ∧ outcome r t = some (bytes, status)) ∧
      Runs f N bytes status :=
  compileExecutable_correct h (fun h => nomatch h)

-- Linux can start every file that the compiler writes.
#check @Machine.Elf.started_exists

end LCC.Audit.AArch64

/-! ## 4. ARM: a start state exists -/

-- `Started` is not empty: the premise of `Pipeline.executable_correct` can be
-- met for every file with separate segments below 2 GiB. The proof was
-- written in this file; lane arm has moved it to `LCC/ARM/Machine/Elf.lean`.
#check @LCC.ARM.A32.Elf.started_exists
#check @LCC.ARM.A32.Elf.startable

#print axioms LCC.ARM.A32.Elf.started_exists

/-! ## 5. Files -/

/-- Whether a start state exists for a file that a compiler wrote, with the
    bytes of stack that it was compiled for. -/
def main (args : List String) : IO UInt32 := do
  let answer (file : String) (ok : Bool) (size : String) : IO UInt32 := do
    IO.println s!"{file}: {if ok then "a start state exists" else "NO start state"} with {size} bytes of stack"
    return if ok then 0 else 1
  match args with
  | ["arm", file, size] => answer file (LCC.ARM.A32.Elf.startable (← IO.FS.readBinFile file) size.toNat!) size
  | ["aarch64", file, size] =>
    answer file (LCC.AArch64.Machine.Elf.startable (← IO.FS.readBinFile file) size.toNat!) size
  | _ =>
    IO.eprintln "usage: Round3Audit.lean (arm|aarch64) FILE STACK"
    return 2

/-! ## 6. AArch64: the compiler of the driver, with instances for every class -/

namespace LCC.Audit.AArch64

open LCC.AArch64

/-- **Closed form of `AArch64.Compiler.transf_c_program_correct`** for the
    compiler that `lcc-aarch64` runs (`Pipeline.compile` gives the oracles),
    with the system calls of Linux as external functions and one way to
    split addresses. One computation is left. -/
example {o : LCC.AArch64.Pipeline.Options} {s : LCC.AArch64.Pipeline.Source} {p : LCC.AArch64.Asm.Program}
    (h : LCC.AArch64.Pipeline.compile o s = .ok p) :
    letI := SystemCalls.externalCalls
    LCC.AArch64.Complements.Refines (LCC.AArch64.Csem.semantics s.program)
      (LCC.AArch64.Asm.semantics o.abi (LCC.AArch64.Asm.Relocation.ofLow fun _ _ _ => 0) p) :=
  letI := SystemCalls.externalCalls
  LCC.AArch64.Pipeline.compile_refines _ h

/-- The same for the expanded code with a static bound on the stack. -/
example {o : LCC.AArch64.Pipeline.Options} {s : LCC.AArch64.Pipeline.Source} {N : Int} {q : LCC.AArch64.Asm.Program}
    (h : LCC.AArch64.Pipeline.expanded o s N = .ok q) :
    letI := SystemCalls.externalCalls
    letI := Machine.Elf.caller
    LCC.AArch64.Complements.Refines (LCC.AArch64.Csem.semantics s.program)
      (Expanded.semantics o.abi (LCC.AArch64.Asm.Relocation.ofLow fun _ _ _ => 0) N q) :=
  letI := SystemCalls.externalCalls
  letI := Machine.Elf.caller
  LCC.AArch64.Pipeline.expanded_refines _ h

end LCC.Audit.AArch64
