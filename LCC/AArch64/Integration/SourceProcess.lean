/-
  From a raw C text to a process of the A64 machine. The text may define all
  functions that it uses, or call `putchar`, whose code comes with the
  loader. The preprocessor, the front end and the compiler are those of
  SourceText, the encoder and the loader those of MachineCompiler. No
  assembler or linker takes part. What the kernel does for `write` is
  described by `Machine.Kernel`.
-/
import LCC.AArch64.Integration.Process
import LCC.AArch64.Integration.SourceText

namespace LCC.AArch64.Integration.Source

open LCC.Integration.Source (Returns)
open LCC.Cparser Cparser.CSemantics
open Machine

variable [abi : ABI] {opts : FrontendHook.Options} {argv : List String} {fuel N lo : Nat}
  {env : Preprocess.Env} {name source candidate : String} {c : Capture}
  {q : Asm.Program} {t : Trace} {r : Int32} {i : Loading}

/-- Put the program into memory from address `lo` on, with the code of
    `putchar` if it is used, if the program calls no other function. -/
def place (N lo : Nat) (q : Asm.Program) : Option Loading :=
  if onlyPutchar q && onlyStubs q then load q lo N Machine.stub else none

/-- The compiler with all checks for `N` bytes of stack, and the loader. The
    last results are what `main` returns and the events of `putchar`. -/
def compileProcess (opts : FrontendHook.Options) (argv : List String) (fuel N lo : Nat)
    (env : Preprocess.Env) (name source candidate : String) :
    Option (Capture × (Asm.Program × Loading) × Int32 × Trace) :=
  through (linked console.model) (fun c => do
    let q ← compileLinked opts argv name c N
    return (q, ← place N lo q)) opts fuel env name source candidate

/-- **From a raw text to a running process.** If all checks succeed, the text
    returns `r` with the events `t`. In every state in which the operating
    system may launch the image, the words in memory, fetched and executed
    one by one, write the bytes that `t` prints with one system call for
    each, and `main` returns `r`. With a kernel that writes each byte, they
    do nothing else. -/
theorem compileProcess_correct
    (h : compileProcess opts argv fuel N lo env name source candidate = some (c, (q, i), r, t))
    {s : MState} (launch : Launch i N s) :
    Returns (linked console.model) env name source (r, t) ∧
      Compiled opts argv name candidate c N q ∧ load q lo N Machine.stub = some i ∧
      ∀ b, ProgramBehaves (process (LCC.Genv.to_senv (LCC.Genv.globalenv q)) s) b ∧ possible_behavior writing b ↔
        b = .Terminates (writes (Objects.Console.printed t)) r := by
  letI := console.calls
  obtain ⟨h, stage⟩ := through_iff.mp h
  obtain ⟨q', compiled, stage⟩ := Option.bind_eq_some_iff.mp stage
  obtain ⟨i', placed, eq⟩ := Option.bind_eq_some_iff.mp stage
  cases eq
  unfold place at placed
  split at placed <;> try contradiction
  rename_i ok
  simp only [Bool.and_eq_true] at ok
  obtain ⟨returns, compiled, levels⟩ :=
    compileWith_correct agrees_console (through_iff.mpr ⟨h, compiled⟩)
  exact ⟨returns, compiled, placed,
    process_exact (fun rel => (levels.expanded rel _).mpr rfl) ok.1 placed ok.2 launch⟩

/-- There is such a state for every image. -/
theorem compileProcess_launch
    (h : compileProcess opts argv fuel N lo env name source candidate = some (c, (q, i), r, t)) :
    Launch i N i.start := by
  obtain ⟨_, stage⟩ := through_iff.mp h
  obtain ⟨q', _, stage⟩ := Option.bind_eq_some_iff.mp stage
  obtain ⟨i', placed, eq⟩ := Option.bind_eq_some_iff.mp stage
  cases eq
  unfold place at placed
  split at placed <;> try contradiction
  exact load_start placed

end LCC.AArch64.Integration.Source
