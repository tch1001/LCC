/-
  From a raw C text that calls `malloc` and `free` to expanded assembly.

  The two functions have the meaning of CompCert: `malloc` returns a new block
  of its memory model, and always succeeds; `free` takes the permissions of
  the block away. The typed semantics counts them as effects, so that an
  expression whose evaluation orders differ in what they see of a block has
  no meaning. All languages down to the expanded assembly give the calls this
  meaning. What the code of a C library does with bytes of the machine is not
  part of the statements here.
-/
import LCC.AArch64.Integration.SourceText

namespace LCC.AArch64.Integration

open Cparser.CSemantics (Objects.Model Objects.Library Objects.heap)
open Cfrontend.C2CProof.Objects (Agrees AgreesAs Honest Plain baseAtom)

variable [abi : ABI]

/-- `malloc` and `free` next to other functions. -/
theorem serves_heap [ExternalCalls] {X : Objects.Model} (h : Agrees X) : Serves (Objects.heap X) false :=
  ⟨_, AgreesAs.heap h, fun h => by cases h⟩

theorem serves_heap_console : @Serves console.calls (Objects.heap console.model) false :=
  letI := console.calls
  serves_heap agrees_console

namespace Source

open LCC.Integration.Source (Returns)
open LCC.Cparser Cparser.CSemantics

variable {opts : FrontendHook.Options} {argv : List String} {fuel steps : Nat} {N : Int}
  {env : Preprocess.Env} {name source candidate : String} {c : Capture}
  {q q' : Asm.Program} {t : Trace} {r : Int32} {temps : Bool}

/-- `translate` for texts with calls of `malloc` and `free`. -/
def translateHeap (opts : FrontendHook.Options) (argv : List String) (N : Int) (env : Preprocess.Env)
    (name source candidate : String) (temps : Bool := false) : Option (Capture × Asm.Program × Asm.Program) :=
  translate opts argv N env name source candidate temps (late := false)

/-- **From a raw text with `malloc` and `free` to expanded assembly, without
    running it.** If the text ends with the events `t` and the exit value `r`,
    so does the expanded program, and it has no other behavior. The other
    external functions have any meaning `X`. -/
theorem translateHeap_correct [ExternalCalls] {X : Objects.Model} (hX : Agrees X) (hP : Plain X)
    (h : translateHeap opts argv N env name source candidate temps = some (c, q', q))
    (run : Returns (linked (Objects.heap X) temps) env name source (r, t)) :
    Compiled opts argv name candidate c N q ∧
      restore (baseAtom c.tr.c2cState c.tr.cAst) (importsOf c.tr) q' = q ∧
      Levels (pipeline opts argv) (wideSource c.tr) N (.Terminates t r) q' :=
  translate_correct (serves_heap hX) (plain_heap hP) h run

/-- For a library of functions that read memory and print. No premise about
    external functions is left but that the library has no function with the
    name of a builtin function or of `malloc` and `free`. -/
theorem translateHeap_library {L : Objects.Library} (hL : Honest L) (hP : Plain L.model)
    (h : translateHeap opts argv N env name source candidate temps = some (c, q', q))
    (run : Returns (linked (Objects.heap L.model) temps) env name source (r, t)) :
    letI := L.calls
    Compiled opts argv name candidate c N q ∧
      restore (baseAtom c.tr.c2cState c.tr.cAst) (importsOf c.tr) q' = q ∧
      Levels (pipeline opts argv) (wideSource c.tr) N (.Terminates t r) q' :=
  letI := L.calls
  translateHeap_correct (Agrees.library L hL) hP h run

/-- The same with a run of the text, and one of the Mach form that finds the
    stack, for programs with recursion. -/
def compileHeapRun (opts : FrontendHook.Options) (argv : List String) (fuel steps : Nat) (N : Int)
    (env : Preprocess.Env) (name source candidate : String) (temps : Bool := false) :
    Option (Capture × (Asm.Program × Asm.Program) × Int32 × Trace) :=
  compileRun (Objects.heap console.model) opts argv fuel steps N env name source candidate temps (late := false)

theorem compileHeapRun_correct
    (h : compileHeapRun opts argv fuel steps N env name source candidate temps = some (c, (q', q), r, t)) :
    letI := console.calls
    Returns (linked (Objects.heap console.model) temps) env name source (r, t) ∧
      (∃ warnings, Pipeline.parse (pipeline opts argv) name candidate =
        .ok (Pipeline.source c.tr, warnings)) ∧
      Pipeline.unbounded (pipeline opts argv) (Pipeline.source c.tr) = .ok q ∧
      restore (baseAtom c.tr.c2cState c.tr.cAst) (importsOf c.tr) q' = q ∧
      Levels (pipeline opts argv) (wideSource c.tr) N (.Terminates t r) q' :=
  letI := console.calls
  compileRun_correct serves_heap_console (plain_heap plain_console_builtins) h

end Source
end LCC.AArch64.Integration
