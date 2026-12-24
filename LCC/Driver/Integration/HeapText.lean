/-
  From a raw source text with `malloc` and `free` to the expanded Asm. The checks are
  static, and the theorems hold for every library of external functions
  that read memory. `malloc` always succeeds in the source and in
  `Heap.semantics`, as in CompCert.
-/
import LCC.Driver.Integration.ObjectText
import LCC.Driver.Integration.ObjectHeap

namespace LCC.Integration.Source

open Cparser
open CSemantics.Objects (Library Model)
open Cfrontend.C2CProof.Objects (Honest Plain)
open AsmexpandProof (Heap.semantics Heap.Overflows)
open AsmexpandProof.Open (meaning)
open AsmexpandProof.Static (marks)

variable {L : Library} {opts : Pipeline.Options} {env : Preprocess.Env}
  {name source candidate : String} {t : Trace} {r : Int32}
  {c : Capture} {p' q' q : Asm.program} {temps : Bool}

/-- All checks for a unit that can call `malloc` and `free`. The result has the program
    before the expansion, whose `marks` are the positions of small copies. -/
def translateHeap (opts : Pipeline.Options) (env : Preprocess.Env) (name source candidate : String)
    (temps : Bool := false) : Option (Capture × Asm.program × Asm.program × Asm.program) := do
  let c ← scan (linked Model.none temps) opts env name source candidate
  return (c, ← compileStaticHeap opts name c temps)

/-- Without a bound on the stack. -/
def translateHeapCode (opts : Pipeline.Options) (env : Preprocess.Env) (name source candidate : String)
    (temps : Bool := false) : Option (Capture × Asm.program × Asm.program × Asm.program) := do
  let c ← scan (linked Model.none temps) opts env name source candidate
  return (c, ← compileCodeHeap opts name c temps)

theorem translateHeap_inv {X : Model} (h : translateHeap opts env name source candidate temps = some (c, p', q', q))
    (run : Returns (linked X temps) env name source (r, t)) : ∃ n,
      Input (linked X temps) opts n env name source candidate c (r, t) ∧
      compileStaticHeap opts name c temps = some (p', q', q) := by
  simp only [translateHeap, bind, pure, Option.bind_eq_some_iff] at h
  obtain ⟨c', h, _, compiled, eq⟩ := h
  cases eq
  obtain ⟨n, input⟩ := scan_input ((scan_congr (L := linked X temps) (L' := linked Model.none temps) rfl).trans h) run
  exact ⟨n, input, compiled⟩

theorem translateHeapCode_inv {X : Model}
    (h : translateHeapCode opts env name source candidate temps = some (c, p', q', q))
    (run : Returns (linked X temps) env name source (r, t)) : ∃ n,
      Input (linked X temps) opts n env name source candidate c (r, t) ∧
      compileCodeHeap opts name c temps = some (p', q', q) := by
  simp only [translateHeapCode, bind, pure, Option.bind_eq_some_iff] at h
  obtain ⟨c', h, _, compiled, eq⟩ := h
  cases eq
  obtain ⟨n, input⟩ := scan_input ((scan_congr (L := linked X temps) (L' := linked Model.none temps) rfl).trans h) run
  exact ⟨n, input, compiled⟩

/-- **From raw text to expanded Asm, for programs with `malloc` and `free`.** If the text
    returns `r` with the events `t`, then this is the only behavior of the
    expanded code, on a stack of fixed size. -/
theorem translateHeap_correct (h : translateHeap opts env name source candidate temps = some (c, p', q', q))
    (hL : Honest L) (hP : Plain L.model) (run : Returns (linked (Cparser.CSemantics.Objects.heap L.model) temps) env name source (r, t)) :
    (∀ b, ProgramBehaves (Heap.semantics (meaning L) (marks p') q') b ↔ b = .Terminates t r) ∧
      ∃ p, traceResult opts c.tr = .ok p ∧ expand opts c.tr p = .ok q := by
  obtain ⟨n, input, compiled⟩ := translateHeap_inv h run
  obtain ⟨p, hp, hq, -, hb⟩ := compileStaticHeap_behaviors compiled input.execution hL hP (unitBehaves_iff.mpr ⟨n, input.typed⟩)
  exact ⟨hb, p, hp, hq⟩

/-- **The same without a bound on the stack**: this is the only behavior, or
    the execution runs out of stack after a part of the events. -/
theorem translateHeapCode_correct (h : translateHeapCode opts env name source candidate temps = some (c, p', q', q))
    (hL : Honest L) (hP : Plain L.model) (run : Returns (linked (Cparser.CSemantics.Objects.heap L.model) temps) env name source (r, t)) :
    ((∀ b, ProgramBehaves (Heap.semantics (meaning L) (marks p') q') b ↔ b = .Terminates t r) ∨
        ∃ t₁ t₂, t = t₁ ++ t₂ ∧ Heap.Overflows (meaning L) (marks p') q' t₁) ∧
      ∃ p, traceResult opts c.tr = .ok p ∧ expand opts c.tr p = .ok q := by
  obtain ⟨n, input, compiled⟩ := translateHeapCode_inv h run
  obtain ⟨p, hp, hq, -, hb⟩ := compileCodeHeap_behaviors compiled input.execution hL hP (unitBehaves_iff.mpr ⟨n, input.typed⟩)
  exact ⟨hb, p, hp, hq⟩

end LCC.Integration.Source
