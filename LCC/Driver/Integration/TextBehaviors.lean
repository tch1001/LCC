/-
  The statements from raw text to the expanded Asm with behaviors on both
  sides, for the routes that came after `translateText`: units with small
  copies (`translateRaw`), with `malloc` and `free` (`translateHeap`), and
  with functions that write memory (`translateHeap_writer`).

  The `_correct` theorems say: if the text returns `r` with the events `t`,
  this is the only behavior of the code. Here the text is only asked to have
  a behavior, and then the code has exactly the behaviors of the text. So no
  behavior of the code is left unexplained by the source semantics, and none
  of the text is lost. Nothing is said about a text without a behavior.
-/
import LCC.Driver.Integration.ObjectWriter

namespace LCC.Integration.Source

open Cparser
open CSemantics.Objects (Library Model Writer)
open Cfrontend.C2CProof.Objects (Honest Plain)
open AsmexpandProof (Raw.semantics Heap.semantics Write.semantics Open.change)
open AsmexpandProof.Open (meaning)
open AsmexpandProof.Static (marks)

variable {L : Library} {opts : Pipeline.Options} {env : Preprocess.Env}
  {name source candidate : String} {c : Capture} {p' q' q : Asm.program} {temps : Bool}

/-- A text with a behavior has one result, and its behaviors are this one. -/
theorem linkedBehavior_iff {X : Model} {r : Int32} {t : Trace}
    (run : Returns (linked X temps) env name source (r, t)) (b : ProgramBehavior) :
    LinkedBehavior X env name source b temps ↔ b = .Terminates t r := by
  constructor
  · rintro ⟨v, u, hv, rfl⟩
    cases hv.unique run
    rfl
  · rintro rfl
    exact ⟨r, t, run, rfl⟩

/-- **Units with small copies:** the expanded Asm has exactly the behaviors
    of a text that has one. -/
theorem translateRaw_behaviors (h : translateRaw opts env name source candidate temps = some (c, p', q', q))
    (hL : Honest L) (hP : Plain L.model) (defined : ∃ b, LinkedBehavior L.model env name source b temps)
    (b : ProgramBehavior) :
    ProgramBehaves (Raw.semantics (meaning L) (marks p') q') b ↔
      LinkedBehavior L.model env name source b temps := by
  obtain ⟨_, r, t, run, rfl⟩ := defined
  exact ((translateRaw_correct h hL hP run).1 b).trans (linkedBehavior_iff run b).symm

/-- **Units with `malloc` and `free`:** the same, in the semantics of the
    expanded Asm with CompCert's two functions. -/
theorem translateHeap_behaviors (h : translateHeap opts env name source candidate temps = some (c, p', q', q))
    (hL : Honest L) (hP : Plain L.model)
    (defined : ∃ b, LinkedBehavior (CSemantics.Objects.heap L.model) env name source b temps)
    (b : ProgramBehavior) :
    ProgramBehaves (Heap.semantics (meaning L) (marks p') q') b ↔
      LinkedBehavior (CSemantics.Objects.heap L.model) env name source b temps := by
  obtain ⟨_, r, t, run, rfl⟩ := defined
  exact ((translateHeap_correct h hL hP run).1 b).trans (linkedBehavior_iff run b).symm

/-- **Units whose external functions write memory:** the same for every
    `Writer` that leaves the builtin functions alone and does not look at
    declared types. -/
theorem translateHeap_writer_behaviors {W : Writer}
    (h : translateHeap opts env name source candidate temps = some (c, p', q', q))
    (hW : HonestModel W.model) (hP : Plain W.model)
    (defined : ∃ b, LinkedBehavior (CSemantics.Objects.heap W.model) env name source b temps)
    (b : ProgramBehavior) :
    ProgramBehaves (Write.semantics (Open.change W) (marks p') q') b ↔
      LinkedBehavior (CSemantics.Objects.heap W.model) env name source b temps := by
  obtain ⟨_, r, t, run, rfl⟩ := defined
  exact ((translateHeap_writer h hW hP run).1 b).trans (linkedBehavior_iff run b).symm

end LCC.Integration.Source
