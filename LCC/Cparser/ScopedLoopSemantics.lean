/-
  Lexical block lifetimes for stamped typed integer locals. This variant
  supports a declaration executed afresh on successive loop iterations.
  Its entry point shares the existing checked function-header semantics.
-/
import LCC.Cparser.TransformLoopProof

namespace LCC.Cparser.CSemantics.ScopedLoops
open Loops

/-- Retain writes to all outer bindings and remove the block's local
    slots, including every shadowed write to a local. Stamps identify
    bindings, so a local with the same text as an outer name is distinct. -/
def restrict (before after : Store) : Store :=
  after.filter fun p => (before.lookup p.1).isSome

/-- Leaving a block via break or continue ends the same lifetimes as
    normal fall-through. A returned value no longer carries any slots. -/
def leave (before : Store) : Flow → Flow
  | .normal ρ => .normal (restrict before ρ)
  | .continued ρ => .continued (restrict before ρ)
  | .broken ρ => .broken (restrict before ρ)
  | .returned v => .returned v

def run : Nat → Store → C.stmt → Option Flow
  | 0, _, _ => none
  | n+1, ρ, s =>
    match s with
    | .mk (.Sblock ss) _ => leave ρ <$> TypedLoops.blockWith (run n) ρ ss
    | .mk .Sbreak _ => some (.broken ρ)
    | .mk .Scontinue _ => some (.continued ρ)
    | .mk (.Sseq s t) _ => do
        sequence (← run n ρ s) (fun σ => run n σ t)
    | .mk (.Sif a t f) _ => do
        if ← test ρ a then run n ρ t else run n ρ f
    | .mk (.Swhile a b) _ => do
        if ← test ρ a then repeatFrom (← run n ρ b) (fun σ => run n σ s)
        else return .normal ρ
    | .mk (.Sdowhile b a) _ => do
        repeatFrom (← run n ρ b) fun σ => do
          if ← test σ a then run n σ s else return .normal σ
    | .mk (.Sfor i a j b) loc => do
        let σ ← action ρ i
        if ← test σ a then
          repeatFrom (← run n σ b) fun τ => do
            let τ' ← action τ j
            run n τ' (.mk (.Sfor (.mk .Sskip loc) a j b) loc)
        else return .normal σ
    | _ => (evalStmt ρ s).map liftOutcome

def runProgram (n : Nat) (p : C.program) : Option Int32 :=
  LoopProof.observe (run n) p

theorem lookup_restrict (before after : Store) (i : Nat) :
    (restrict before after).lookup i =
    if (before.lookup i).isSome then after.lookup i else none := by
  induction after with
  | nil => simp [restrict]
  | cons p ps ih =>
    rcases p with ⟨j, v⟩
    simp only [restrict, List.filter_cons] at ih ⊢
    by_cases h : i = j
    · subst j
      cases he : (before.lookup i).isSome <;> simp [he, ih]
    · have hn : (i == j) = false := by simp [h]
      split <;> simp [List.lookup_cons, hn, ih]

/-- Every outer variable, even an uninitialized one, keeps its latest
    value. A missing slot cannot become visible at the block boundary. -/
theorem read_restrict (before after : Store) (i : Nat) :
    read (restrict before after) i =
    if (before.lookup i).isSome then read after i else none := by
  simp only [CSemantics.read, lookup_restrict]
  split <;> rfl

end LCC.Cparser.CSemantics.ScopedLoops
