/-
  LCC — Lean C Compiler
  End-of-file discipline of the generated grammar. The LR soundness theorem
  supplies a prefix of an infinite input. Proving that the prefix contains
  exactly one final EOF lets us recover the precise finite source word.
-/
import LCC.Cparser.Parser_tables2
import LCC.MenhirLib.Interpreter

namespace LCC.Cparser.Parser

open LCC.MenhirLib

/-- A finite parser word with exactly one EOF in final position. -/
def Terminated (word : List token) : Prop :=
  ∃ body, word = body ++ [.EOF ()] ∧ ∀ t ∈ body, t ≠ .EOF ()

/-- Both the EOF terminal and the whole-file nonterminal must derive
    terminated words. All other symbols must derive EOF-free words. -/
private def endMark : symbol → Bool
  | .T .EOF't | .NT .translation_unit_file'nt => true
  | _ => false

/-- Menhir stores right-hand sides in reverse order. An EOF-producing
    symbol can only occur first in this list. -/
private def checkRev : List symbol → Option Bool
  | [] => some false
  | hd :: tl => if checkRev tl = some false then some (endMark hd) else none

private def checkRule (p : production) : Bool :=
  checkRev (prod_rhs_rev p) == some (endMark (.NT (prod_lhs p)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem rules_checked : (all_list : List production).all checkRule = true := by
  decide +kernel

private theorem rule_shape (p : production) :
    checkRev (prod_rhs_rev p) = some (endMark (.NT (prod_lhs p))) :=
  eq_of_beq (List.all_eq_true.mp rules_checked p (all_list_forall p))

private def WordShape (ends : Bool) (word : List token) : Prop :=
  if ends then Terminated word else ∀ t ∈ word, t ≠ .EOF ()

private theorem terminal_shape (t : token) :
    WordShape (endMark (.T (token_term t))) [t] := by
  cases t <;> first
    | exact fun _ h => by cases List.mem_singleton.mp h; intro h; cases h
    | exact ⟨[], rfl, by simp⟩

private theorem append_shape {u v : List token} {b : Bool}
    (hu : WordShape false u) (hv : WordShape b v) : WordShape b (u ++ v) := by
  cases b with
  | false =>
    intro t ht
    exact (List.mem_append.mp ht).elim (hu t) (hv t)
  | true =>
    obtain ⟨body, rfl, hbody⟩ := hv
    refine ⟨u ++ body, (List.append_assoc ..).symm, ?_⟩
    intro t ht
    exact (List.mem_append.mp ht).elim (hu t) (hbody t)

private theorem tree_shape {s : grammar.symbol} {word : List grammar.token}
    (tree : ParseTree grammar s word) : WordShape (endMark s) word := by
  refine ParseTree.rec
    (motive_1 := fun head w _ => WordShape (endMark head) w)
    (motive_2 := fun heads w _ => ∀ b, checkRev heads = some b → WordShape b w)
    terminal_shape ?_ ?_ ?_ tree
  · intro p _ _ ih
    exact ih _ (rule_shape p)
  · intro b hb
    cases Option.some.inj hb
    exact fun _ ht => nomatch ht
  · intro heads w _ head v _ ih₁ ih₂ b hb
    change (if checkRev heads = some false then some (endMark head) else none) = some b at hb
    split at hb
    · rename_i h
      cases Option.some.inj hb
      exact append_shape (ih₁ _ h) ih₂
    · contradiction

/-- A derivation for a translation unit necessarily consumes one and
    only one EOF, including the production for an empty file. -/
theorem translation_unit_file_terminated {word : List token}
    (tree : ParseTree grammar (.NT .translation_unit_file'nt) word) :
    Terminated word :=
  tree_shape tree

private theorem app_cons_inj {x y : grammar.token} {xs ys : List grammar.token}
    {b c : Interpreter.Buffer grammar} (h : (x :: xs) ++ b = (y :: ys) ++ c) :
    x = y ∧ xs ++ b = ys ++ c := by
  exact ⟨congrArg Interpreter.Buffer.head h, by
    simpa only [Interpreter.cons_app_buf, Interpreter.Buffer.tail_cons]
      using congrArg Interpreter.Buffer.tail h⟩

/-- EOF-delimited words are unique as prefixes of a buffer, even when
    the underlying stream repeats EOF forever. -/
theorem Terminated.unique {w v : List token} {b c : Interpreter.Buffer grammar}
    (hw : Terminated w) (hv : Terminated v)
    (h : Interpreter.app_buf w b = Interpreter.app_buf v c) : w = v ∧ b = c := by
  obtain ⟨xs, rfl, hx⟩ := hw
  obtain ⟨ys, rfl, hy⟩ := hv
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact ⟨rfl, (app_cons_inj h).2⟩
    | cons y ys => exact False.elim (hy y (by simp) (app_cons_inj h).1.symm)
  | cons x xs ih =>
    cases ys with
    | nil => exact False.elim (hx x (by simp) (app_cons_inj h).1)
    | cons y ys =>
      obtain ⟨rfl, htail⟩ := app_cons_inj h
      obtain ⟨heq, hb⟩ := ih (fun t ht => hx t (by simp [ht])) ys
        (fun t ht => hy t (by simp [ht])) htail
      exact ⟨congrArg (List.cons x) heq, hb⟩

end LCC.Cparser.Parser
