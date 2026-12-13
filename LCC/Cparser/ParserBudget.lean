/-
  LCC — Lean C Compiler
  Additional checks of the generated C automaton for a step bound on
  arbitrary inputs. No assumption that a complete parse tree exists.
-/
import LCC.Cparser.ParserSize
import LCC.Cparser.Parser_auto

namespace LCC.Cparser.Parser.Budget

open LCC.MenhirLib

/-- The sum of the grammar offsets on a reachable stack is at most two.
    Positive offsets occur only for nullable nonterminals. -/
def cap : state → Int
  | .Init _ => 0
  | .Ninit n => if 0 < nodeOffset (last_symb_of_non_init_state n) then 2 else 0

theorem cap_range (s : state) : 0 ≤ cap s ∧ cap s ≤ 2 := by
  cases s
  · simp only [cap]; omega
  · rw [cap]
    split <;> omega

private def gotoBound (s : state) (nt : nonterminal) : Bool :=
  match goto_table s nt with
  | none => true
  | some d => decide (cap s + nodeOffset (.NT nt) ≤ cap (.Ninit d.val))

private def rowBound (s : state) : Bool :=
  if cap s = 0 then true else (all_list : List nonterminal).all (gotoBound s)

/-- A closing row has a default reduction that can only accept. -/
def closing (s : state) : Bool :=
  match action_table s with
  | .Default_reduce_act p =>
    (all_list : List state).all fun t => (goto_table t (prod_lhs p)).isNone
  | .Lookahead_act _ => false

private def eofRow (s : noninitstate) : Bool :=
  match last_symb_of_non_init_state s with
  | .T .EOF't => closing (.Ninit s)
  | _ => true

section
set_option maxRecDepth 50000
set_option maxHeartbeats 3000000

private theorem offsets_checked :
    (all_list : List noninitstate).all (fun s =>
      decide (nodeOffset (last_symb_of_non_init_state s) ≤ cap (.Ninit s))) = true := by
  decide +kernel

private theorem gotos_checked : (all_list : List state).all rowBound = true := by
  decide +kernel

private theorem eof_checked : (all_list : List noninitstate).all eofRow = true := by
  decide +kernel

end

theorem goto_bound {s : state} {nt : nonterminal} {d}
    (h : goto_table s nt = some d) :
    cap s + nodeOffset (.NT nt) ≤ cap (.Ninit d.val) := by
  by_cases hc : cap s = 0
  · rw [hc, Int.zero_add, congrArg nodeOffset d.property]
    exact of_decide_eq_true (List.all_eq_true.mp offsets_checked d.val (all_list_forall _))
  · have hr := List.all_eq_true.mp gotos_checked s (all_list_forall _)
    rw [rowBound, if_neg hc] at hr
    have hnt := List.all_eq_true.mp hr nt (all_list_forall _)
    rw [gotoBound, h] at hnt
    exact of_decide_eq_true hnt

theorem eof_closing {s : noninitstate} (h : Symbol.T .EOF't = last_symb_of_non_init_state s) :
    closing (.Ninit s) = true := by
  have hr := List.all_eq_true.mp eof_checked s (all_list_forall _)
  rw [eofRow, ← h] at hr
  exact hr

theorem closing_goto {s : state} {p : production}
    (hc : closing s = true) (ha : action_table s = .Default_reduce_act p)
    (t : state) : goto_table t (prod_lhs p) = none := by
  rw [closing, ha] at hc
  exact Option.isNone_iff_eq_none.mp (List.all_eq_true.mp hc t (all_list_forall _))

end LCC.Cparser.Parser.Budget
