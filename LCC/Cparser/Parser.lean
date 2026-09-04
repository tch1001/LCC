/-
  LCC — Lean C Compiler
  GENERATED FILE — DO NOT EDIT.
  Regenerate with `tools/translate_parser.py` (translates the
  menhir-generated `cparser/Parser.v` of CompCert).

  The verified C parser: the two validator theorems (glued from the
  per-conjunct `Parser_v_*` modules) and the `translation_unit_file`
  entry point with its correctness and completeness theorems.
-/

import LCC.Cparser.Parser_v_is_shift_head_symbs
import LCC.Cparser.Parser_v_is_goto_head_symbs
import LCC.Cparser.Parser_v_is_shift_past_state
import LCC.Cparser.Parser_v_is_goto_past_state
import LCC.Cparser.Parser_v_is_reduce_ok
import LCC.Cparser.Parser_v_is_nullable_stable
import LCC.Cparser.Parser_v_is_first_stable
import LCC.Cparser.Parser_v_is_start_future
import LCC.Cparser.Parser_v_is_terminal_shift
import LCC.Cparser.Parser_v_is_end_reduce
import LCC.Cparser.Parser_v_is_non_terminal_goto
import LCC.Cparser.Parser_v_is_start_goto
import LCC.Cparser.Parser_v_is_non_terminal_closed

set_option linter.unusedVariables false

namespace LCC.Cparser.Parser

open LCC.MenhirLib

/-- Coq `Parser.safe`: the automaton passes the safety validator. -/
theorem parser_safe : Main.safe_validator automaton () = true := by
  simp only [Main.safe_validator, Validator_safe.is_safe,
    parser_is_shift_head_symbs, parser_is_goto_head_symbs, parser_is_shift_past_state, parser_is_goto_past_state, parser_is_reduce_ok, Bool.and_self]

/-- Coq `Parser.complete`: the automaton passes the completeness
    validator. -/
theorem parser_complete : Main.complete_validator automaton () = true := by
  simp only [Main.complete_validator, Validator_complete.is_complete,
    Validator_complete.is_complete_0,
    show Validator_complete.items_map automaton () = itemsMap from rfl,
    parser_is_nullable_stable, parser_is_first_stable, parser_is_start_future, parser_is_terminal_shift, parser_is_end_reduce, parser_is_non_terminal_goto, parser_is_start_goto, parser_is_non_terminal_closed, Bool.and_self]

/-- Coq `Parser.translation_unit_file`. -/
def translation_unit_file (log_fuel : Nat)
    (buffer : Interpreter.Buffer grammar) :
    Interpreter.ParseResult automaton (List definition) :=
  Main.parse automaton parser_safe .Init'0 log_fuel buffer

/-- Coq `Parser.translation_unit_file_correct`. -/
theorem translation_unit_file_correct (log_fuel : Nat)
    (buffer : Interpreter.Buffer grammar) :
    match translation_unit_file log_fuel buffer with
    | .Parsed_pr sem buffer_new =>
        ∃ (word : List grammar.token)
          (tree : ParseTree grammar (.NT .translation_unit_file'nt) word),
          buffer = word ++ buffer_new ∧ pt_sem tree = sem
    | _ => True := by
  have h := Main.parse_correct automaton parser_safe .Init'0 log_fuel buffer
  rcases hp : translation_unit_file log_fuel buffer with _ | _ | ⟨sem, buf⟩
  · trivial
  · trivial
  · rw [show Main.parse automaton parser_safe .Init'0 log_fuel buffer
        = .Parsed_pr sem buf from hp] at h
    exact h

/-- Coq `Parser.translation_unit_file_complete`. -/
theorem translation_unit_file_complete (log_fuel : Nat)
    (word : List grammar.token) (buffer_end : Interpreter.Buffer grammar)
    (tree : ParseTree grammar (.NT .translation_unit_file'nt) word) :
    match translation_unit_file log_fuel (word ++ buffer_end) with
    | .Fail_pr_full _ _ => False
    | .Parsed_pr output_res buffer_end_res =>
        output_res = pt_sem tree ∧ buffer_end_res = buffer_end ∧
        pt_size tree ≤ 2 ^ log_fuel
    | .Timeout_pr => 2 ^ log_fuel < pt_size tree := by
  have h := Main.parse_complete automaton parser_safe .Init'0 log_fuel word
    buffer_end parser_complete tree
  rcases hp : translation_unit_file log_fuel (word ++ buffer_end) with
    ⟨st, tok⟩ | _ | ⟨sem, buf⟩ <;>
    rw [show Main.parse automaton parser_safe .Init'0 log_fuel
        (word ++ buffer_end) = _ from hp] at h <;>
    exact h

end LCC.Cparser.Parser
