/-
  LCC — Lean C Compiler
  GENERATED FILE — DO NOT EDIT.
  Regenerate with `tools/translate_parser.py` (translates the
  menhir-generated `cparser/Parser.v` of CompCert).

  State indexing for the state-range split of the
  `is_non_terminal_closed` check (see `Validator_complete_split`).
-/

import LCC.Cparser.Parser_auto
import LCC.MenhirLib.Validator_complete_split

set_option linter.unusedVariables false

namespace LCC.Cparser.Parser

open LCC.MenhirLib

/-- Index of a state, for the state-range split of the
    `is_non_terminal_closed` check: the initial state is `0`,
    `Ninit s` is `s.val + 1`. -/
def stateIdx : automaton.state → Nat
  | .Init _ => 0
  | .Ninit s => s.val + 1

theorem stateIdx_lt : ∀ s, stateIdx s < 665 := by
  intro s
  cases s with
  | Init _ => show (0 : Nat) < _; decide
  | Ninit s => exact Nat.succ_lt_succ s.isLt

end LCC.Cparser.Parser
