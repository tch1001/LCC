/-
  LCC — Lean C Compiler
  GENERATED FILE — DO NOT EDIT.
  Regenerate with `tools/translate_parser.py` (translates the
  menhir-generated `cparser/Parser.v` of CompCert).

  The `Automaton` instance of the C grammar and its LR(1) item map.
-/

import LCC.Cparser.Parser_tables4
import LCC.Cparser.Parser_tables5
import LCC.Cparser.Parser_tables6
import LCC.Cparser.Parser_tables7

set_option linter.unusedVariables false

namespace LCC.Cparser.Parser

open LCC.MenhirLib

/-- Coq module `Aut` as a MenhirLib `Automaton`. -/
def automaton : Automaton grammar where
  noninitstate := noninitstate
  NonInitStateAlph := noninitstateAlph
  initstate := initstate
  InitStateAlph := initstateAlph
  last_symb_of_non_init_state := last_symb_of_non_init_state
  start_nt := start_nt
  action_table := action_table
  goto_table := goto_table
  past_symb_of_non_init_state := past_symb_of_non_init_state
  past_state_of_non_init_state := past_state_of_non_init_state
  items_of_state := items_of_state
  nullable_nterm := nullable_nterm
  first_nterm := first_nterm

/-- The LR(1) item map of the automaton (Coq: `items_map tt`). -/
def itemsMap : StateProdPosMap automaton :=
  Validator_complete.items_map automaton ()

end LCC.Cparser.Parser
