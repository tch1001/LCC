/-
  LCC — Lean C Compiler
  GENERATED FILE — DO NOT EDIT.
  Regenerate with `tools/translate_parser.py` (translates the
  menhir-generated `cparser/Parser.v` of CompCert).

  The safety-validator conjunct `is_shift_past_state`, glued from
  its 16 state-range chunks.
-/

import LCC.Cparser.Parser_v_is_shift_past_state_0
import LCC.Cparser.Parser_v_is_shift_past_state_1
import LCC.Cparser.Parser_v_is_shift_past_state_2
import LCC.Cparser.Parser_v_is_shift_past_state_3
import LCC.Cparser.Parser_v_is_shift_past_state_4
import LCC.Cparser.Parser_v_is_shift_past_state_5
import LCC.Cparser.Parser_v_is_shift_past_state_6
import LCC.Cparser.Parser_v_is_shift_past_state_7
import LCC.Cparser.Parser_v_is_shift_past_state_8
import LCC.Cparser.Parser_v_is_shift_past_state_9
import LCC.Cparser.Parser_v_is_shift_past_state_10
import LCC.Cparser.Parser_v_is_shift_past_state_11
import LCC.Cparser.Parser_v_is_shift_past_state_12
import LCC.Cparser.Parser_v_is_shift_past_state_13
import LCC.Cparser.Parser_v_is_shift_past_state_14
import LCC.Cparser.Parser_v_is_shift_past_state_15

set_option linter.unusedVariables false

namespace LCC.Cparser.Parser

open LCC.MenhirLib

theorem parser_is_shift_past_state :
    Validator_safe.is_shift_past_state automaton = true :=
  Validator_safe.is_shift_past_state_of_chunks automaton
    stateIdx 665 stateIdx_lt
    [(0, 41), (41, 83), (83, 124), (124, 166), (166, 207), (207, 249), (249, 290), (290, 332), (332, 374), (374, 415), (415, 457), (457, 498), (498, 540), (540, 581), (581, 623), (623, 665)]
    (by decide)
    (by simp only [Validator_safe.stateChunkAll,
      parser_is_shift_past_state_0, parser_is_shift_past_state_1, parser_is_shift_past_state_2, parser_is_shift_past_state_3, parser_is_shift_past_state_4, parser_is_shift_past_state_5, parser_is_shift_past_state_6, parser_is_shift_past_state_7, parser_is_shift_past_state_8, parser_is_shift_past_state_9, parser_is_shift_past_state_10, parser_is_shift_past_state_11, parser_is_shift_past_state_12, parser_is_shift_past_state_13, parser_is_shift_past_state_14, parser_is_shift_past_state_15,
      Bool.and_self, Bool.true_and, Bool.and_true])

end LCC.Cparser.Parser
