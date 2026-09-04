/-
  LCC — Lean C Compiler
  GENERATED FILE — DO NOT EDIT.
  Regenerate with `tools/translate_parser.py` (translates the
  menhir-generated `cparser/Parser.v` of CompCert).

  The completeness-validator conjunct `is_non_terminal_closed`, glued from
  its 16 state-range chunks.
-/

import LCC.Cparser.Parser_v_is_non_terminal_closed_0
import LCC.Cparser.Parser_v_is_non_terminal_closed_1
import LCC.Cparser.Parser_v_is_non_terminal_closed_2
import LCC.Cparser.Parser_v_is_non_terminal_closed_3
import LCC.Cparser.Parser_v_is_non_terminal_closed_4
import LCC.Cparser.Parser_v_is_non_terminal_closed_5
import LCC.Cparser.Parser_v_is_non_terminal_closed_6
import LCC.Cparser.Parser_v_is_non_terminal_closed_7
import LCC.Cparser.Parser_v_is_non_terminal_closed_8
import LCC.Cparser.Parser_v_is_non_terminal_closed_9
import LCC.Cparser.Parser_v_is_non_terminal_closed_10
import LCC.Cparser.Parser_v_is_non_terminal_closed_11
import LCC.Cparser.Parser_v_is_non_terminal_closed_12
import LCC.Cparser.Parser_v_is_non_terminal_closed_13
import LCC.Cparser.Parser_v_is_non_terminal_closed_14
import LCC.Cparser.Parser_v_is_non_terminal_closed_15

set_option linter.unusedVariables false

namespace LCC.Cparser.Parser

open LCC.MenhirLib

/-- The automaton satisfies `is_non_terminal_closed` (glued from the per-range
    kernel checks `parser_is_non_terminal_closed_k`). -/
theorem parser_is_non_terminal_closed :
    Validator_complete.is_non_terminal_closed automaton itemsMap = true :=
  Validator_complete.is_non_terminal_closed_of_chunks automaton itemsMap
    stateIdx 665 stateIdx_lt
    [(0, 41), (41, 83), (83, 124), (124, 166), (166, 207), (207, 249), (249, 290), (290, 332), (332, 374), (374, 415), (415, 457), (457, 498), (498, 540), (540, 581), (581, 623), (623, 665)]
    (by decide)
    (by simp only [Validator_complete.chunkAll,
      parser_is_non_terminal_closed_0, parser_is_non_terminal_closed_1, parser_is_non_terminal_closed_2, parser_is_non_terminal_closed_3, parser_is_non_terminal_closed_4, parser_is_non_terminal_closed_5, parser_is_non_terminal_closed_6, parser_is_non_terminal_closed_7, parser_is_non_terminal_closed_8, parser_is_non_terminal_closed_9, parser_is_non_terminal_closed_10, parser_is_non_terminal_closed_11, parser_is_non_terminal_closed_12, parser_is_non_terminal_closed_13, parser_is_non_terminal_closed_14, parser_is_non_terminal_closed_15,
      Bool.and_self, Bool.true_and, Bool.and_true])

end LCC.Cparser.Parser
