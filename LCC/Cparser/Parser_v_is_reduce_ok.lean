/-
  LCC — Lean C Compiler
  GENERATED FILE — DO NOT EDIT.
  Regenerate with `tools/translate_parser.py` (translates the
  menhir-generated `cparser/Parser.v` of CompCert).

  The safety-validator conjunct `is_reduce_ok`, glued from
  its 16 state-range chunks.
-/

import LCC.Cparser.Parser_v_is_reduce_ok_0
import LCC.Cparser.Parser_v_is_reduce_ok_1
import LCC.Cparser.Parser_v_is_reduce_ok_2
import LCC.Cparser.Parser_v_is_reduce_ok_3
import LCC.Cparser.Parser_v_is_reduce_ok_4
import LCC.Cparser.Parser_v_is_reduce_ok_5
import LCC.Cparser.Parser_v_is_reduce_ok_6
import LCC.Cparser.Parser_v_is_reduce_ok_7
import LCC.Cparser.Parser_v_is_reduce_ok_8
import LCC.Cparser.Parser_v_is_reduce_ok_9
import LCC.Cparser.Parser_v_is_reduce_ok_10
import LCC.Cparser.Parser_v_is_reduce_ok_11
import LCC.Cparser.Parser_v_is_reduce_ok_12
import LCC.Cparser.Parser_v_is_reduce_ok_13
import LCC.Cparser.Parser_v_is_reduce_ok_14
import LCC.Cparser.Parser_v_is_reduce_ok_15

set_option linter.unusedVariables false

namespace LCC.Cparser.Parser

open LCC.MenhirLib

theorem parser_is_reduce_ok :
    Validator_safe.is_reduce_ok automaton = true :=
  Validator_safe.is_reduce_ok_of_chunks automaton
    stateIdx 665 stateIdx_lt
    [(0, 41), (41, 83), (83, 124), (124, 166), (166, 207), (207, 249), (249, 290), (290, 332), (332, 374), (374, 415), (415, 457), (457, 498), (498, 540), (540, 581), (581, 623), (623, 665)]
    (by decide)
    (by simp only [Validator_safe.stateChunkAll,
      parser_is_reduce_ok_0, parser_is_reduce_ok_1, parser_is_reduce_ok_2, parser_is_reduce_ok_3, parser_is_reduce_ok_4, parser_is_reduce_ok_5, parser_is_reduce_ok_6, parser_is_reduce_ok_7, parser_is_reduce_ok_8, parser_is_reduce_ok_9, parser_is_reduce_ok_10, parser_is_reduce_ok_11, parser_is_reduce_ok_12, parser_is_reduce_ok_13, parser_is_reduce_ok_14, parser_is_reduce_ok_15,
      Bool.and_self, Bool.true_and, Bool.and_true])

end LCC.Cparser.Parser
