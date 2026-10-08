/-
  LCC — Lean C Compiler
  GENERATED FILE — DO NOT EDIT.
  Regenerate with `tools/translate_parser.py` (translates the
  menhir-generated `cparser/Parser.v` of CompCert).

  Kernel check of the safety-validator conjunct `is_shift_past_state`
  on state indices [623, 665) (chunk 15 of 16).
-/

import LCC.Cparser.Parser_ntc
import LCC.MenhirLib.Validator_safe_split

set_option linter.unusedVariables false

namespace LCC.Cparser.Parser

open LCC.MenhirLib

/-! ## One validator conjunct, kernel-checked

    Coq proves `safe_validator tt = true` and
    `complete_validator tt = true` by a single `eq_refl`.  Here each
    conjunct is checked in its own module (its own `lean` process):
    Lean keeps a declaration's whole `whnf` cache alive until it is
    finished, and on tables this size the memory of the conjuncts
    adds up inside one process instead of taking the maximum.

    `decide +kernel` rather than `rfl`: it hands the reduction straight
    to the kernel instead of running it twice (once in the elaborator's
    `whnf`, once in the kernel), which halves the time here.  It is
    ordinary kernel reduction — it introduces no axioms, unlike
    `native_decide`. -/

set_option maxRecDepth 10000000
set_option maxHeartbeats 0

theorem parser_is_shift_past_state_15 :
    Validator_safe.stateChunk automaton stateIdx
      (Validator_safe.shiftPastStateBody automaton) 623 665 = true := by
  decide +kernel

end LCC.Cparser.Parser
