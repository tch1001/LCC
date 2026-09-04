/-
  LCC — Lean C Compiler
  GENERATED FILE — DO NOT EDIT.
  Regenerate with `tools/translate_parser.py` (translates the
  menhir-generated `cparser/Parser.v` of CompCert).

  Kernel check of the completeness-validator conjunct `is_terminal_shift`.
-/

import LCC.Cparser.Parser_auto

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

/-- Kernel-checked: the automaton satisfies `is_terminal_shift`. -/
theorem parser_is_terminal_shift :
    Validator_complete.is_terminal_shift automaton itemsMap = true := by
  decide +kernel

end LCC.Cparser.Parser
