/-
  LCC — Lean C Compiler
  Port of MenhirLib `Main.v` — the packaged entry point of the verified
  LR(1) parser: the two validators, `parse` (guarded by the safety
  validator), and the correctness theorem.

  Conventions and deviations:
  - Coq's functor `Make(Aut)` becomes the namespace `Main` with
    `variable {G : Grammar} (A : Automaton G)`.
  - `parse_complete` and `unambiguity` need `Interpreter_complete.v`,
    which is not ported yet; they are deferred with
    `TODO(menhir-complete)` markers below.  `complete_validator` is
    already provided (Validator_complete is ported), so adding them
    later requires no reshaping of this file — only two new theorems
    delegating to `Interpreter_complete`.

  Coq source: MenhirLib/Main.v.
-/
import LCC.MenhirLib.Interpreter_correct
import LCC.MenhirLib.Validator_complete

namespace LCC.MenhirLib

namespace Main

open Interpreter

variable {G : Grammar} (A : Automaton G)

/-- `Main.complete_validator`. -/
def complete_validator : Unit → Bool := Validator_complete.is_complete A

/-- `Main.safe_validator`. -/
def safe_validator : Unit → Bool := Validator_safe.is_safe A

/-- `Main.parse`: run the interpreter, requiring only the (boolean,
    kernel-checkable) safety validator.  `log_n_steps` is the base-2
    logarithm of the number of steps (see `Interpreter.parse_fix`). -/
def parse (hsafe : safe_validator A () = true) (init : A.initstate)
    (log_n_steps : Nat) (buffer : Buffer G) :
    ParseResult A (G.symbol_semantic_type (.NT (A.start_nt init))) :=
  Interpreter.parse A (Validator_safe.safe_is_validator A hsafe) init buffer
    log_n_steps

/-- `Main.parse_correct`: correction theorem — a `Parsed_pr` result is
    the semantics of a parse tree of the consumed input. -/
theorem parse_correct (hsafe : safe_validator A () = true)
    (init : A.initstate) (log_n_steps : Nat) (buffer : Buffer G) :
    match parse A hsafe init log_n_steps buffer with
    | .Parsed_pr sem buffer_new =>
        ∃ (word : List G.token)
          (pt : ParseTree G (.NT (A.start_nt init)) word),
          buffer = word ++ buffer_new ∧ pt_sem pt = sem
    | _ => True :=
  Interpreter_correct.parse_correct A init
    (Validator_safe.safe_is_validator A hsafe) buffer log_n_steps

-- TODO(menhir-complete): next wave — `Main.parse_complete` (Coq: needs
-- `Interpreter_complete.Make`, not yet ported).  Shape to add here:
--   theorem parse_complete (hsafe : safe_validator A () = true)
--       (init : A.initstate) (log_n_steps : Nat) (word : List G.token)
--       (buffer_end : Buffer G)
--       (hcomp : complete_validator A () = true)
--       (tree : ParseTree G (.NT (A.start_nt init)) word) :
--       match parse A hsafe init log_n_steps (word ++ buffer_end) with
--       | .Fail_pr_full _ _ => False
--       | .Parsed_pr sem_res buffer_end_res =>
--           sem_res = pt_sem tree ∧ buffer_end_res = buffer_end ∧
--           pt_size tree ≤ 2 ^ log_n_steps
--       | .Timeout_pr => 2 ^ log_n_steps < pt_size tree := ...

-- TODO(menhir-complete): next wave — `Main.unambiguity` (also needs
-- `parse_complete`; its Coq proof builds the constant buffer
-- `cofix buf_end := tok :: buf_end`, which is `⟨fun _ => tok⟩` with
-- our stream representation).

end Main

/-! ## Tests

    End-to-end smoke test for the interpreter on the toy grammar of the
    foundations wave (`S → ε`, one initial state that default-reduces
    and accepts).  The `Alphabet` instances for `Unit`/`Empty` are the
    canonical ones (registered globally; harmless — the generated
    parser uses its own `Numbered` types). -/

namespace Main.Tests

open Interpreter

instance : Numbered Unit where
  inj _ := 0
  surj _ := ()
  surj_inj_compat _ := rfl
  inj_bound := 1
  inj_bound_spec _ := Nat.zero_lt_one

instance : Comparable Empty where
  compare e := nomatch e
  compare_antisym e := nomatch e
  compare_trans e := nomatch e

instance : ComparableLeibnizEq Empty where
  compare_eq e := nomatch e

instance : Finite Empty where
  all_list := []
  all_list_forall e := nomatch e

instance : Alphabet Empty where
  AlphabetComparable := inferInstance
  AlphabetComparableLeibnizEq := inferInstance
  AlphabetFinite := inferInstance

/-- Toy grammar: one terminal (EOF), one nonterminal `S`, one
    production `S → ε`; all semantic values are `Unit`. -/
def toyG : Grammar where
  terminal := Unit
  nonterminal := Unit
  TerminalAlph := inferInstance
  NonTerminalAlph := inferInstance
  symbol_semantic_type _ := Unit
  production := Unit
  ProductionAlph := inferInstance
  prod_lhs _ := ()
  prod_rhs_rev _ := []
  prod_action _ := ()
  token := Unit
  token_term _ := ()
  token_sem _ := ()

/-- Toy automaton: a single initial state that default-reduces
    `S → ε`; no goto entry, so the reduction accepts. -/
def toyA : Automaton toyG where
  noninitstate := Empty
  NonInitStateAlph := inferInstance
  initstate := Unit
  InitStateAlph := inferInstance
  last_symb_of_non_init_state e := nomatch e
  start_nt _ := ()
  action_table _ := .Default_reduce_act ()
  goto_table _ _ := none
  past_symb_of_non_init_state e := nomatch e
  past_state_of_non_init_state e := nomatch e
  items_of_state _ := []
  nullable_nterm _ := true
  first_nterm _ := []

/-- The toy automaton passes the safety validator by kernel
    reduction. -/
theorem toy_safe : safe_validator toyA () = true := rfl

/-- An infinite stream of EOF tokens. -/
def toyBuffer : Buffer toyG := ⟨fun _ => ()⟩

/-- Parsing the empty word with the toy automaton succeeds
    (kernel-checked). -/
example :
    (match Main.parse toyA toy_safe () 2 toyBuffer with
     | .Parsed_pr _ _ => true
     | _ => false) = true := rfl

/-- The same smoke test through the compiler (`#eval`). -/
def toyParseResult : String :=
  match Main.parse toyA toy_safe () 2 toyBuffer with
  | .Parsed_pr _ _ => "Parsed"
  | .Timeout_pr => "Timeout"
  | .Fail_pr_full _ _ => "Fail"

#eval toyParseResult

end Main.Tests

end LCC.MenhirLib
