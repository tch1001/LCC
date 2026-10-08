/-
  LCC — Lean C Compiler
  Port of MenhirLib `Main.v` — the packaged entry point of the verified
  LR(1) parser: the two validators, `parse` (guarded by the safety
  validator), and the correctness theorem.

  Conventions and deviations:
  - Coq's functor `Make(Aut)` becomes the namespace `Main` with
    `variable {G : Grammar} (A : Automaton G)`.
  - `parse_complete` and `unambiguity` delegate to
    `Interpreter_complete.lean` (Coq: `Interpreter_complete.Make`);
    Coq's `inhabited token` hypothesis of `unambiguity` is
    `Nonempty G.token`.

  Coq source: MenhirLib/Main.v.
-/
import LCC.MenhirLib.Interpreter_correct
import LCC.MenhirLib.Interpreter_complete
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

/-- `Main.parse_complete`: completeness theorem — when a parse tree for
    `word` exists and the (boolean, kernel-checkable) completeness
    validator passes, `parse` cannot fail: it either parses `word`
    with the tree's semantics, or times out only when the fuel is too
    small for the tree's size. -/
theorem parse_complete (hsafe : safe_validator A () = true)
    (init : A.initstate) (log_n_steps : Nat) (word : List G.token)
    (buffer_end : Buffer G)
    (hcomp : complete_validator A () = true)
    (tree : ParseTree G (.NT (A.start_nt init)) word) :
    match parse A hsafe init log_n_steps (word ++ buffer_end) with
    | .Fail_pr_full _ _ => False
    | .Parsed_pr sem_res buffer_end_res =>
        sem_res = pt_sem tree ∧ buffer_end_res = buffer_end ∧
        pt_size tree ≤ 2 ^ log_n_steps
    | .Timeout_pr => 2 ^ log_n_steps < pt_size tree :=
  Interpreter_complete.parse_complete A
    (Validator_safe.safe_is_validator A hsafe) init word buffer_end
    (Validator_complete.complete_is_validator A hcomp) tree log_n_steps

/-- `Main.unambiguity`: two parse trees of the same word (for the same
    entry point) have the same semantics.  Coq's constant buffer
    `cofix buf_end := tok :: buf_end` is `Buffer.ofFn (fun _ => tok)` in the
    stream representation. -/
theorem unambiguity (hsafe : safe_validator A () = true)
    (hcomp : complete_validator A () = true) (htok : Nonempty G.token)
    (init : A.initstate) (word : List G.token)
    (tree1 tree2 : ParseTree G (.NT (A.start_nt init)) word) :
    pt_sem tree1 = pt_sem tree2 := by
  obtain ⟨tok⟩ := htok
  have hpow : ∀ n : Nat, n < 2 ^ n := by
    intro n
    induction n with
    | zero => decide
    | succ k ih =>
        rw [Nat.pow_succ, Nat.mul_two]
        exact Nat.lt_of_lt_of_le (Nat.succ_lt_succ ih)
          (Nat.add_le_add_left (Nat.one_le_two_pow) _)
  have h1 := parse_complete A hsafe init (pt_size tree1) word
    (Buffer.ofFn (fun _ => tok)) hcomp tree1
  have h2 := parse_complete A hsafe init (pt_size tree1) word
    (Buffer.ofFn (fun _ => tok)) hcomp tree2
  rcases hp : parse A hsafe init (pt_size tree1)
      (word ++ Buffer.ofFn (fun _ => tok)) with ⟨st, tok'⟩ | _ | ⟨sem, buff⟩
  · rw [hp] at h1
    exact h1.elim
  · rw [hp] at h1
    have h1' : 2 ^ pt_size tree1 < pt_size tree1 := h1
    exact absurd (Nat.lt_trans h1' (hpow (pt_size tree1)))
      (Nat.lt_irrefl _)
  · rw [hp] at h1 h2
    obtain ⟨e1, _, _⟩ := h1
    obtain ⟨e2, _, _⟩ := h2
    exact e1.symm.trans e2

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
def toyBuffer : Buffer toyG := Buffer.ofFn (fun _ => ())

private abbrev indexedTokenGrammar : Grammar :=
  { toyG with
    token := Nat
    token_term := fun _ => ()
    token_sem := fun _ => () }

private def advanceBuffer {G : Grammar} : Nat → Buffer G → Buffer G
  | 0, buffer => buffer
  | count + 1, buffer => advanceBuffer count buffer.tail

private theorem advanceBuffer_buf {G : Grammar} (count : Nat)
    (buffer : Buffer G) (index : Nat) :
    (advanceBuffer count buffer).buf index = buffer.buf (index + count) := by
  induction count generalizing buffer with
  | zero => rfl
  | succ count inductionHypothesis =>
      simp only [advanceBuffer, inductionHypothesis, Buffer.buf_tail, Nat.add_assoc]

example :
    (advanceBuffer 3 (Buffer.ofFn (G := indexedTokenGrammar) id)).head = 3 := rfl

#guard (advanceBuffer 100000 (Buffer.ofFn (G := indexedTokenGrammar) id)).head == 100000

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

/-! ### Completeness smoke test

    `toyA` carries no LR(1) items (the safety validator does not read
    them), so it cannot pass the completeness validator; `toyCA` is
    the same automaton with the single item `S → . [EOF]` in its
    initial state. -/

/-- The toy automaton, with its LR(1) item filled in so that the
    completeness validator passes too. -/
def toyCA : Automaton toyG where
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
  items_of_state _ := [⟨(), 0, [()]⟩]
  nullable_nterm _ := true
  first_nterm _ := []

/-- `toyCA` passes the safety validator by kernel reduction. -/
theorem toyCA_safe : Main.safe_validator toyCA () = true := rfl

/-- `toyCA` passes the completeness validator by kernel reduction. -/
theorem toyCA_complete : Main.complete_validator toyCA () = true := rfl

/-- A parse tree for the empty word (`S → ε`). -/
def toyTree : ParseTree toyG (.NT (toyCA.start_nt ())) [] :=
  .Non_terminal_pt () .Nil_ptl

/-- Kernel-checked: parsing the empty word yields exactly the tree's
    semantics and leaves the whole buffer. -/
example :
    Main.parse toyCA toyCA_safe () 2 (([] : List toyG.token) ++ toyBuffer) =
      .Parsed_pr (pt_sem toyTree) toyBuffer := rfl

/-- The same fact derived from `Main.parse_complete` (exercising the
    completeness theorem on a concrete instance): the parse cannot
    fail, and since it returns `Parsed_pr`, its semantic value is
    `pt_sem toyTree` and the rest of the input is `toyBuffer`. -/
example :
    Main.parse toyCA toyCA_safe () 2 (([] : List toyG.token) ++ toyBuffer) =
      .Parsed_pr (pt_sem toyTree) toyBuffer := by
  have h := Main.parse_complete toyCA toyCA_safe () 2 [] toyBuffer
    toyCA_complete toyTree
  rcases hp : Main.parse toyCA toyCA_safe () 2
      (([] : List toyG.token) ++ toyBuffer) with ⟨st, tok⟩ | _ | ⟨sem, buff⟩
  · rw [hp] at h
    exact h.elim
  · rw [hp] at h
    have h' : 2 ^ 2 < pt_size toyTree := h
    have hsz : pt_size toyTree = 1 := rfl
    omega
  · rw [hp] at h
    obtain ⟨e1, e2, _⟩ := h
    rw [e1, e2]

/-- Unambiguity, instantiated on the toy grammar. -/
example (t1 t2 : ParseTree toyG (.NT (toyCA.start_nt ())) []) :
    pt_sem t1 = pt_sem t2 :=
  Main.unambiguity toyCA toyCA_safe toyCA_complete ⟨()⟩ () [] t1 t2

end Main.Tests

end LCC.MenhirLib
