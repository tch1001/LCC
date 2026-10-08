/-
  LCC — Lean C Compiler
  Port of MenhirLib `Interpreter.v` — the LR(1) automaton engine:
  dependent stacks of state/semantic-value pairs, one-step transition,
  and the fuel-indexed parsing loop.

  Conventions and deviations (each doc-commented at its declaration):
  - **Buffers.** Coq's `CoInductive buffer` becomes an extensional quotient
    of a token source and a cursor offset.  A "thunked tail" inductive
    (`Buf_cons : token → (Unit → Buffer) → Buffer`) is *not* usable in
    Lean: inductives are well-founded, so that type would be
    uninhabited (every cons demands an already-built tail).  The
    quotient identifies cursors exposing the same stream, so `head`,
    `tail` and `cons` retain the coinductive laws.  Runtime shifts increment
    the offset instead of accumulating nested function applications.
  - **`Decidable`/`reprove`/`cast`.** Coq re-proves equalities by
    decidability so that casts compute without reducing proof terms.
    Lean needs none of this: the kernel has definitional proof
    irrelevance, so core `cast`/`Eq.rec` over a `Prop` equality reduces
    whenever the two sides are definitionally equal, and the compiler
    erases the proofs entirely.  Coq's `Decidable` class,
    `comparable_decidable_eq`, `list_decidable_eq`, `reprove`, `cast`
    and `cast_eq` therefore have no counterpart here (core Lean's
    `cast`/`cast_eq` play their role).
  - **`thunkP` is kept** (`True → P`) so that the signatures of `pop`,
    `reduce_step`, `step` and `parse_fix` stay parallel to Coq's; all
    thunked arguments are `Prop`s, so this is purely cosmetic in Lean.
  - **`reduce_step` is factored** through `reduce_step_cont`, the part
    of Coq's `reduce_step` after the `pop` (the match on `goto_table`).
    Coq keeps it inline and fights the dependency with `return`
    annotations; the factoring lets the invariant lemmas do case
    analysis on `goto_table` with the popped stack as a plain variable.
    `Interpreter_complete` should reason about `reduce_step` via
    `reduce_step_cont` lemmas in the same way.
  - **Kernel-reducibility.** Everything on the data path is structural
    recursion: `pop` on the symbol list, `app_buf` on the token list,
    `parse_fix` on the fuel `Nat`.  No `WellFounded.fix`,
    no `termination_by` anywhere in this file.

  Coq source: MenhirLib/Interpreter.v (module functor `Make(A)` →
  namespace `Interpreter` with `variable {G : Grammar} (A : Automaton G)`).
-/
import LCC.MenhirLib.Automaton
import LCC.MenhirLib.Validator_safe

namespace LCC.MenhirLib

namespace Interpreter

open Validator_safe

/-- `Interpreter.thunkP`: propositions thunked behind an arrow.  In Coq
    this delays reduction of proof terms; in Lean it is kept only so the
    signatures below stay parallel to the Coq source. -/
def thunkP (P : Prop) : Prop := True → P

/-! ## Input buffers (Coq `CoInductive buffer`) -/

private structure BufferCursor (G : Grammar) : Type where
  source : Nat → G.token
  offset : Nat

private def BufferCursor.Equivalent {G : Grammar}
    (first second : BufferCursor G) : Prop :=
  ∀ index, first.source (first.offset + index) = second.source (second.offset + index)

/-- `Interpreter.buffer`: an infinite token stream represented by a source
    and offset, identified extensionally.  Quotient elimination is computable;
    shifting retains the original source without adding a function wrapper. -/
def Buffer (G : Grammar) : Type := Quot (BufferCursor.Equivalent (G := G))

namespace Buffer

variable {G : Grammar}

/-- Construct an input stream at its initial cursor position. -/
def ofFn (source : Nat → G.token) : Buffer G := Quot.mk _ ⟨source, 0⟩

/-- The `index`-th upcoming token, independent of the cursor representation. -/
def buf (buffer : Buffer G) : Nat → G.token :=
  Quot.lift (fun (cursor : BufferCursor G) index => cursor.source (cursor.offset + index))
    (fun _ _ equivalent => funext equivalent) buffer

/-- `Interpreter.buf_head`. -/
def head (b : Buffer G) : G.token := b.buf 0

/-- `Interpreter.buf_tail`. -/
def tail (buffer : Buffer G) : Buffer G :=
  Quot.lift (fun (cursor : BufferCursor G) =>
      Quot.mk _ { cursor with offset := cursor.offset + 1 })
    (by
      intro first second equivalent
      apply Quot.sound
      intro index
      simpa only [Nat.add_assoc, Nat.add_comm 1 index] using equivalent (index + 1))
    buffer

/-- `Interpreter.Buf_cons` (the coinductive constructor, as a
    function). -/
def cons (t : G.token) (b : Buffer G) : Buffer G :=
  ofFn (fun n => match n with | 0 => t | n + 1 => b.buf n)

theorem ext {b1 b2 : Buffer G} (h : b1.buf = b2.buf) : b1 = b2 := by
  revert h
  refine Quot.inductionOn b1 (fun first => ?_)
  refine Quot.inductionOn b2 (fun second => ?_)
  intro equal
  exact Quot.sound (congrFun equal)

@[simp] theorem buf_ofFn (source : Nat → G.token) (index : Nat) :
    (ofFn source).buf index = source index := by
  simp [ofFn, buf]

@[simp] theorem buf_tail (buffer : Buffer G) (index : Nat) :
    buffer.tail.buf index = buffer.buf (index + 1) := by
  refine Quot.inductionOn buffer (fun cursor => ?_)
  change cursor.source ((cursor.offset + 1) + index) =
    cursor.source (cursor.offset + (index + 1))
  simp only [Nat.add_assoc, Nat.add_comm 1 index]

@[simp] theorem head_cons (t : G.token) (b : Buffer G) : (cons t b).head = t := rfl

@[simp] theorem buf_cons_succ (token : G.token) (buffer : Buffer G) (index : Nat) :
    (cons token buffer).buf (index + 1) = buffer.buf index := by
  simp only [cons, buf_ofFn]

@[simp] theorem tail_cons (t : G.token) (b : Buffer G) : (cons t b).tail = b := by
  apply ext
  funext index
  simp only [buf_tail, buf_cons_succ]

/-- Eta law of the coinductive: destructing and re-consing a buffer is
    the identity (Coq gets this by primitive coinductive eta; here it
    follows from the extensional quotient). -/
theorem cons_head_tail (b : Buffer G) : cons b.head b.tail = b := by
  apply ext
  funext index
  cases index with
  | zero => exact head_cons _ _
  | succ index => simp only [buf_cons_succ, buf_tail]

/-- The quotient exposes exactly the original function-stream semantics. -/
theorem ofFn_buf (buffer : Buffer G) : ofFn buffer.buf = buffer := by
  apply ext
  funext index
  exact buf_ofFn _ _

end Buffer

variable {G : Grammar}

/-- `Interpreter.app_buf`: concatenation of a token list and a buffer
    (Coq infix `++` in `buffer_scope`; here via the `HAppend`
    instance below). -/
def app_buf : List G.token → Buffer G → Buffer G
  | [], b => b
  | t :: q, b => Buffer.cons t (app_buf q b)

instance : HAppend (List G.token) (Buffer G) (Buffer G) := ⟨app_buf⟩

@[simp] theorem nil_app_buf (b : Buffer G) : ([] : List G.token) ++ b = b := rfl

@[simp] theorem cons_app_buf (t : G.token) (q : List G.token) (b : Buffer G) :
    (t :: q) ++ b = Buffer.cons t (q ++ b) := rfl

/-- `Interpreter.app_buf_assoc`. -/
theorem app_buf_assoc (l1 l2 : List G.token) (b : Buffer G) :
    l1 ++ (l2 ++ b) = (l1 ++ l2) ++ b := by
  induction l1 with
  | nil => rfl
  | cons t q ih => exact congrArg (Buffer.cons t) ih

variable (A : Automaton G)

/-! ## Stacks -/

/-- `Interpreter.noninitstate_type`: the type of semantic values
    associated with the last symbol of a non-initial state.  An
    `abbrev` so that values of type `G.symbol_semantic_type
    (A.last_symb_of_non_init_state s)` are accepted definitionally. -/
abbrev noninitstate_type (s : A.noninitstate) : Type :=
  G.symbol_semantic_type (A.last_symb_of_non_init_state s)

/-- `Interpreter.stack`: a stack is a list of pairs of a non-initial
    state and a semantic value for the symbol of this state (Coq:
    `list (sigT noninitstate_type)`). -/
abbrev stack : Type := List (Σ s : A.noninitstate, noninitstate_type A s)

/-- `Interpreter.symb_stack_of_stack`: the stack of symbols of an
    automaton stack. -/
def symb_stack_of_stack (stk : stack A) : List G.symbol :=
  stk.map fun cell => A.last_symb_of_non_init_state cell.1

/-! ## Inversion helpers for `Validator_safe.Prefix`
    (Coq gets these by `inversion`; they are the proof content of the
    `pop_subproof` obligations). -/

/-- Heads of a `Prefix` of two nonempty lists are equal. -/
theorem prefix_head_eq {x y : G.symbol} {l1 l2 : List G.symbol}
    (h : Prefix (G := G) (x :: l1) (y :: l2)) : x = y := by
  cases h; rfl

/-- Tails of a `Prefix` of two nonempty lists are a `Prefix`. -/
theorem prefix_tail_of_cons {x y : G.symbol} {l1 l2 : List G.symbol}
    (h : Prefix (G := G) (x :: l1) (y :: l2)) : Prefix (G := G) l1 l2 := by
  cases h; assumption

/-- A nonempty list is not a `Prefix` of the empty list. -/
theorem prefix_cons_nil {x : G.symbol} {l1 : List G.symbol}
    (h : Prefix (G := G) (x :: l1) []) : False := nomatch h

/-- `singleton_state_pred s` holds at `s` itself (used by
    `pop_state_valid`; Coq inlines `rewrite compare_refl`). -/
theorem singleton_state_pred_refl (s : A.state) :
    singleton_state_pred A s s = true := by
  unfold singleton_state_pred
  rw [compare_refl]

/-- `implb b b = true` (the reflexivity obligations of
    `prefix_pred_cons` in the invariant-preservation proofs; Coq closes
    them with `by destruct singleton_state_pred`). -/
theorem implb_refl (b : Bool) : implb b b = true := by cases b <;> rfl

section Interpreter

/- Coq: `Hypothesis safe: safe.` — the five safety facts are section
   hypotheses; here `hsafe` is passed to the definitions that need
   them (`step`, `parse_fix`, `parse`), matching the argument order of
   the Coq definitions after section closing. -/
variable (hsafe : safe A)
variable (init : A.initstate)

include hsafe in
/-- Coq `Proposition shift_head_symbs` (projection of `safe`). -/
theorem safe_shift_head_symbs : shift_head_symbs A := hsafe.1
include hsafe in
/-- Coq `Proposition goto_head_symbs` (projection of `safe`). -/
theorem safe_goto_head_symbs : goto_head_symbs A := hsafe.2.1
include hsafe in
/-- Coq `Proposition shift_past_state` (projection of `safe`). -/
theorem safe_shift_past_state : shift_past_state A := hsafe.2.2.1
include hsafe in
/-- Coq `Proposition goto_past_state` (projection of `safe`). -/
theorem safe_goto_past_state : goto_past_state A := hsafe.2.2.2.1
include hsafe in
/-- Coq `Proposition reduce_ok` (projection of `safe`). -/
theorem safe_reduce_ok : reduce_ok A := hsafe.2.2.2.2

/-- `Interpreter.state_of_stack`: the top state of a stack. -/
def state_of_stack : stack A → A.state
  | [] => .Init init
  | cell :: _ => .Ninit cell.1

/-- `Interpreter.state_stack_of_stack`: the stack of state predicates
    of an automaton stack. -/
def state_stack_of_stack (stk : stack A) : List (A.state → Bool) :=
  (stk.map fun cell => singleton_state_pred A (.Ninit cell.1)) ++
    [singleton_state_pred A (.Init init)]

mutual
  /-- `Interpreter.stack_invariant`: the assumptions on the states of
      the stack hold. -/
  inductive StackInvariant : stack A → Prop where
    | stack_invariant_constr (stk : stack A)
        (hsymb : Prefix (G := G) (head_symbs_of_state A (state_of_stack A init stk))
          (symb_stack_of_stack A stk))
        (hstate : PrefixPred A (head_states_of_state A (state_of_stack A init stk))
          (state_stack_of_stack A init stk))
        (hnext : StackInvariantNext stk) : StackInvariant stk

  /-- `Interpreter.stack_invariant_next`. -/
  inductive StackInvariantNext : stack A → Prop where
    | stack_invariant_next_nil : StackInvariantNext []
    | stack_invariant_next_cons (state_cur : A.noninitstate)
        (st : noninitstate_type A state_cur) (stack_rec : stack A)
        (h : StackInvariant stack_rec) :
        StackInvariantNext (⟨state_cur, st⟩ :: stack_rec)
end

/-- First component of `StackInvariant` (Coq: `by destruct Hi`). -/
theorem StackInvariant.prefix_symb {stk : stack A}
    (Hi : StackInvariant A init stk) :
    Prefix (G := G) (head_symbs_of_state A (state_of_stack A init stk))
      (symb_stack_of_stack A stk) := by
  cases Hi with | stack_invariant_constr _ h _ _ => exact h

/-- Second component of `StackInvariant` (Coq: `by destruct Hi`). -/
theorem StackInvariant.prefix_state {stk : stack A}
    (Hi : StackInvariant A init stk) :
    PrefixPred A (head_states_of_state A (state_of_stack A init stk))
      (state_stack_of_stack A init stk) := by
  cases Hi with | stack_invariant_constr _ _ h _ => exact h

/-- Invariant of the tail of an invariant stack. -/
theorem StackInvariant.tail {cell} {stk : stack A}
    (Hi : StackInvariant A init (cell :: stk)) : StackInvariant A init stk := by
  cases Hi with
  | stack_invariant_constr _ _ _ hnext =>
    cases hnext with | stack_invariant_next_cons _ _ _ h => exact h

/-- `Interpreter.pop`: pops `symbols_to_pop` symbols from the stack,
    feeding the popped semantic values to the (curried, reversed)
    `action` and discarding the popped states.  Structural recursion on
    `symbols_to_pop`; the impossible cases are discharged from the
    thunked `Prefix` witness (Coq's `pop_subproof` obligations).  The
    cast on each popped value is core `cast` over a `Prop` equality
    (see file header). -/
def pop : ∀ (symbols_to_pop : List G.symbol) (stk : stack A) {B : Type},
    thunkP (Prefix (G := G) symbols_to_pop (symb_stack_of_stack A stk)) →
    arrows_right B (symbols_to_pop.map G.symbol_semantic_type) →
    stack A × B
  | [], stk, _, _, action => (stk, action)
  | _ :: q, ⟨_, sem⟩ :: stk_rec, _, Hp, action =>
      pop q stk_rec (fun _ => prefix_tail_of_cons (Hp True.intro))
        (action (cast (congrArg G.symbol_semantic_type
          (prefix_head_eq (Hp True.intro)).symm) sem))
  | _ :: _, [], _, Hp, _ => (prefix_cons_nil (Hp True.intro)).elim

/-- `Interpreter.pop_spec`: equivalent declarative specification for
    `pop`, avoiding (part of) the dependent-types nightmare. -/
inductive PopSpec {B : Type} :
    ∀ (symbols_to_pop : List G.symbol),
      stack A →
      arrows_right B (symbols_to_pop.map G.symbol_semantic_type) →
      stack A → B → Prop where
  /-- `Nil_pop_spec`. -/
  | Nil_pop_spec (stk : stack A) (sem : B) : PopSpec [] stk sem stk sem
  /-- `Cons_pop_spec`. -/
  | Cons_pop_spec (symbols_to_pop : List G.symbol) (st : A.noninitstate)
      (stk : stack A)
      (action : arrows_right B
        ((A.last_symb_of_non_init_state st :: symbols_to_pop).map
          G.symbol_semantic_type))
      (sem : noninitstate_type A st) (stk' : stack A) (res : B)
      (h : PopSpec symbols_to_pop stk (action sem) stk' res) :
      PopSpec (A.last_symb_of_non_init_state st :: symbols_to_pop)
        (⟨st, sem⟩ :: stk) action stk' res

/-- `pop` implements `pop_spec` (the `->` direction of Coq's
    `pop_spec_ok`). -/
theorem pop_spec_of_pop_eq {B : Type} :
    ∀ {symbols_to_pop : List G.symbol} {stk : stack A} {Hp}
      {action : arrows_right B (symbols_to_pop.map G.symbol_semantic_type)}
      {stk' : stack A} {res : B},
      pop A symbols_to_pop stk Hp action = (stk', res) →
      PopSpec A symbols_to_pop stk action stk' res := by
  intro symbols_to_pop
  induction symbols_to_pop with
  | nil =>
    intro stk Hp action stk' res h
    simp only [pop, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .Nil_pop_spec _ _
  | cons t q ih =>
    intro stk Hp action stk' res h
    cases stk with
    | nil => exact (prefix_cons_nil (Hp True.intro)).elim
    | cons cell stk_rec =>
      obtain ⟨st, sem⟩ := cell
      have ht : t = A.last_symb_of_non_init_state st :=
        prefix_head_eq (Hp True.intro)
      subst ht
      simp only [pop, cast_eq] at h
      exact .Cons_pop_spec _ _ _ _ _ _ _ (ih h)

/-- `pop_spec` computes `pop` (the `<-` direction of Coq's
    `pop_spec_ok`). -/
theorem pop_eq_of_pop_spec {B : Type} {symbols_to_pop : List G.symbol}
    {stk : stack A}
    {action : arrows_right B (symbols_to_pop.map G.symbol_semantic_type)}
    {stk' : stack A} {res : B}
    (hspec : PopSpec A symbols_to_pop stk action stk' res) :
    ∀ Hp, pop A symbols_to_pop stk Hp action = (stk', res) := by
  induction hspec with
  | Nil_pop_spec stk sem => intro Hp; rfl
  | Cons_pop_spec symbols_to_pop st stk action sem stk' res h ih =>
    intro Hp
    simp only [pop, cast_eq]
    exact ih _

/-- `Interpreter.pop_spec_ok`. -/
theorem pop_spec_ok {B : Type} {symbols_to_pop : List G.symbol}
    {stk : stack A} {Hp}
    {action : arrows_right B (symbols_to_pop.map G.symbol_semantic_type)}
    {stk' : stack A} {res : B} :
    pop A symbols_to_pop stk Hp action = (stk', res) ↔
      PopSpec A symbols_to_pop stk action stk' res :=
  ⟨pop_spec_of_pop_eq A, fun h => pop_eq_of_pop_spec A h Hp⟩

/-- `Interpreter.pop_preserves_invariant`. -/
theorem pop_preserves_invariant :
    ∀ (symbols_to_pop : List G.symbol) (stk : stack A) Hp {B : Type}
      (action : arrows_right B (symbols_to_pop.map G.symbol_semantic_type)),
      StackInvariant A init stk →
      StackInvariant A init (pop A symbols_to_pop stk Hp action).1 := by
  intro symbols_to_pop
  induction symbols_to_pop with
  | nil => intro stk Hp B action Hi; exact Hi
  | cons t q ih =>
    intro stk Hp B action Hi
    cases stk with
    | nil => exact (prefix_cons_nil (Hp True.intro)).elim
    | cons cell stk_rec =>
      obtain ⟨st, sem⟩ := cell
      simp only [pop]
      exact ih _ _ _ (Hi.tail A init)

/-- `Interpreter.pop_state_valid`. -/
theorem pop_state_valid :
    ∀ (symbols_to_pop : List G.symbol) (stk : stack A) Hp {B : Type}
      (action : arrows_right B (symbols_to_pop.map G.symbol_semantic_type))
      (lpred : List (A.state → Bool)),
      PrefixPred A lpred (state_stack_of_stack A init stk) →
      StateValidAfterPop A
        (state_of_stack A init (pop A symbols_to_pop stk Hp action).1)
        symbols_to_pop lpred := by
  intro symbols_to_pop
  induction symbols_to_pop with
  | nil =>
    intro stk Hp B action lpred Hpp
    cases lpred with
    | nil => exact .state_valid_after_pop_nil2 _
    | cons pred lpredq =>
      apply StateValidAfterPop.state_valid_after_pop_nil1
      cases stk with
      | nil =>
        have Hpp' : PrefixPred A (pred :: lpredq)
            [singleton_state_pred A (.Init init)] := Hpp
        cases Hpp' with
        | prefix_pred_cons _ _ _ _ himpl _ =>
          have h := himpl (.Init init)
          rw [singleton_state_pred_refl] at h
          exact h
      | cons cell stkq =>
        have Hpp' : PrefixPred A (pred :: lpredq)
            (singleton_state_pred A (.Ninit cell.1) ::
              state_stack_of_stack A init stkq) := Hpp
        cases Hpp' with
        | prefix_pred_cons _ _ _ _ himpl _ =>
          have h := himpl (.Ninit cell.1)
          rw [singleton_state_pred_refl] at h
          exact h
  | cons t q ih =>
    intro stk Hp B action lpred Hpp
    cases stk with
    | nil => exact (prefix_cons_nil (Hp True.intro)).elim
    | cons cell stk_rec =>
      obtain ⟨st, sem⟩ := cell
      simp only [pop]
      cases lpred with
      | nil => exact .state_valid_after_pop_nil2 _
      | cons pred lpredq =>
        have Hpp' : PrefixPred A (pred :: lpredq)
            (singleton_state_pred A (.Ninit st) ::
              state_stack_of_stack A init stk_rec) := Hpp
        cases Hpp' with
        | prefix_pred_cons _ _ _ _ _ hq =>
          exact .state_valid_after_pop_cons _ _ _ _ (ih _ _ _ _ hq)

/-- `Interpreter.step_result`: the result of one step of the automaton
    (fail / accept with the semantic value / progress). -/
inductive StepResult : Type where
  /-- `Fail_sr_full`: the input word is rejected; carries the state and
      the lookahead token at the failure point. -/
  | Fail_sr_full (st : A.state) (tok : G.token) : StepResult
  /-- `Accept_sr`. -/
  | Accept_sr (sem : G.symbol_semantic_type (.NT (A.start_nt init)))
      (buf : Buffer G) : StepResult
  /-- `Progress_sr`. -/
  | Progress_sr (stk : stack A) (buf : Buffer G) : StepResult

/-- Body of Coq's `reduce_step_subproof` (the popped symbols are a
    prefix of the symbol stack). -/
theorem reduce_step_subproof0 {stk : stack A} {prod : G.production}
    (Hval : valid_for_reduce A (state_of_stack A init stk) prod)
    (Hi : StackInvariant A init stk) :
    Prefix (G := G) (G.prod_rhs_rev prod) (symb_stack_of_stack A stk) :=
  prefix_trans Hval.1 (Hi.prefix_symb A init)

/-- Body of Coq's `reduce_step_subproof2` (if the goto table is empty
    after popping, the current state accepts the produced
    nonterminal). -/
theorem reduce_step_subproof2 {stk : stack A} {prod : G.production}
    (stk0 : stack A)
    (Hval : valid_for_reduce A (state_of_stack A init stk) prod)
    (Hval' : StateValidAfterPop A (state_of_stack A init stk0)
      (G.prod_rhs_rev prod) (head_states_of_state A (state_of_stack A init stk)))
    (hgoto : A.goto_table (state_of_stack A init stk0) (G.prod_lhs prod) = none) :
    match state_of_stack A init stk0 with
    | .Init i => G.prod_lhs prod = A.start_nt i
    | .Ninit _ => False := by
  have h := Hval.2 (state_of_stack A init stk0) Hval'
  rw [hgoto] at h
  exact h

/-- Body of Coq's `reduce_step_subproof1`: the equality used to cast
    the semantic value in the `Accept_sr` branch (an accepting stack is
    empty, so its state is `init`). -/
theorem reduce_step_accept_symbol_eq {prod : G.production} (stk0 : stack A)
    (h : match state_of_stack A init stk0 with
         | .Init i => G.prod_lhs prod = A.start_nt i
         | .Ninit _ => False) :
    (Symbol.NT (G.prod_lhs prod) : G.symbol) = .NT (A.start_nt init) := by
  cases stk0 with
  | nil => exact congrArg Symbol.NT h
  | cons cell stkq => exact False.elim h

/-- The tail of Coq's `reduce_step` after the `pop`: follow the goto
    table for the produced nonterminal, or accept if there is no goto
    (factored out of `reduce_step` — see file header — so that lemmas
    can case on `goto_table` with the popped stack `stk0` a plain
    variable). -/
def reduce_step_cont (prod : G.production) (buffer : Buffer G)
    (stk0 : stack A) (sem : G.symbol_semantic_type (.NT (G.prod_lhs prod)))
    (Hval : thunkP
      (A.goto_table (state_of_stack A init stk0) (G.prod_lhs prod) = none →
        match state_of_stack A init stk0 with
        | .Init i => G.prod_lhs prod = A.start_nt i
        | .Ninit _ => False)) : StepResult A init :=
  match hgoto : A.goto_table (state_of_stack A init stk0) (G.prod_lhs prod) with
  | some s =>
      .Progress_sr
        (⟨s.val, cast (congrArg G.symbol_semantic_type s.property) sem⟩ :: stk0)
        buffer
  | none =>
      .Accept_sr
        (cast (congrArg G.symbol_semantic_type
          (reduce_step_accept_symbol_eq A init stk0 (Hval True.intro hgoto))) sem)
        buffer

/-- `Interpreter.reduce_step`: pop the RHS of `prod` from the stack,
    execute its semantic action, and follow the goto table (or
    accept). -/
def reduce_step (stk : stack A) (prod : G.production) (buffer : Buffer G)
    (Hval : thunkP (valid_for_reduce A (state_of_stack A init stk) prod))
    (Hi : thunkP (StackInvariant A init stk)) : StepResult A init :=
  let popped := pop A (G.prod_rhs_rev prod) stk
    (fun _ => reduce_step_subproof0 A init (Hval True.intro) (Hi True.intro))
    (G.prod_action prod)
  reduce_step_cont A init prod buffer popped.1 popped.2
    (fun _ hgoto => reduce_step_subproof2 A init popped.1 (Hval True.intro)
      (pop_state_valid A init _ _ _ _ _ ((Hi True.intro).prefix_state A init))
      hgoto)

/-- Invariant preservation for `reduce_step_cont` (the goto/accept part
    of Coq's `reduce_step_stack_invariant_preserved`). -/
theorem reduce_step_cont_stack_invariant_preserved
    (hgoto1 : goto_head_symbs A) (hgoto2 : goto_past_state A)
    {prod : G.production} {buffer : Buffer G} {stk0 : stack A}
    {sem : G.symbol_semantic_type (.NT (G.prod_lhs prod))} {Hval}
    {stk' : stack A} {buffer' : Buffer G}
    (Hi0 : StackInvariant A init stk0)
    (h : reduce_step_cont A init prod buffer stk0 sem Hval =
      .Progress_sr stk' buffer') :
    StackInvariant A init stk' := by
  unfold reduce_step_cont at h
  split at h
  · rename_i s hgoto
    injection h with h1 h2
    subst h1
    constructor
    · -- symbols
      apply Prefix.prefix_cons
      have hg := hgoto1 (state_of_stack A init stk0) (G.prod_lhs prod)
      rw [hgoto] at hg
      exact prefix_trans hg (Hi0.prefix_symb A init)
    · -- state predicates
      apply PrefixPred.prefix_pred_cons
      · intro x
        exact implb_refl _
      · have hg := hgoto2 (state_of_stack A init stk0) (G.prod_lhs prod)
        rw [hgoto] at hg
        exact prefix_pred_trans A hg (Hi0.prefix_state A init)
    · exact .stack_invariant_next_cons _ _ _ Hi0
  · injection h

include hsafe in
/-- `Interpreter.reduce_step_stack_invariant_preserved`. -/
theorem reduce_step_stack_invariant_preserved {stk : stack A}
    {prod : G.production} {buffer : Buffer G} {Hv Hi}
    {stk' : stack A} {buffer' : Buffer G}
    (h : reduce_step A init stk prod buffer Hv Hi = .Progress_sr stk' buffer') :
    StackInvariant A init stk' := by
  unfold reduce_step at h
  exact reduce_step_cont_stack_invariant_preserved A init
    (safe_goto_head_symbs A hsafe) (safe_goto_past_state A hsafe)
    (pop_preserves_invariant A init _ _ _ _ (Hi True.intro)) h

/-- Extract `valid_for_reduce` from `reduce_ok` for a default-reduce
    state (proof content of the `fun _ => reduce_ok _` argument of
    Coq's `step`). -/
theorem valid_for_reduce_of_default {s : A.state} {prod : G.production}
    (hred : reduce_ok A) (hact : A.action_table s = .Default_reduce_act prod) :
    valid_for_reduce A s prod := by
  have h := hred s
  rw [hact] at h
  exact h

/-- Extract `valid_for_reduce` from `reduce_ok` for a lookahead-reduce
    action. -/
theorem valid_for_reduce_of_lookahead {s : A.state} {awt} {t : G.terminal}
    {prod : G.production} (hred : reduce_ok A)
    (hact : A.action_table s = .Lookahead_act awt)
    (hawt : awt t = .Reduce_act prod) :
    valid_for_reduce A s prod := by
  have h := hred s
  rw [hact] at h
  have h2 := h t
  rw [hawt] at h2
  exact h2

/-- `Interpreter.step`: one step of parsing — look up the action table
    and shift, reduce or fail. -/
def step (stk : stack A) (buffer : Buffer G)
    (Hi : thunkP (StackInvariant A init stk)) : StepResult A init :=
  match hact : A.action_table (state_of_stack A init stk) with
  | .Default_reduce_act prod =>
      reduce_step A init stk prod buffer
        (fun _ => valid_for_reduce_of_default A (safe_reduce_ok A hsafe) hact) Hi
  | .Lookahead_act awt =>
      match hawt : awt (G.token_term buffer.head) with
      | .Shift_act state_new e =>
          .Progress_sr
            (⟨state_new,
              cast (congrArg G.symbol_semantic_type e)
                (G.token_sem buffer.head)⟩ :: stk)
            buffer.tail
      | .Reduce_act prod =>
          reduce_step A init stk prod buffer
            (fun _ => valid_for_reduce_of_lookahead A (safe_reduce_ok A hsafe)
              hact hawt) Hi
      | .Fail_act => .Fail_sr_full (state_of_stack A init stk) buffer.head

/-- `Interpreter.step_stack_invariant_preserved`. -/
theorem step_stack_invariant_preserved {stk : stack A} {buffer : Buffer G}
    {Hi} {stk' : stack A} {buffer' : Buffer G}
    (h : step A hsafe init stk buffer Hi = .Progress_sr stk' buffer') :
    StackInvariant A init stk' := by
  unfold step at h
  split at h
  · rename_i prod hact
    exact reduce_step_stack_invariant_preserved A hsafe init h
  · rename_i awt hact
    split at h
    · rename_i state_new e hawt
      injection h with h1 h2
      subst h1
      constructor
      · -- symbols
        apply Prefix.prefix_cons
        have hs := safe_shift_head_symbs A hsafe (state_of_stack A init stk)
        rw [hact] at hs
        have hs2 := hs (G.token_term buffer.head)
        rw [hawt] at hs2
        exact prefix_trans hs2 ((Hi True.intro).prefix_symb A init)
      · -- state predicates
        apply PrefixPred.prefix_pred_cons
        · intro x
          exact implb_refl _
        · have hs := safe_shift_past_state A hsafe (state_of_stack A init stk)
          rw [hact] at hs
          have hs2 := hs (G.token_term buffer.head)
          rw [hawt] at hs2
          exact prefix_pred_trans A hs2 ((Hi True.intro).prefix_state A init)
      · exact .stack_invariant_next_cons _ _ _ (Hi True.intro)
    · rename_i prod hawt
      exact reduce_step_stack_invariant_preserved A hsafe init h
    · injection h

/-- `Interpreter.parse_fix`: the parsing loop.  `log_n_steps` is *not*
    a conventional fuel: it is the base-2 logarithm of the number of
    steps to perform (each increment doubles the step count), so e.g.
    50 is enough in practice.  Structural recursion on `log_n_steps` —
    kernel-reducible, no `WellFounded` (see PROGRESS.md's `Pos.ofNat2`
    lesson). -/
def parse_fix (stk : stack A) (buffer : Buffer G) (log_n_steps : Nat)
    (Hi : thunkP (StackInvariant A init stk)) :
    { sr : StepResult A init //
      ∀ stk' buffer', sr = .Progress_sr stk' buffer' →
        StackInvariant A init stk' } :=
  match log_n_steps with
  | 0 =>
      ⟨step A hsafe init stk buffer Hi,
       fun _ _ h => step_stack_invariant_preserved A hsafe init h⟩
  | n + 1 =>
      match parse_fix stk buffer n Hi with
      | ⟨.Progress_sr stk2 buffer2, Hi'⟩ =>
          parse_fix stk2 buffer2 n (fun _ => Hi' stk2 buffer2 rfl)
      | sr => sr

/-- `Interpreter.parse_result`: the final result of parsing.  As in
    Coq, the payload type `B` is a parameter (Coq keeps it independent
    of `start_nt` for extraction reasons; we keep the same shape). -/
inductive ParseResult (B : Type) : Type where
  /-- `Fail_pr_full`: the word is rejected; carries the state and
      lookahead token at the failure point. -/
  | Fail_pr_full (st : A.state) (tok : G.token) : ParseResult B
  /-- `Timeout_pr`: all `2 ^ log_n_steps` steps were spent. -/
  | Timeout_pr : ParseResult B
  /-- `Parsed_pr`: a semantic value and the rest of the input. -/
  | Parsed_pr (sem : B) (buf : Buffer G) : ParseResult B

/-- Body of Coq's `parse_subproof`: the empty stack satisfies the stack
    invariant. -/
theorem parse_subproof : StackInvariant A init [] := by
  constructor
  · exact .prefix_nil _
  · apply PrefixPred.prefix_pred_cons
    · intro x
      exact implb_refl _
    · exact .prefix_pred_nil _
  · exact .stack_invariant_next_nil

/-- `Interpreter.parse`. -/
def parse (buffer : Buffer G) (log_n_steps : Nat) :
    ParseResult A (G.symbol_semantic_type (.NT (A.start_nt init))) :=
  match (parse_fix A hsafe init [] buffer log_n_steps
      (fun _ => parse_subproof A init)).val with
  | .Fail_sr_full st tok => .Fail_pr_full st tok
  | .Accept_sr sem buffer' => .Parsed_pr sem buffer'
  | .Progress_sr _ _ => .Timeout_pr

end Interpreter

end Interpreter

end LCC.MenhirLib
