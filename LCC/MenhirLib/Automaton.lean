/-
  LCC — Lean C Compiler
  Port of MenhirLib `Automaton.v` — the LR(1) automaton interface.

  Conventions:
  - Coq's module types `AutInit` and `T` (with the `Types` functor in
    between) are merged into the single bundled structure `Automaton`,
    parametrized by the grammar `(G : Grammar)` (Coq: `Declare Module
    Gram`).
  - `state` becomes the parametric inductive `State`; `lookahead_action`
    and `action` are parametrized by the `last_symb_of_non_init_state`
    function they mention in `Shift_act`'s equation field.
  - The coercions `Init`/`Ninit` are not registered (Lean coercions on
    structure-field types are brittle); constructors are written
    explicitly at use sites.
-/
import LCC.MenhirLib.Grammar

namespace LCC.MenhirLib

/-! ## States (Coq functor `Automaton.Types`) -/

/-- `Automaton.Types.state`: initial states are separated from
    non-initial states. -/
inductive State (initstate noninitstate : Type) : Type where
  | Init (i : initstate)
  | Ninit (nis : noninitstate)

namespace State

variable {initstate noninitstate : Type}

/-- The comparison underlying `Automaton.StateAlph`: initial states
    compare less than non-initial ones. -/
def compareState [Comparable initstate] [Comparable noninitstate] :
    State initstate noninitstate → State initstate noninitstate → Ordering
  | .Init _, .Ninit _ => .lt
  | .Ninit _, .Init _ => .gt
  | .Init x, .Init y => Comparable.compare x y
  | .Ninit x, .Ninit y => Comparable.compare x y

/-- `Comparable` part of `Automaton.StateAlph`. -/
instance instComparable [Comparable initstate] [Comparable noninitstate] :
    Comparable (State initstate noninitstate) where
  compare := compareState
  compare_antisym x y := by
    cases x <;> cases y <;>
      first
        | exact compare_antisym _ _
        | rfl
  compare_trans x y z c h1 h2 := by
    cases x <;> cases y <;> cases z <;>
      first
        | exact compare_trans _ _ _ c h1 h2
        | exact h1
        | exact h2
        | exact nomatch h1.trans h2.symm

/-- `ComparableLeibnizEq` part of `Automaton.StateAlph`. -/
instance instComparableLeibnizEq [Comparable initstate] [Comparable noninitstate]
    [ComparableLeibnizEq initstate] [ComparableLeibnizEq noninitstate] :
    ComparableLeibnizEq (State initstate noninitstate) where
  compare_eq x y h := by
    cases x <;> cases y
    · exact congrArg Init (compare_eq _ _ h)
    · exact nomatch h
    · exact nomatch h
    · exact congrArg Ninit (compare_eq _ _ h)

/-- `Finite` part of `Automaton.StateAlph`. -/
instance instFinite [Finite initstate] [Finite noninitstate] :
    Finite (State initstate noninitstate) where
  all_list := (all_list.map Init) ++ (all_list.map Ninit)
  all_list_forall x := by
    cases x with
    | Init i =>
      exact List.mem_append.mpr
        (Or.inl (List.mem_map.mpr ⟨i, all_list_forall i, rfl⟩))
    | Ninit nis =>
      exact List.mem_append.mpr
        (Or.inr (List.mem_map.mpr ⟨nis, all_list_forall nis, rfl⟩))

/-- `Automaton.StateAlph`. -/
instance StateAlph [Alphabet initstate] [Alphabet noninitstate] :
    Alphabet (State initstate noninitstate) where
  AlphabetComparable := instComparable
  AlphabetComparableLeibnizEq := instComparableLeibnizEq
  AlphabetFinite := instFinite

end State

/-! ## Actions -/

/-- `Automaton.Types.lookahead_action`: action performed knowing the
    lookahead terminal `term`.  Parametrized by the
    `last_symb_of_non_init_state` function referenced in `Shift_act`'s
    equation. -/
inductive LookaheadAction (G : Grammar) (noninitstate : Type)
    (last_symb : noninitstate → G.symbol) (term : G.terminal) : Type where
  /-- `Shift_act`. -/
  | Shift_act (s : noninitstate) (e : Symbol.T term = last_symb s)
  /-- `Reduce_act`. -/
  | Reduce_act (p : G.production)
  /-- `Fail_act`. -/
  | Fail_act

/-- `Automaton.Types.action`: action performed before having read the
    lookahead. -/
inductive Action (G : Grammar) (noninitstate : Type)
    (last_symb : noninitstate → G.symbol) : Type where
  /-- `Default_reduce_act`. -/
  | Default_reduce_act (p : G.production)
  /-- `Lookahead_act`. -/
  | Lookahead_act
      (awp : ∀ term : G.terminal, LookaheadAction G noninitstate last_symb term)

/-! ## Items -/

/-- `Automaton.Types.item`: a set of LR(1) items sharing the same core
    (the lookahead field stores them together as a list). -/
structure Item (G : Grammar) : Type where
  /-- `prod_item`: the pseudo-production of the item. -/
  prod_item : G.production
  /-- `dot_pos_item`: the position of the dot. -/
  dot_pos_item : Nat
  /-- `lookaheads_item`: the lookahead terminals. -/
  lookaheads_item : List G.terminal

/-! ## The automaton interface (Coq module type `Automaton.T`) -/

/-- `Automaton.T` (merged with `AutInit`): the bundled description of an
    LR(1) automaton over the grammar `G`. -/
structure Automaton (G : Grammar) where
  /-- `AutInit.noninitstate`. -/
  noninitstate : Type
  /-- `AutInit.NonInitStateAlph`. -/
  NonInitStateAlph : Alphabet noninitstate
  /-- `AutInit.initstate`. -/
  initstate : Type
  /-- `AutInit.InitStateAlph`. -/
  InitStateAlph : Alphabet initstate
  /-- `AutInit.last_symb_of_non_init_state`: when at this state, this
      symbol is known to be the top of the stack. -/
  last_symb_of_non_init_state : noninitstate → G.symbol
  /-- `T.start_nt`: for each initial state, the nonterminal it
      recognizes. -/
  start_nt : initstate → G.nonterminal
  /-- `T.action_table`. -/
  action_table : State initstate noninitstate →
    Action G noninitstate last_symb_of_non_init_state
  /-- `T.goto_table`. -/
  goto_table : State initstate noninitstate → ∀ nt : G.nonterminal,
    Option { s : noninitstate // Symbol.NT nt = last_symb_of_non_init_state s }
  /-- `T.past_symb_of_non_init_state`: symbols known to be just below
      the top of the stack (head = closest to the top). -/
  past_symb_of_non_init_state : noninitstate → List G.symbol
  /-- `T.past_state_of_non_init_state`: predicates verified by the
      strictly previous states on the stack. -/
  past_state_of_non_init_state :
    noninitstate → List (State initstate noninitstate → Bool)
  /-- `T.items_of_state`. -/
  items_of_state : State initstate noninitstate → List (Item G)
  /-- `T.nullable_nterm`: true iff the nonterminal produces the empty
      string. -/
  nullable_nterm : G.nonterminal → Bool
  /-- `T.first_nterm`: the terminals that can begin a word produced by
      the nonterminal. -/
  first_nterm : G.nonterminal → List G.terminal

/-- The state type of an automaton (Coq: `state` inside `Types`). -/
abbrev Automaton.state {G : Grammar} (A : Automaton G) : Type :=
  State A.initstate A.noninitstate

instance {G : Grammar} (A : Automaton G) : Alphabet A.noninitstate :=
  A.NonInitStateAlph
instance {G : Grammar} (A : Automaton G) : Alphabet A.initstate :=
  A.InitStateAlph

end LCC.MenhirLib
