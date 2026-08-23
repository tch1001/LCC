/-
  LCC — Lean C Compiler
  Port of MenhirLib `Validator_safe.v` — the safety validator of the
  LR(1) automaton.

  Conventions:
  - Coq's functor `Make(Import A:Automaton.T)` becomes the namespace
    `Validator_safe` with definitions parametrized by
    `{G : Grammar} (A : Automaton G)`.
  - Coq *derives* the executable validator `is_safe` by typeclass search
    over `IsValidator` instances (`Derive is_safe SuchThat …`).  Lean
    cannot replay those `Hint Extern` synthesis scripts, so the boolean
    validators (`is_shift_head_symbs`, …, `is_safe`) are written out
    explicitly here — with exactly the shape the Coq derivation
    produces — and `safe_is_validator` is proved directly.
  - Everything on the boolean path is structurally recursive
    (`List.all`, plain fixpoints), so `is_safe` reduces in the kernel.
-/
import LCC.MenhirLib.Automaton
import LCC.MenhirLib.Validator_classes

namespace LCC.MenhirLib

namespace Validator_safe

variable {G : Grammar} (A : Automaton G)

/-- Coq stdlib `implb` (boolean implication), used by `prefix_pred`. -/
def implb (a b : Bool) : Bool := !a || b

/-- `Validator_safe.singleton_state_pred`. -/
def singleton_state_pred (state : A.state) : A.state → Bool :=
  fun state' =>
    match Comparable.compare state state' with
    | .eq => true
    | _ => false

/-- `Validator_safe.past_state_of_state`:
    `past_state_of_non_init_state`, extended to all states. -/
def past_state_of_state (state : A.state) : List (A.state → Bool) :=
  match state with
  | .Init _ => []
  | .Ninit nis => A.past_state_of_non_init_state nis

/-- `Validator_safe.head_symbs_of_state`: concatenation of last and past
    symbols. -/
def head_symbs_of_state (state : A.state) : List G.symbol :=
  match state with
  | .Init _ => []
  | .Ninit s =>
    A.last_symb_of_non_init_state s :: A.past_symb_of_non_init_state s

/-- `Validator_safe.head_states_of_state`. -/
def head_states_of_state (state : A.state) : List (A.state → Bool) :=
  singleton_state_pred A state :: past_state_of_state A state

/-! ## Validation for correctness -/

/-- `Validator_safe.prefix`: prefix predicate between two lists of
    symbols. -/
inductive Prefix : List G.symbol → List G.symbol → Prop where
  /-- `prefix_nil`. -/
  | prefix_nil (l : List G.symbol) : Prefix [] l
  /-- `prefix_cons`. -/
  | prefix_cons (l1 l2 : List G.symbol) (x : G.symbol) :
      Prefix l1 l2 → Prefix (x :: l1) (x :: l2)

/-- `Validator_safe.prefix_trans`. -/
theorem prefix_trans {l1 l2 l3 : List G.symbol} (h1 : Prefix (G := G) l1 l2) :
    Prefix (G := G) l2 l3 → Prefix (G := G) l1 l3 := by
  induction h1 generalizing l3 with
  | prefix_nil l => exact fun _ => .prefix_nil _
  | prefix_cons l1' l2' x h ih =>
    intro h2
    cases h2 with
    | prefix_cons _ l3' _ h2' => exact .prefix_cons _ _ _ (ih h2')

/-- `Validator_safe.is_prefix`. -/
def is_prefix (l1 l2 : List G.symbol) : Bool :=
  match l1, l2 with
  | [], _ => true
  | t1 :: q1, t2 :: q2 => compare_eqb t1 t2 && is_prefix q1 q2
  | _ :: _, [] => false

/-- Soundness of `is_prefix` (body of Coq's `prefix_is_validator`). -/
theorem is_prefix_correct (l1 l2 : List G.symbol)
    (h : is_prefix (G := G) l1 l2 = true) : Prefix (G := G) l1 l2 := by
  induction l1 generalizing l2 with
  | nil => exact .prefix_nil _
  | cons t1 q1 ih =>
    cases l2 with
    | nil => exact Bool.noConfusion h
    | cons t2 q2 =>
      simp only [is_prefix] at h
      rw [Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := h
      obtain rfl := compare_eqb_iff.mp h1
      exact .prefix_cons _ _ _ (ih _ h2)

/-- `Validator_safe.prefix_is_validator`. -/
instance prefix_is_validator (l1 l2 : List G.symbol) :
    IsValidator (Prefix (G := G) l1 l2) (is_prefix (G := G) l1 l2) where
  is_validator := is_prefix_correct l1 l2

/-- `Validator_safe.shift_head_symbs`: if we shift, the known top
    symbols of the destination state are a prefix of those of the source
    state (with the new symbol added). -/
def shift_head_symbs : Prop :=
  ∀ s : A.state,
    match A.action_table s with
    | .Lookahead_act awp =>
      ∀ t : G.terminal,
        match awp t with
        | .Shift_act s2 _ =>
          Prefix (G := G) (A.past_symb_of_non_init_state s2)
            (head_symbs_of_state A s)
        | _ => True
    | _ => True

/-- `Validator_safe.goto_head_symbs`. -/
def goto_head_symbs : Prop :=
  ∀ (s : A.state) (nt : G.nonterminal),
    match A.goto_table s nt with
    | some s2 =>
      Prefix (G := G) (A.past_symb_of_non_init_state s2.val)
        (head_symbs_of_state A s)
    | none => True

/-- `Validator_safe.prefix_pred`: "prefix" of predicate lists — each
    predicate of the shorter list is entailed by the corresponding one
    of the longer list. -/
inductive PrefixPred : List (A.state → Bool) → List (A.state → Bool) → Prop where
  /-- `prefix_pred_nil`. -/
  | prefix_pred_nil (l : List (A.state → Bool)) : PrefixPred [] l
  /-- `prefix_pred_cons`. -/
  | prefix_pred_cons (l1 l2 : List (A.state → Bool)) (f1 f2 : A.state → Bool) :
      (∀ x, implb (f2 x) (f1 x) = true) → PrefixPred l1 l2 →
      PrefixPred (f1 :: l1) (f2 :: l2)

/-- `Validator_safe.prefix_pred_trans`. -/
theorem prefix_pred_trans {l1 l2 l3 : List (A.state → Bool)}
    (h1 : PrefixPred A l1 l2) :
    PrefixPred A l2 l3 → PrefixPred A l1 l3 := by
  induction h1 generalizing l3 with
  | prefix_pred_nil l => exact fun _ => .prefix_pred_nil _
  | prefix_pred_cons l1' l2' f1 f2 himp h ih =>
    intro h2
    cases h2 with
    | prefix_pred_cons _ l3' _ f3 himp2 h2' =>
      refine .prefix_pred_cons _ _ _ _ (fun x => ?_) (ih h2')
      have a := himp x
      have b := himp2 x
      cases hf3 : f3 x <;> cases hf2 : f2 x <;> cases hf1 : f1 x <;>
        simp_all [implb]

/-- `Validator_safe.is_prefix_pred`. -/
def is_prefix_pred (l1 l2 : List (A.state → Bool)) : Bool :=
  match l1, l2 with
  | [], _ => true
  | f1 :: q1, f2 :: q2 =>
    ((all_list (A := A.state)).all fun x => implb (f2 x) (f1 x)) &&
      is_prefix_pred q1 q2
  | _ :: _, [] => false

/-- Soundness of `is_prefix_pred` (body of Coq's
    `prefix_pred_is_validator`). -/
theorem is_prefix_pred_correct (l1 l2 : List (A.state → Bool))
    (h : is_prefix_pred A l1 l2 = true) : PrefixPred A l1 l2 := by
  induction l1 generalizing l2 with
  | nil => exact .prefix_pred_nil _
  | cons f1 q1 ih =>
    cases l2 with
    | nil => exact Bool.noConfusion h
    | cons f2 q2 =>
      simp only [is_prefix_pred] at h
      rw [Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := h
      exact .prefix_pred_cons _ _ _ _
        (fun x => List.all_eq_true.mp h1 x (all_list_forall x)) (ih _ h2)

/-- `Validator_safe.prefix_pred_is_validator`. -/
instance prefix_pred_is_validator (l1 l2 : List (A.state → Bool)) :
    IsValidator (PrefixPred A l1 l2) (is_prefix_pred A l1 l2) where
  is_validator := is_prefix_pred_correct A l1 l2

/-- `Validator_safe.shift_past_state`: the assumptions about the state
    stack are conserved when we shift. -/
def shift_past_state : Prop :=
  ∀ s : A.state,
    match A.action_table s with
    | .Lookahead_act awp =>
      ∀ t : G.terminal,
        match awp t with
        | .Shift_act s2 _ =>
          PrefixPred A (A.past_state_of_non_init_state s2)
            (head_states_of_state A s)
        | _ => True
    | _ => True

/-- `Validator_safe.goto_past_state`. -/
def goto_past_state : Prop :=
  ∀ (s : A.state) (nt : G.nonterminal),
    match A.goto_table s nt with
    | some s2 =>
      PrefixPred A (A.past_state_of_non_init_state s2.val)
        (head_states_of_state A s)
    | none => True

/-- `Validator_safe.state_valid_after_pop`: what states are possible
    after having popped these symbols from the stack, given the
    annotation of the current state. -/
inductive StateValidAfterPop (s : A.state) :
    List G.symbol → List (A.state → Bool) → Prop where
  /-- `state_valid_after_pop_nil1`. -/
  | state_valid_after_pop_nil1 (p : A.state → Bool) (pl : List (A.state → Bool))
      (h : p s = true) : StateValidAfterPop s [] (p :: pl)
  /-- `state_valid_after_pop_nil2`. -/
  | state_valid_after_pop_nil2 (sl : List G.symbol) : StateValidAfterPop s sl []
  /-- `state_valid_after_pop_cons`. -/
  | state_valid_after_pop_cons (st : G.symbol) (sq : List G.symbol)
      (p : A.state → Bool) (pl : List (A.state → Bool))
      (h : StateValidAfterPop s sq pl) : StateValidAfterPop s (st :: sq) (p :: pl)

/-- `Validator_safe.is_state_valid_after_pop`. -/
def is_state_valid_after_pop (state : A.state) (to_pop : List G.symbol)
    (annot : List (A.state → Bool)) : Bool :=
  match annot, to_pop with
  | [], _ => true
  | p :: _, [] => p state
  | _ :: pl, _ :: sl => is_state_valid_after_pop state sl pl

/-- `StateValidAfterPop` implies the boolean check (contrapositive of
    the induction in Coq's
    `impl_is_state_valid_after_pop_is_validator`). -/
theorem is_state_valid_after_pop_complete {state : A.state}
    {sl : List G.symbol} {pl : List (A.state → Bool)}
    (h : StateValidAfterPop A state sl pl) :
    is_state_valid_after_pop A state sl pl = true := by
  induction h with
  | state_valid_after_pop_nil1 p pl hp => exact hp
  | state_valid_after_pop_nil2 sl => cases sl <;> rfl
  | state_valid_after_pop_cons st sq p pl h ih => exact ih

/-- `Validator_safe.impl_is_state_valid_after_pop_is_validator`. -/
instance impl_is_state_valid_after_pop_is_validator (state : A.state)
    (sl : List G.symbol) (pl : List (A.state → Bool)) (P : Prop) (b : Bool)
    [IsValidator P b] :
    IsValidator (StateValidAfterPop A state sl pl → P)
      (if is_state_valid_after_pop A state sl pl then b else true) where
  is_validator h hsvap := by
    rw [is_state_valid_after_pop_complete A hsvap] at h
    exact is_validator (show b = true from h)

/-- `Validator_safe.valid_for_reduce`: a state is valid for reducing a
    production when the RHS of the production will be found on the
    stack, and a goto is possible after popping it. -/
def valid_for_reduce (state : A.state) (prod : G.production) : Prop :=
  Prefix (G := G) (G.prod_rhs_rev prod) (head_symbs_of_state A state) ∧
  ∀ state_new : A.state,
    StateValidAfterPop A state_new (G.prod_rhs_rev prod)
      (head_states_of_state A state) →
    match A.goto_table state_new (G.prod_lhs prod) with
    | none =>
      match state_new with
      | .Init i => G.prod_lhs prod = A.start_nt i
      | .Ninit _ => False
    | _ => True

/-- `Validator_safe.reduce_ok`: all the states that reduce are valid for
    reduction. -/
def reduce_ok : Prop :=
  ∀ s : A.state,
    match A.action_table s with
    | .Lookahead_act awp =>
      ∀ t : G.terminal,
        match awp t with
        | .Reduce_act p => valid_for_reduce A s p
        | _ => True
    | .Default_reduce_act p => valid_for_reduce A s p

/-- `Validator_safe.safe`: the automaton is safe. -/
def safe : Prop :=
  shift_head_symbs A ∧ goto_head_symbs A ∧ shift_past_state A ∧
  goto_past_state A ∧ reduce_ok A

/-! ## The executable validator

    Coq derives the boolean validator from the `IsValidator` instances
    (`Derive is_safe SuchThat (IsValidator safe (is_safe ()))`).  Here
    it is written out explicitly, one boolean per conjunct of `safe`,
    with exactly the same computational shape. -/

/-- Validator for `shift_head_symbs`. -/
def is_shift_head_symbs : Bool :=
  (all_list (A := A.state)).all fun s =>
    match A.action_table s with
    | .Lookahead_act awp =>
      (all_list (A := G.terminal)).all fun t =>
        match awp t with
        | .Shift_act s2 _ =>
          is_prefix (G := G) (A.past_symb_of_non_init_state s2)
            (head_symbs_of_state A s)
        | _ => true
    | _ => true

/-- Validator for `goto_head_symbs`. -/
def is_goto_head_symbs : Bool :=
  (all_list (A := A.state)).all fun s =>
    (all_list (A := G.nonterminal)).all fun nt =>
      match A.goto_table s nt with
      | some s2 =>
        is_prefix (G := G) (A.past_symb_of_non_init_state s2.val)
          (head_symbs_of_state A s)
      | none => true

/-- Validator for `shift_past_state`. -/
def is_shift_past_state : Bool :=
  (all_list (A := A.state)).all fun s =>
    match A.action_table s with
    | .Lookahead_act awp =>
      (all_list (A := G.terminal)).all fun t =>
        match awp t with
        | .Shift_act s2 _ =>
          is_prefix_pred A (A.past_state_of_non_init_state s2)
            (head_states_of_state A s)
        | _ => true
    | _ => true

/-- Validator for `goto_past_state`. -/
def is_goto_past_state : Bool :=
  (all_list (A := A.state)).all fun s =>
    (all_list (A := G.nonterminal)).all fun nt =>
      match A.goto_table s nt with
      | some s2 =>
        is_prefix_pred A (A.past_state_of_non_init_state s2.val)
          (head_states_of_state A s)
      | none => true

/-- Validator for `valid_for_reduce`. -/
def is_valid_for_reduce (state : A.state) (prod : G.production) : Bool :=
  is_prefix (G := G) (G.prod_rhs_rev prod) (head_symbs_of_state A state) &&
  ((all_list (A := A.state)).all fun state_new =>
    if is_state_valid_after_pop A state_new (G.prod_rhs_rev prod)
        (head_states_of_state A state) then
      match A.goto_table state_new (G.prod_lhs prod) with
      | none =>
        match state_new with
        | .Init i => compare_eqb (G.prod_lhs prod) (A.start_nt i)
        | .Ninit _ => false
      | _ => true
    else true)

/-- Validator for `reduce_ok`. -/
def is_reduce_ok : Bool :=
  (all_list (A := A.state)).all fun s =>
    match A.action_table s with
    | .Lookahead_act awp =>
      (all_list (A := G.terminal)).all fun t =>
        match awp t with
        | .Reduce_act p => is_valid_for_reduce A s p
        | _ => true
    | .Default_reduce_act p => is_valid_for_reduce A s p

/-- Coq `is_safe` (there obtained by `Derive`). -/
def is_safe (_ : Unit) : Bool :=
  is_shift_head_symbs A && is_goto_head_symbs A && is_shift_past_state A &&
  is_goto_past_state A && is_reduce_ok A

/-! ## Soundness of the validator -/

/-- Specialize a `List.all` over a `Finite`'s `all_list`. -/
private theorem all_correct {β : Type} [Finite β] {p : β → Bool}
    (h : (all_list (A := β)).all p = true) (x : β) : p x = true :=
  List.all_eq_true.mp h x (all_list_forall x)

theorem is_shift_head_symbs_correct (h : is_shift_head_symbs A = true) :
    shift_head_symbs A := by
  intro s
  have hs := all_correct h s
  cases hact : A.action_table s with
  | Default_reduce_act p => trivial
  | Lookahead_act awp =>
    rw [hact] at hs
    intro t
    have hst := all_correct hs t
    cases hawp : awp t with
    | Shift_act s2 e =>
      rw [hawp] at hst
      exact is_prefix_correct _ _ hst
    | Reduce_act p => trivial
    | Fail_act => trivial

theorem is_goto_head_symbs_correct (h : is_goto_head_symbs A = true) :
    goto_head_symbs A := by
  intro s nt
  have hs := all_correct (all_correct h s) nt
  cases hgoto : A.goto_table s nt with
  | none => trivial
  | some s2 =>
    rw [hgoto] at hs
    exact is_prefix_correct _ _ hs

theorem is_shift_past_state_correct (h : is_shift_past_state A = true) :
    shift_past_state A := by
  intro s
  have hs := all_correct h s
  cases hact : A.action_table s with
  | Default_reduce_act p => trivial
  | Lookahead_act awp =>
    rw [hact] at hs
    intro t
    have hst := all_correct hs t
    cases hawp : awp t with
    | Shift_act s2 e =>
      rw [hawp] at hst
      exact is_prefix_pred_correct A _ _ hst
    | Reduce_act p => trivial
    | Fail_act => trivial

theorem is_goto_past_state_correct (h : is_goto_past_state A = true) :
    goto_past_state A := by
  intro s nt
  have hs := all_correct (all_correct h s) nt
  cases hgoto : A.goto_table s nt with
  | none => trivial
  | some s2 =>
    rw [hgoto] at hs
    exact is_prefix_pred_correct A _ _ hs

theorem is_valid_for_reduce_correct (state : A.state) (prod : G.production)
    (h : is_valid_for_reduce A state prod = true) :
    valid_for_reduce A state prod := by
  rw [is_valid_for_reduce, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨is_prefix_correct _ _ h1, ?_⟩
  intro state_new hpop
  have hsn := all_correct h2 state_new
  rw [is_state_valid_after_pop_complete A hpop, if_pos rfl] at hsn
  cases hgoto : A.goto_table state_new (G.prod_lhs prod) with
  | some s2 => trivial
  | none =>
    rw [hgoto] at hsn
    cases state_new with
    | Init i => exact compare_eqb_iff.mp hsn
    | Ninit nis => exact Bool.noConfusion hsn

theorem is_reduce_ok_correct (h : is_reduce_ok A = true) : reduce_ok A := by
  intro s
  have hs := all_correct h s
  cases hact : A.action_table s with
  | Default_reduce_act p =>
    rw [hact] at hs
    exact is_valid_for_reduce_correct A _ _ hs
  | Lookahead_act awp =>
    rw [hact] at hs
    intro t
    have hst := all_correct hs t
    cases hawp : awp t with
    | Reduce_act p =>
      rw [hawp] at hst
      exact is_valid_for_reduce_correct A _ _ hst
    | Shift_act s2 e => trivial
    | Fail_act => trivial

/-- `Validator_safe.safe_is_validator`. -/
theorem safe_is_validator (h : is_safe A () = true) : safe A := by
  rw [is_safe] at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  exact ⟨is_shift_head_symbs_correct A h1, is_goto_head_symbs_correct A h2,
    is_shift_past_state_correct A h3, is_goto_past_state_correct A h4,
    is_reduce_ok_correct A h5⟩

end Validator_safe

end LCC.MenhirLib
