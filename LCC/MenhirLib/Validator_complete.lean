/-
  LCC — Lean C Compiler
  Port of MenhirLib `Validator_complete.v` — the completeness validator
  of the LR(1) automaton.

  Conventions:
  - Coq's functor `Make(Import A:Automaton.T)` becomes the namespace
    `Validator_complete` with definitions parametrized by
    `{G : Grammar} (A : Automaton G)`.
  - `TerminalSet := FSetAVL.Make TerminalOrderedType` and
    `StateProdPosMap := FMapAVL.Make StateProdPosOrderedType` become the
    kernel-reducible `FSet` / `FMap` of `LCC/MenhirLib/FSetAVL.lean`,
    keyed directly by the `Comparable` instances (the `ComparableM` /
    `OrderedType_from_ComparableM` bridge modules have no Lean
    counterpart; see `Alphabet.lean`).
  - Coq *derives* `is_complete_0` by typeclass search over the
    `IsValidator` machinery (`is_validator_forall_items`,
    `is_validator_iterate_lset`, several `Hint Extern`s).  Lean cannot
    replay those synthesis scripts, so the boolean validators are
    written out explicitly below — with exactly the computational shape
    the Coq derivation produces — and `complete_is_validator` is proved
    directly.  The derivation lemmas map to this port as follows:
      * `is_validator_forall_items`  → `state_has_future_elim` (plus the
        per-property case analyses in the `*_correct` proofs);
      * `is_validator_state_has_future_subset` → the `⟨pos, _, _⟩`
        witnesses built from `FSet.subset_2` in the `*_correct` proofs;
      * `is_validator_iterate_lset`  → `foldl_bool_true` applied to the
        `TerminalSet.fold` in `is_end_reduce_correct`;
      * `is_validator_forall_lookahead_set`, `is_validator_forall_state_has_future`
        → inlined in `is_non_terminal_closed_correct` /
        `is_start_future_correct`.
  - Everything on the boolean path is structurally recursive, so
    `is_complete` reduces in the kernel.
-/
import LCC.MenhirLib.Automaton
import LCC.MenhirLib.Validator_classes
import LCC.MenhirLib.FSetAVL

namespace LCC.MenhirLib

/-- Coq `TerminalSet := FSetAVL.Make TerminalOrderedType`. -/
abbrev TerminalSet (G : Grammar) : Type := FSet G.terminal

/-- Coq `StateProdPosMap := FMapAVL.Make StateProdPosOrderedType`.
    The key type is `state × production × nat` (Lean's `×` is
    right-nested where Coq's is left-nested; the lexicographic order is
    the same up to that reassociation). -/
abbrev StateProdPosMap {G : Grammar} (A : Automaton G) : Type :=
  FMap (A.state × G.production × Nat) (TerminalSet G)

namespace Validator_complete

variable {G : Grammar} (A : Automaton G)

/-- `Validator_complete.nullable_symb`. -/
def nullable_symb (symbol : G.symbol) : Bool :=
  match symbol with
  | .NT nt => A.nullable_nterm nt
  | _ => false

/-- `Validator_complete.nullable_word`. -/
def nullable_word (word : List G.symbol) : Bool :=
  word.all (nullable_symb A)

/-- `Validator_complete.first_nterm_set`. -/
def first_nterm_set (nterm : G.nonterminal) : TerminalSet G :=
  (A.first_nterm nterm).foldl (fun acc t => FSet.add t acc) FSet.empty

/-- `Validator_complete.first_symb_set`. -/
def first_symb_set (symbol : G.symbol) : TerminalSet G :=
  match symbol with
  | .NT nt => first_nterm_set A nt
  | .T t => FSet.singleton t

/-- `Validator_complete.first_word_set`. -/
def first_word_set : List G.symbol → TerminalSet G
  | [] => FSet.empty
  | t :: q =>
    if nullable_symb A t then
      FSet.union (first_symb_set A t) (first_word_set q)
    else
      first_symb_set A t

/-- `Validator_complete.future_of_prod`: the part of an item that is
    after the dot. -/
def future_of_prod (prod : G.production) (dot_pos : Nat) : List G.symbol :=
  loop dot_pos ((G.prod_rhs_rev prod).reverse)
where
  /-- The inner `fix loop` of `future_of_prod`. -/
  loop : Nat → List G.symbol → List G.symbol
    | 0, lst => lst
    | n + 1, lst =>
      match loop n lst with
      | [] => []
      | _ :: q => q

/-- Unfolding of `future_of_prod` at a successor position (implicit in
    the Coq proofs, via `unfold future_of_prod`). -/
theorem future_of_prod_succ (prod : G.production) (pos : Nat) :
    future_of_prod (G := G) prod (pos + 1) =
      match future_of_prod (G := G) prod pos with
      | [] => []
      | _ :: q => q := rfl

/-- `Validator_complete.items_map`: a map storing all the items of all
    the states (with a `Unit` argument to delay evaluation, as in
    Coq). -/
def items_map (_ : Unit) : StateProdPosMap A :=
  (all_list (A := A.state)).foldl
    (fun acc state =>
      (A.items_of_state state).foldl
        (fun acc item =>
          let key := (state, item.prod_item, item.dot_pos_item)
          let data := item.lookaheads_item.foldl
            (fun acc t => FSet.add t acc) FSet.empty
          let old :=
            match FMap.find key acc with
            | some x => x
            | none => FSet.empty
          FMap.add key (FSet.union data old) acc)
        acc)
    FMap.empty

/-- `Validator_complete.IsItemsMap`: typeclass marking a map as (equal
    to) `items_map ()`, used in Coq to avoid recomputing it. -/
class IsItemsMap (m : StateProdPosMap A) : Prop where
  is_items_map : m = items_map A ()

instance : IsItemsMap A (items_map A ()) := ⟨rfl⟩

/-- `Validator_complete.find_items_map`. -/
def find_items_map (im : StateProdPosMap A) (state : A.state)
    (prod : G.production) (dot_pos : Nat) : TerminalSet G :=
  match FMap.find (state, prod, dot_pos) im with
  | none => FSet.empty
  | some x => x

/-- `Validator_complete.state_has_future`. -/
def state_has_future (state : A.state) (prod : G.production)
    (fut : List G.symbol) (lookahead : G.terminal) : Prop :=
  ∃ dot_pos : Nat,
    fut = future_of_prod (G := G) prod dot_pos ∧
    FSet.In lookahead (find_items_map A (items_map A ()) state prod dot_pos)

/-- `Validator_complete.forallb_items`: iterator over items.  (The Coq
    version destructures the key with a `match`; projections are used
    here, definitionally equal for the constructor-formed keys the fold
    supplies.) -/
def forallb_items (im : StateProdPosMap A)
    (P : A.state → G.production → Nat → TerminalSet G → Bool) : Bool :=
  FMap.fold (fun key set acc => acc && P key.1 key.2.1 key.2.2 set) im true

/-- `Validator_complete.is_validator_subset`. -/
instance is_validator_subset (S1 S2 : TerminalSet G) :
    IsValidator (FSet.Subset S1 S2) (FSet.subset S1 S2) where
  is_validator := FSet.subset_2

/-! ## Generic facts about `&&`-accumulating folds

    These replace the inductions on `InA` buried in Coq's
    `is_validator_iterate_lset` and `is_validator_forall_items`. -/

/-- If an `&&`-monotone boolean fold returns `true`, the accumulator was
    `true` and the step succeeded on every list element. -/
private theorem foldl_bool_true {β : Type} {step : Bool → β → Bool}
    (hmono : ∀ p, step false p = false) :
    ∀ {l : List β} {b : Bool}, l.foldl step b = true →
      b = true ∧ ∀ p ∈ l, step true p = true := by
  intro l
  induction l with
  | nil => exact fun h => ⟨h, fun p hp => absurd hp (List.not_mem_nil)⟩
  | cons hd tl ih =>
    intro b h
    obtain ⟨hstep, htl⟩ := ih h
    have hb : b = true := by
      cases hbv : b
      · rw [hbv, hmono hd] at hstep
        exact Bool.noConfusion hstep
      · rfl
    subst hb
    refine ⟨rfl, fun p hp => ?_⟩
    cases hp with
    | head => exact hstep
    | tail _ h' => exact htl p h'

/-- A successful `forallb_items` certifies `P` on every binding of the
    map (via `FMap.find_2`; kernel of Coq's
    `is_validator_forall_items`). -/
theorem forallb_items_spec {im : StateProdPosMap A}
    {P : A.state → G.production → Nat → TerminalSet G → Bool}
    (h : forallb_items A im P = true) {st : A.state} {prod : G.production}
    {pos : Nat} {lset : TerminalSet G}
    (hfind : FMap.find (st, prod, pos) im = some lset) :
    P st prod pos lset = true := by
  have hmem : ((st, prod, pos), lset) ∈ FMap.elements im := FMap.find_2 hfind
  rw [forallb_items, FMap.fold_1] at h
  have hall := (foldl_bool_true
    (step := fun (acc : Bool) (p : (A.state × G.production × Nat) × TerminalSet G) =>
      acc && P p.1.1 p.1.2.1 p.1.2.2 p.2)
    (fun _ => rfl) h).2
  have happ := hall _ hmem
  simpa using happ

/-- Unpack a `state_has_future` hypothesis against a successful
    `forallb_items` run: there is an item behind it, and `P` holds on
    that item.  This is the workhorse replacing Coq's
    `is_validator_forall_items`. -/
theorem state_has_future_elim
    {P : A.state → G.production → Nat → TerminalSet G → Bool}
    (h : forallb_items A (items_map A ()) P = true) {st : A.state}
    {prod : G.production} {fut : List G.symbol} {lookahead : G.terminal}
    (hsf : state_has_future A st prod fut lookahead) :
    ∃ (pos : Nat) (lset : TerminalSet G),
      fut = future_of_prod (G := G) prod pos ∧ FSet.In lookahead lset ∧
      P st prod pos lset = true := by
  obtain ⟨pos, hfut, hin⟩ := hsf
  unfold find_items_map at hin
  cases hfind : FMap.find (st, prod, pos) (items_map A ()) with
  | none => rw [hfind] at hin; exact absurd hin FSet.empty_1
  | some lset =>
    rw [hfind] at hin
    exact ⟨pos, lset, hfut, hin, forallb_items_spec A h hfind⟩

/-! ## Validation for completeness: the specification -/

/-- `Validator_complete.nullable_stable`: the nullable predicate is a
    fixpoint. -/
def nullable_stable : Prop :=
  ∀ p : G.production,
    if nullable_word A (G.prod_rhs_rev p) then
      A.nullable_nterm (G.prod_lhs p) = true
    else True

/-- `Validator_complete.first_stable`: the first predicate is a
    fixpoint. -/
def first_stable : Prop :=
  ∀ p : G.production,
    FSet.Subset (first_word_set A (G.prod_rhs_rev p).reverse)
      (first_nterm_set A (G.prod_lhs p))

/-- `Validator_complete.start_future`: the initial state has all the
    `S ⇒ .u` items. -/
def start_future : Prop :=
  ∀ (init : A.initstate) (p : G.production),
    G.prod_lhs p = A.start_nt init →
    ∀ t : G.terminal,
      state_has_future A (.Init init) p (G.prod_rhs_rev p).reverse t

/-- `Validator_complete.terminal_shift`. -/
def terminal_shift : Prop :=
  ∀ (s1 : A.state) (prod : G.production) (fut : List G.symbol)
      (lookahead : G.terminal),
    state_has_future A s1 prod fut lookahead →
    match fut with
    | .T t :: q =>
      match A.action_table s1 with
      | .Lookahead_act awp =>
        match awp t with
        | .Shift_act s2 _ => state_has_future A (.Ninit s2) prod q lookahead
        | _ => False
      | _ => False
    | _ => True

/-- `Validator_complete.end_reduce`. -/
def end_reduce : Prop :=
  ∀ (s : A.state) (prod : G.production) (fut : List G.symbol)
      (lookahead : G.terminal),
    state_has_future A s prod fut lookahead →
    match fut with
    | [] =>
      match A.action_table s with
      | .Default_reduce_act p => p = prod
      | .Lookahead_act awt =>
        match awt lookahead with
        | .Reduce_act p => p = prod
        | _ => False
    | _ => True

/-- `Validator_complete.non_terminal_goto`. -/
def non_terminal_goto : Prop :=
  ∀ (s1 : A.state) (prod : G.production) (fut : List G.symbol)
      (lookahead : G.terminal),
    state_has_future A s1 prod fut lookahead →
    match fut with
    | .NT nt :: q =>
      match A.goto_table s1 nt with
      | some s2 => state_has_future A (.Ninit s2.val) prod q lookahead
      | none => False
    | _ => True

/-- `Validator_complete.start_goto`. -/
def start_goto : Prop :=
  ∀ init : A.initstate,
    match A.goto_table (.Init init) (A.start_nt init) with
    | none => True
    | some _ => False

/-- `Validator_complete.non_terminal_closed`: closure property of item
    sets. -/
def non_terminal_closed : Prop :=
  ∀ (s1 : A.state) (prod : G.production) (fut : List G.symbol)
      (lookahead : G.terminal),
    state_has_future A s1 prod fut lookahead →
    match fut with
    | .NT nt :: q =>
      ∀ p : G.production, G.prod_lhs p = nt →
        (if nullable_word A q then
          state_has_future A s1 p (future_of_prod (G := G) p 0) lookahead
        else True) ∧
        (∀ lookahead2 : G.terminal,
          FSet.In lookahead2 (first_word_set A q) →
          state_has_future A s1 p (future_of_prod (G := G) p 0) lookahead2)
    | _ => True

/-- `Validator_complete.complete`: the automaton is complete. -/
def complete : Prop :=
  nullable_stable A ∧ first_stable A ∧ start_future A ∧ terminal_shift A ∧
  end_reduce A ∧ non_terminal_goto A ∧ start_goto A ∧ non_terminal_closed A

/-! ## The executable validator

    Coq derives `is_complete_0` by typeclass search; here it is written
    out explicitly, one boolean per conjunct, with the same
    computational shape as the derived term. -/

/-- Validator for `nullable_stable`. -/
def is_nullable_stable : Bool :=
  (all_list (A := G.production)).all fun p =>
    if nullable_word A (G.prod_rhs_rev p) then A.nullable_nterm (G.prod_lhs p)
    else true

/-- Validator for `first_stable`. -/
def is_first_stable : Bool :=
  (all_list (A := G.production)).all fun p =>
    FSet.subset (first_word_set A (G.prod_rhs_rev p).reverse)
      (first_nterm_set A (G.prod_lhs p))

/-- Validator for `start_future`. -/
def is_start_future (im : StateProdPosMap A) : Bool :=
  (all_list (A := A.initstate)).all fun init =>
    (all_list (A := G.production)).all fun p =>
      if compare_eqb (G.prod_lhs p) (A.start_nt init) then
        (all_list (A := G.terminal)).all fun t =>
          FSet.mem t (find_items_map A im (.Init init) p 0)
      else true

/-- Validator for `terminal_shift`. -/
def is_terminal_shift (im : StateProdPosMap A) : Bool :=
  forallb_items A im fun s1 prod pos lset =>
    match future_of_prod (G := G) prod pos with
    | .T t :: _ =>
      match A.action_table s1 with
      | .Lookahead_act awp =>
        match awp t with
        | .Shift_act s2 _ =>
          FSet.subset lset (find_items_map A im (.Ninit s2) prod (pos + 1))
        | _ => false
      | _ => false
    | _ => true

/-- `Validator_complete.is_end_reduce` (the only validator Coq also
    writes out explicitly). -/
def is_end_reduce (im : StateProdPosMap A) : Bool :=
  forallb_items A im fun s prod pos lset =>
    match future_of_prod (G := G) prod pos with
    | [] =>
      match A.action_table s with
      | .Default_reduce_act p => compare_eqb p prod
      | .Lookahead_act awt =>
        FSet.fold (fun lookahead acc =>
          match awt lookahead with
          | .Reduce_act p => acc && compare_eqb p prod
          | _ => false) lset true
    | _ => true

/-- Validator for `non_terminal_goto`. -/
def is_non_terminal_goto (im : StateProdPosMap A) : Bool :=
  forallb_items A im fun s1 prod pos lset =>
    match future_of_prod (G := G) prod pos with
    | .NT nt :: _ =>
      match A.goto_table s1 nt with
      | some s2 =>
        FSet.subset lset (find_items_map A im (.Ninit s2.val) prod (pos + 1))
      | none => false
    | _ => true

/-- Validator for `start_goto`. -/
def is_start_goto : Bool :=
  (all_list (A := A.initstate)).all fun init =>
    match A.goto_table (.Init init) (A.start_nt init) with
    | none => true
    | some _ => false

/-- Validator for `non_terminal_closed`. -/
def is_non_terminal_closed (im : StateProdPosMap A) : Bool :=
  forallb_items A im fun s1 prod pos lset =>
    match future_of_prod (G := G) prod pos with
    | .NT nt :: q =>
      (all_list (A := G.production)).all fun p =>
        if compare_eqb (G.prod_lhs p) nt then
          (if nullable_word A q then
            FSet.subset lset (find_items_map A im s1 p 0)
          else true) &&
          FSet.subset (first_word_set A q) (find_items_map A im s1 p 0)
        else true
    | _ => true

/-- Coq `is_complete_0` (derived there by `Derive`; explicit here). -/
def is_complete_0 (im : StateProdPosMap A) : Bool :=
  is_nullable_stable A && is_first_stable A && is_start_future A im &&
  is_terminal_shift A im && is_end_reduce A im && is_non_terminal_goto A im &&
  is_start_goto A && is_non_terminal_closed A im

/-- `Validator_complete.is_complete`. -/
def is_complete (_ : Unit) : Bool := is_complete_0 A (items_map A ())

/-! ## Soundness of the validator -/

theorem is_nullable_stable_correct (h : is_nullable_stable A = true) :
    nullable_stable A := by
  rw [is_nullable_stable] at h
  intro p
  have hp := all_list_all_correct h p
  cases hn : nullable_word A (G.prod_rhs_rev p)
  · trivial
  · rw [hn] at hp
    exact hp

theorem is_first_stable_correct (h : is_first_stable A = true) :
    first_stable A := by
  rw [is_first_stable] at h
  intro p
  exact FSet.subset_2 (all_list_all_correct h p)

theorem is_start_future_correct
    (h : is_start_future A (items_map A ()) = true) : start_future A := by
  rw [is_start_future] at h
  intro init p hlhs t
  have hp := all_list_all_correct (all_list_all_correct h init) p
  rw [hlhs, compare_eqb_refl] at hp
  have ht := all_list_all_correct hp t
  exact ⟨0, rfl, FSet.mem_2 ht⟩

theorem is_terminal_shift_correct
    (h : is_terminal_shift A (items_map A ()) = true) : terminal_shift A := by
  rw [is_terminal_shift] at h
  intro s1 prod fut lookahead hsf
  obtain ⟨pos, lset, hfut, hin, hP⟩ := state_has_future_elim A h hsf
  subst hfut
  cases hf : future_of_prod (G := G) prod pos with
  | nil => trivial
  | cons shd q =>
    cases shd with
    | NT nt => trivial
    | T t =>
      rw [hf] at hP
      simp only [] at hP ⊢
      cases hact : A.action_table s1 with
      | Default_reduce_act p =>
        rw [hact] at hP
        exact Bool.noConfusion hP
      | Lookahead_act awp =>
        rw [hact] at hP
        simp only [] at hP ⊢
        cases hawp : awp t with
        | Reduce_act p => rw [hawp] at hP; exact Bool.noConfusion hP
        | Fail_act => rw [hawp] at hP; exact Bool.noConfusion hP
        | Shift_act s2 e =>
          rw [hawp] at hP
          have hq : future_of_prod (G := G) prod (pos + 1) = q := by
            rw [future_of_prod_succ (G := G), hf]
          exact ⟨pos + 1, hq.symm, FSet.subset_2 hP lookahead hin⟩

theorem is_end_reduce_correct (h : is_end_reduce A (items_map A ()) = true) :
    end_reduce A := by
  rw [is_end_reduce] at h
  intro s prod fut lookahead hsf
  obtain ⟨pos, lset, hfut, hin, hP⟩ := state_has_future_elim A h hsf
  subst hfut
  cases hf : future_of_prod (G := G) prod pos with
  | cons shd q => trivial
  | nil =>
    rw [hf] at hP
    simp only [] at hP ⊢
    cases hact : A.action_table s with
    | Default_reduce_act p =>
      rw [hact] at hP
      exact compare_eqb_iff.mp hP
    | Lookahead_act awt =>
      rw [hact] at hP
      simp only [] at hP ⊢
      rw [FSet.fold_1] at hP
      have hall := (foldl_bool_true
        (step := fun acc look =>
          match awt look with
          | .Reduce_act p => acc && compare_eqb p prod
          | _ => false)
        (fun look => by cases hw : awt look <;> rfl) hP).2
      have hstep := hall lookahead hin
      cases hawt : awt lookahead with
      | Reduce_act p =>
        rw [hawt] at hstep
        exact compare_eqb_iff.mp (by simpa using hstep)
      | Shift_act s2 e => rw [hawt] at hstep; exact Bool.noConfusion hstep
      | Fail_act => rw [hawt] at hstep; exact Bool.noConfusion hstep

theorem is_non_terminal_goto_correct
    (h : is_non_terminal_goto A (items_map A ()) = true) :
    non_terminal_goto A := by
  rw [is_non_terminal_goto] at h
  intro s1 prod fut lookahead hsf
  obtain ⟨pos, lset, hfut, hin, hP⟩ := state_has_future_elim A h hsf
  subst hfut
  cases hf : future_of_prod (G := G) prod pos with
  | nil => trivial
  | cons shd q =>
    cases shd with
    | T t => trivial
    | NT nt =>
      rw [hf] at hP
      simp only [] at hP ⊢
      cases hgoto : A.goto_table s1 nt with
      | none => rw [hgoto] at hP; exact Bool.noConfusion hP
      | some s2 =>
        rw [hgoto] at hP
        have hq : future_of_prod (G := G) prod (pos + 1) = q := by
          rw [future_of_prod_succ (G := G), hf]
        exact ⟨pos + 1, hq.symm, FSet.subset_2 hP lookahead hin⟩

theorem is_start_goto_correct (h : is_start_goto A = true) : start_goto A := by
  rw [is_start_goto] at h
  intro init
  have hi := all_list_all_correct h init
  cases hg : A.goto_table (.Init init) (A.start_nt init) with
  | none => trivial
  | some s2 => rw [hg] at hi; exact Bool.noConfusion hi

theorem is_non_terminal_closed_correct
    (h : is_non_terminal_closed A (items_map A ()) = true) :
    non_terminal_closed A := by
  rw [is_non_terminal_closed] at h
  intro s1 prod fut lookahead hsf
  obtain ⟨pos, lset, hfut, hin, hP⟩ := state_has_future_elim A h hsf
  subst hfut
  cases hf : future_of_prod (G := G) prod pos with
  | nil => trivial
  | cons shd q =>
    cases shd with
    | T t => trivial
    | NT nt =>
      rw [hf] at hP
      simp only [] at hP ⊢
      intro p hlhs
      have hp := all_list_all_correct hP p
      rw [hlhs, compare_eqb_refl, if_pos rfl, Bool.and_eq_true] at hp
      obtain ⟨hc1, hc2⟩ := hp
      constructor
      · cases hnw : nullable_word A q
        · trivial
        · rw [hnw] at hc1
          exact ⟨0, rfl, FSet.subset_2 hc1 lookahead hin⟩
      · intro lookahead2 hin2
        exact ⟨0, rfl, FSet.subset_2 hc2 lookahead2 hin2⟩

/-- Coq `complete_0_is_validator`. -/
theorem complete_0_is_validator
    (h : is_complete_0 A (items_map A ()) = true) : complete A := by
  rw [is_complete_0] at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  exact ⟨is_nullable_stable_correct A h1, is_first_stable_correct A h2,
    is_start_future_correct A h3, is_terminal_shift_correct A h4,
    is_end_reduce_correct A h5, is_non_terminal_goto_correct A h6,
    is_start_goto_correct A h7, is_non_terminal_closed_correct A h8⟩

/-- `Validator_complete.complete_is_validator`. -/
theorem complete_is_validator (h : is_complete A () = true) : complete A :=
  complete_0_is_validator A h

end Validator_complete

end LCC.MenhirLib
