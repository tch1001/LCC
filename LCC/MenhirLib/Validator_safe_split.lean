/-
  LCC — Lean C Compiler
  State-range decomposition of the original safety-validator conjuncts.

  Each range can be kernel-checked in a separate process. The bridges below
  recover the unchanged validators from complete, bounded range coverage.
-/
import LCC.MenhirLib.Validator_safe
import LCC.MenhirLib.Validator_complete_split

namespace LCC.MenhirLib.Validator_safe

variable {G : Grammar} (A : Automaton G)

/-- Check a state predicate only on the half-open index range `[lower, upper)`. -/
def stateChunk (stateIdx : A.state → Nat) (body : A.state → Bool)
    (lower upper : Nat) : Bool :=
  (all_list (A := A.state)).all fun state =>
    if lower ≤ stateIdx state ∧ stateIdx state < upper then body state else true

/-- Conjoin separately checked state ranges without evaluating another body. -/
def stateChunkAll (stateIdx : A.state → Nat) (body : A.state → Bool) :
    List (Nat × Nat) → Bool
  | [] => true
  | (lower, upper) :: ranges =>
      stateChunk A stateIdx body lower upper && stateChunkAll stateIdx body ranges

theorem stateChunk_of_bounds (stateIdx : A.state → Nat) (body : A.state → Bool)
    (lower upper : Nat) (checked : stateChunk A stateIdx body lower upper = true)
    (state : A.state) (bounds : lower ≤ stateIdx state ∧ stateIdx state < upper) :
    body state = true := by
  have checkedState := List.all_eq_true.mp checked state (all_list_forall state)
  simpa only [if_pos bounds] using checkedState

theorem stateChunk_empty (stateIdx : A.state → Nat) (body : A.state → Bool)
    (bound : Nat) : stateChunk A stateIdx body bound bound = true := by
  apply List.all_eq_true.mpr
  intro state _
  change (if bound ≤ stateIdx state ∧ stateIdx state < bound then body state else true) = true
  rw [if_neg (by omega)]

/-- Contiguous checked ranges imply the check on their entire interval. -/
theorem forallb_state_chunks (stateIdx : A.state → Nat) (body : A.state → Bool) :
    ∀ (ranges : List (Nat × Nat)) (lower upper : Nat),
      Validator_complete.chain lower upper ranges = true →
      stateChunkAll A stateIdx body ranges = true →
      stateChunk A stateIdx body lower upper = true
  | [], lower, upper, covered, _ => by
      simp only [Validator_complete.chain, beq_iff_eq] at covered
      subst upper
      exact stateChunk_empty A stateIdx body lower
  | (start, stop) :: ranges, lower, upper, covered, checked => by
      simp only [Validator_complete.chain, Bool.and_eq_true, beq_iff_eq,
        decide_eq_true_eq] at covered
      obtain ⟨⟨rfl, _⟩, coveredRest⟩ := covered
      simp only [stateChunkAll, Bool.and_eq_true] at checked
      obtain ⟨checkedFirst, checkedRest⟩ := checked
      have checkedTail := forallb_state_chunks stateIdx body ranges stop upper
        coveredRest checkedRest
      apply List.all_eq_true.mpr
      intro state _
      change (if start ≤ stateIdx state ∧ stateIdx state < upper then body state else true) = true
      split
      · rename_i bounds
        by_cases beforeStop : stateIdx state < stop
        · exact stateChunk_of_bounds A stateIdx body start stop checkedFirst state
            ⟨bounds.1, beforeStop⟩
        · exact stateChunk_of_bounds A stateIdx body stop upper checkedTail state
            ⟨by omega, bounds.2⟩
      · rfl

/-- Recover the exact all-states predicate, given a bound covering every state. -/
theorem stateAll_of_chunks (stateIdx : A.state → Nat) (body : A.state → Bool)
    (bound : Nat) (stateBound : ∀ state, stateIdx state < bound)
    (ranges : List (Nat × Nat))
    (covered : Validator_complete.chain 0 bound ranges = true)
    (checked : stateChunkAll A stateIdx body ranges = true) :
    (all_list (A := A.state)).all body = true := by
  have checkedAll := forallb_state_chunks A stateIdx body ranges 0 bound covered checked
  apply List.all_eq_true.mpr
  intro state _
  exact stateChunk_of_bounds A stateIdx body 0 bound checkedAll state
    ⟨Nat.zero_le _, stateBound state⟩

/-- The unchanged outer-state body of `is_goto_past_state`. -/
def gotoPastStateBody (state : A.state) : Bool :=
  (all_list (A := G.nonterminal)).all fun nonterminal =>
    match A.goto_table state nonterminal with
    | some destination =>
        is_prefix_pred A (A.past_state_of_non_init_state destination.val)
          (head_states_of_state A state)
    | none => true

/-- The unchanged outer-state body of `is_shift_past_state`. -/
def shiftPastStateBody (state : A.state) : Bool :=
  match A.action_table state with
  | .Lookahead_act action =>
      (all_list (A := G.terminal)).all fun terminal =>
        match action terminal with
        | .Shift_act destination _ =>
            is_prefix_pred A (A.past_state_of_non_init_state destination)
              (head_states_of_state A state)
        | _ => true
  | _ => true

/-- The unchanged outer-state body of `is_reduce_ok`. -/
def reduceOkBody (state : A.state) : Bool :=
  match A.action_table state with
  | .Lookahead_act action =>
      (all_list (A := G.terminal)).all fun terminal =>
        match action terminal with
        | .Reduce_act production => is_valid_for_reduce A state production
        | _ => true
  | .Default_reduce_act production => is_valid_for_reduce A state production

theorem is_goto_past_state_eq :
    is_goto_past_state A = (all_list (A := A.state)).all (gotoPastStateBody A) := rfl

theorem is_shift_past_state_eq :
    is_shift_past_state A = (all_list (A := A.state)).all (shiftPastStateBody A) := rfl

theorem is_reduce_ok_eq :
    is_reduce_ok A = (all_list (A := A.state)).all (reduceOkBody A) := rfl

theorem is_goto_past_state_of_chunks (stateIdx : A.state → Nat)
    (bound : Nat) (stateBound : ∀ state, stateIdx state < bound)
    (ranges : List (Nat × Nat))
    (covered : Validator_complete.chain 0 bound ranges = true)
    (checked : stateChunkAll A stateIdx (gotoPastStateBody A) ranges = true) :
    is_goto_past_state A = true := by
  rw [is_goto_past_state_eq]
  exact stateAll_of_chunks A stateIdx (gotoPastStateBody A) bound stateBound
    ranges covered checked

theorem is_shift_past_state_of_chunks (stateIdx : A.state → Nat)
    (bound : Nat) (stateBound : ∀ state, stateIdx state < bound)
    (ranges : List (Nat × Nat))
    (covered : Validator_complete.chain 0 bound ranges = true)
    (checked : stateChunkAll A stateIdx (shiftPastStateBody A) ranges = true) :
    is_shift_past_state A = true := by
  rw [is_shift_past_state_eq]
  exact stateAll_of_chunks A stateIdx (shiftPastStateBody A) bound stateBound
    ranges covered checked

theorem is_reduce_ok_of_chunks (stateIdx : A.state → Nat)
    (bound : Nat) (stateBound : ∀ state, stateIdx state < bound)
    (ranges : List (Nat × Nat))
    (covered : Validator_complete.chain 0 bound ranges = true)
    (checked : stateChunkAll A stateIdx (reduceOkBody A) ranges = true) :
    is_reduce_ok A = true := by
  rw [is_reduce_ok_eq]
  exact stateAll_of_chunks A stateIdx (reduceOkBody A) bound stateBound
    ranges covered checked

end LCC.MenhirLib.Validator_safe
