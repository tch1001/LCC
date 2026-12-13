/-
  LCC — Lean C Compiler
  Instantiate the argument-area part of backend/Conventions.v for ARM32.

  Architecture-independent consequences of the target calling convention:
  argument-area bounds, parameter locations, tail-call eligibility.
-/
import LCC.ARM.Conventions1

namespace LCC.ARM

variable (cfg : Config)

/-- Every flattened argument location is acceptable. -/
theorem loc_arguments_acceptable_2 (s : Signature) (l : Loc)
    (h : l ∈ regs_of_rpairs (loc_arguments cfg s)) :
    loc_argument_acceptable l := by
  obtain ⟨p, hp, hl⟩ := in_regs_of_rpairs_inv h
  have ha := loc_arguments_acceptable cfg s p hp
  cases p with
  | One x =>
      simp only [regs_of_rpair, List.mem_singleton] at hl
      subst x
      exact ha
  | Twolong hi lo =>
      simp [regs_of_rpair] at hl
      rcases hl with rfl | rfl
      · exact ha.1
      · exact ha.2

/-! ## Stack size of function arguments -/

/-- Increase an accumulator to cover one outgoing stack location. -/
def max_outgoing_1 (accu : Int) (l : Loc) : Int :=
  match l with
  | .S .Outgoing ofs ty => max accu (ofs + slot_typesize ty)
  | _ => accu

/-- Increase an accumulator to cover both locations of an argument pair. -/
def max_outgoing_2 (accu : Int) (rl : Rpair Loc) : Int :=
  match rl with
  | .One l => max_outgoing_1 accu l
  | .Twolong l₁ l₂ => max_outgoing_1 (max_outgoing_1 accu l₁) l₂

/-- Number of outgoing 32-bit stack slots needed for a call. -/
def size_arguments (s : Signature) : Int :=
  (loc_arguments cfg s).foldl max_outgoing_2 0

private theorem max_outgoing_1_above (n : Int) (l : Loc) :
    n ≤ max_outgoing_1 n l := by
  cases l with
  | R _ => exact Int.le_refl _
  | S sl ofs ty =>
      cases sl with
      | Local => exact Int.le_refl _
      | Incoming => exact Int.le_refl _
      | Outgoing => exact Int.le_max_left _ _

private theorem max_outgoing_2_above (n : Int) (p : Rpair Loc) :
    n ≤ max_outgoing_2 n p := by
  cases p with
  | One l => exact max_outgoing_1_above n l
  | Twolong l₁ l₂ =>
      exact Int.le_trans (max_outgoing_1_above n l₁)
        (max_outgoing_1_above (max_outgoing_1 n l₁) l₂)

/-- Folding `max_outgoing_2` never decreases its accumulator. -/
theorem fold_max_outgoing_above (l : List (Rpair Loc)) (n : Int) :
    (l.foldl max_outgoing_2 n) ≥ n := by
  induction l generalizing n with
  | nil => exact Int.le_refl _
  | cons p l ih =>
      rw [List.foldl_cons]
      exact Int.le_trans (max_outgoing_2_above n p) (ih (max_outgoing_2 n p))

/-- Argument stack size is nonnegative. -/
theorem size_arguments_above (s : Signature) : size_arguments cfg s ≥ 0 := by
  exact fold_max_outgoing_above (loc_arguments cfg s) 0

private theorem max_outgoing_2_contains (p : Rpair Loc) (n ofs : Int) (ty : Typ)
    (h : .S .Outgoing ofs ty ∈ regs_of_rpair p) :
    ofs + slot_typesize ty ≤ max_outgoing_2 n p := by
  cases p with
  | One l =>
      simp only [regs_of_rpair, List.mem_singleton] at h
      subst l
      exact Int.le_max_right _ _
  | Twolong hi lo =>
      simp [regs_of_rpair] at h
      rcases h with h | h
      · subst hi
        exact Int.le_trans (Int.le_max_right n (ofs + slot_typesize ty))
          (max_outgoing_1_above (max n (ofs + slot_typesize ty)) lo)
      · subst lo
        exact Int.le_max_right _ _

private theorem fold_max_outgoing_contains (args : List (Rpair Loc))
    (n ofs : Int) (ty : Typ)
    (h : .S .Outgoing ofs ty ∈ regs_of_rpairs args) :
    ofs + slot_typesize ty ≤ args.foldl max_outgoing_2 n := by
  induction args generalizing n with
  | nil => simp [regs_of_rpairs] at h
  | cons p args ih =>
      simp only [regs_of_rpairs, List.mem_append] at h
      rw [List.foldl_cons]
      rcases h with hp | ht
      · exact Int.le_trans (max_outgoing_2_contains p n ofs ty hp)
          (fold_max_outgoing_above args (max_outgoing_2 n p))
      · exact ih (max_outgoing_2 n p) ht

/-- Every outgoing argument slot ends no later than `size_arguments`. -/
theorem loc_arguments_bounded (s : Signature) (ofs : Int) (ty : Typ)
    (h : .S .Outgoing ofs ty ∈ regs_of_rpairs (loc_arguments cfg s)) :
    ofs + slot_typesize ty ≤ size_arguments cfg s := by
  unfold size_arguments
  exact fold_max_outgoing_contains (loc_arguments cfg s) 0 ofs ty h

/-! ## Location of function parameters -/

/-- Convert a caller's outgoing slot into the callee's incoming slot. -/
def parameter_of_argument : Loc → Loc
  | .S .Outgoing n ty => .S .Incoming n ty
  | l => l

/-- Locations from which a callee reads its parameters. -/
def loc_parameters (s : Signature) : List (Rpair Loc) :=
  (loc_arguments cfg s).map (map_rpair parameter_of_argument)

private theorem regs_of_rpairs_map_rpair {A B : Type}
    (f : A → B) (l : List (Rpair A)) :
    regs_of_rpairs (l.map (map_rpair f)) = (regs_of_rpairs l).map f := by
  induction l with
  | nil => rfl
  | cons p l ih =>
      cases p <;>
        simp [regs_of_rpairs, regs_of_rpair, map_rpair, ih]

/-- An incoming parameter slot corresponds to the same outgoing argument
    slot at the caller. -/
theorem incoming_slot_in_parameters (ofs : Int) (ty : Typ) (sg : Signature)
    (h : .S .Incoming ofs ty ∈ regs_of_rpairs (loc_parameters cfg sg)) :
    .S .Outgoing ofs ty ∈ regs_of_rpairs (loc_arguments cfg sg) := by
  rw [loc_parameters, regs_of_rpairs_map_rpair] at h
  obtain ⟨x, hx, heq⟩ := List.mem_map.mp h
  have hacceptable := loc_arguments_acceptable_2 cfg sg x hx
  cases x with
  | R r => simp [parameter_of_argument] at heq
  | S sl pos xty =>
      cases sl with
      | Local => simp [loc_argument_acceptable, loc_argument_charact] at hacceptable
      | Incoming => simp [loc_argument_acceptable, loc_argument_charact] at hacceptable
      | Outgoing =>
          change Loc.S .Incoming pos xty = Loc.S .Incoming ofs ty at heq
          injection heq with hpos hty
          subst pos
          subst xty
          exact hx

/-! ## Tail calls -/

/-- A tail call is possible exactly when all arguments are register passed. -/
def tailcall_possible (s : Signature) : Prop :=
  ∀ l, l ∈ regs_of_rpairs (loc_arguments cfg s) →
    match l with
    | .R _ => True
    | .S _ _ _ => False

/-- Executable sufficient test for tail-call eligibility. -/
def tailcall_is_possible (sg : Signature) : Bool :=
  (regs_of_rpairs (loc_arguments cfg sg)).all fun l =>
    match l with
    | .R _ => true
    | .S _ _ _ => false

/-- Correctness of the executable tail-call test. -/
theorem tailcall_is_possible_correct (s : Signature)
    (h : tailcall_is_possible cfg s = true) : tailcall_possible cfg s := by
  rw [tailcall_is_possible, List.all_eq_true] at h
  intro l hl
  have ht := h l hl
  cases l with
  | R _ => trivial
  | S _ _ _ => simp at ht

/-- A zero-sized outgoing area implies that all arguments are register
    passed, hence a tail call is possible. -/
theorem zero_size_arguments_tailcall_possible (sg : Signature)
    (hsize : size_arguments cfg sg = 0) : tailcall_possible cfg sg := by
  intro l hl
  have hacceptable := loc_arguments_acceptable_2 cfg sg l hl
  cases l with
  | R _ => trivial
  | S sl ofs ty =>
      cases sl with
      | Local => simp [loc_argument_acceptable, loc_argument_charact] at hacceptable
      | Incoming => simp [loc_argument_acceptable, loc_argument_charact] at hacceptable
      | Outgoing =>
          rcases hacceptable with ⟨hnonneg, _⟩
          have hb := loc_arguments_bounded cfg sg ofs ty hl
          have hpos := slot_typesize_pos ty
          rw [hsize] at hb
          exact (by omega)

end LCC.ARM
