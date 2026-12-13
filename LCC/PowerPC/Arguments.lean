/- Argument disjointness for the EABI cursor, including split longs. -/
import LCC.PowerPC.Conventions1

namespace LCC.PowerPC

/-- Byte-independent separation in machine registers and abstract stack
    slots. A two-word outgoing float must not alias either half of a long. -/
def Loc.diff : Loc → Loc → Prop
  | .R a, .R b => a ≠ b
  | .S a x t, .S b y u => a ≠ b ∨ x + slot_typesize t ≤ y ∨ y + slot_typesize u ≤ x
  | _, _ => True

def Loc.type (c : Config) : Loc → Typ
  | .R r => mreg_type c r
  | .S _ _ ty => ty

namespace Arguments

private def position (s : Cursor) (r : Mreg) :=
  if is_float_reg r then s.fr + 1 else s.ir + 3

private def available (s : Cursor) : Loc → Prop
  | .R r => position s r ≤ regno r
  | .S _ ofs _ => s.ofs ≤ ofs

private def consumed (s : Cursor) : Loc → Prop
  | .R r => regno r < position s r
  | .S _ ofs ty => ofs + slot_typesize ty ≤ s.ofs

private def advances (s t : Cursor) :=
  s.ir ≤ t.ir ∧ s.fr ≤ t.fr ∧ s.ofs ≤ t.ofs

private theorem available_mono {s t : Cursor} (h : advances s t) (l : Loc)
    (hl : available t l) : available s l := by
  rcases h with ⟨hi,hf,ho⟩
  cases l with
  | R r =>
    simp only [available, position] at *
    split at hl <;> rename_i he <;> simp only [he, Bool.false_eq_true, ↓reduceIte] <;> omega
  | S => exact Int.le_trans ho hl

private theorem separated {s : Cursor} {a b : Loc} (ha : consumed s a) (hb : available s b) :
    Loc.diff a b := by
  cases a <;> cases b <;> simp only [consumed, available, Loc.diff] at *
  · intro e
    subst e
    omega
  · exact .inr (.inl (Int.le_trans ha hb))

private structure Assigned (s : Cursor) (p : Rpair Loc × Cursor) : Prop where
  next : advances s p.2
  distinct : (regs_of_rpair p.1).Pairwise Loc.diff
  interval : ∀ l ∈ regs_of_rpair p.1, available s l ∧ consumed p.2 l

private theorem stack_assigned (s : Cursor) (ty : Typ) : Assigned s (stack_arg ty s) := by
  have pos : 0 < typealign ty := by cases ty <;> decide
  have ha := align_le s.ofs _ pos
  have sz : typealign ty = slot_typesize ty := rfl
  constructor
  · simp only [advances, stack_arg]
    exact ⟨Nat.le_refl _, Nat.le_refl _, by omega⟩
  · exact List.pairwise_singleton ..
  · intro l hl
    simp only [stack_arg, regs_of_rpair, List.mem_singleton] at hl
    subst l
    exact ⟨ha, Int.le_refl _⟩

private theorem int_index {i : Nat} {r : Mreg} (h : int_param_regs[i]? = some r) :
    is_float_reg r = false ∧ regno r = i + 3 := by
  obtain ⟨hi,_⟩ := List.getElem?_eq_some_iff.mp h
  change i < 8 at hi
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases this with e|e|e|e|e|e|e|e <;> subst i <;>
    simp [int_param_regs] at h <;> subst r <;> exact ⟨rfl,rfl⟩

private theorem float_index {i : Nat} {r : Mreg} (h : float_param_regs[i]? = some r) :
    is_float_reg r = true ∧ regno r = i + 1 := by
  obtain ⟨hi,_⟩ := List.getElem?_eq_some_iff.mp h
  change i < 8 at hi
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases this with e|e|e|e|e|e|e|e <;> subst i <;>
    simp [float_param_regs] at h <;> subst r <;> exact ⟨rfl,rfl⟩

private theorem float_assigned (s : Cursor) (ty : Typ) : Assigned s (float_arg ty s) := by
  unfold float_arg
  split
  next r hr =>
    obtain ⟨hf, hn⟩ := float_index hr
    constructor
    · simp [advances]
    · exact List.pairwise_singleton ..
    · intro l hl
      simp only [regs_of_rpair, List.mem_singleton] at hl
      subst l
      simp [available, consumed, position, hf, hn]
  next => exact stack_assigned ..

private theorem assigned (c : Config) (s : Cursor) (ty : Typ) :
    Assigned s (loc_argument c ty s) := by
  cases ty <;> simp only [loc_argument]
  all_goals try exact float_assigned ..
  case Tlong =>
    split
    next hi lo hh hl =>
      obtain ⟨hfi, hi'⟩ := int_index hh
      obtain ⟨hfl, lo'⟩ := int_index hl
      constructor
      · simp [advances]; omega
      · have ne : hi ≠ lo := by intro e; rw [e] at hi'; omega
        simp [regs_of_rpair, Loc.diff, ne]
      · intro l h
        simp only [regs_of_rpair, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl|rfl <;>
          simp only [available, consumed, position, hfi, hfl, hi', lo', Bool.false_eq_true,
            ↓reduceIte] <;> constructor <;> omega
    next =>
      have := align_le s.ofs 2 (by decide)
      constructor
      · simp [advances]; omega
      · simp [regs_of_rpair, Loc.diff, slot_typesize]
      · intro l h
        simp only [regs_of_rpair, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl|rfl <;> simp only [available, consumed, slot_typesize] <;>
          constructor <;> omega
  all_goals
    split
    next r hr =>
      obtain ⟨hf, hn⟩ := int_index hr
      constructor
      · simp [advances]
      · exact List.pairwise_singleton ..
      · intro l hl
        simp only [regs_of_rpair, List.mem_singleton] at hl
        subst l
        simp [available, consumed, position, hf, hn]
    next => exact stack_assigned ..

private theorem disjoint_rec (c : Config) (tys : List Typ) (s : Cursor) :
    let ls := regs_of_rpairs (loc_arguments_rec c tys s)
    ls.Pairwise Loc.diff ∧ ∀ l ∈ ls, available s l := by
  induction tys generalizing s with
  | nil => simp [loc_arguments_rec, regs_of_rpairs]
  | cons ty tys ih =>
    have step := assigned c s ty
    obtain ⟨nodup, free⟩ := ih (loc_argument c ty s).2
    simp only [loc_arguments_rec, regs_of_rpairs]
    refine ⟨List.pairwise_append.mpr ⟨step.distinct, nodup, ?_⟩, ?_⟩
    · intro a ha b hb
      exact separated (step.interval a ha).2 (free b hb)
    · intro a ha
      rcases List.mem_append.mp ha with h|h
      · exact (step.interval a h).1
      · exact available_mono step.next a (free a h)

private theorem float_type (c : Config) (s : Cursor) (ty stored : Typ)
    (h : subtype ty stored = true) :
    subtype ty (typ_rpair (Loc.type c) (float_arg stored s).1) = true := by
  unfold float_arg
  split
  next r hr =>
    have hf := (float_index hr).1
    simp only [typ_rpair, Loc.type, mreg_type, hf, Bool.true_or, ↓reduceIte]
    cases ty <;> rfl
  next => exact h

theorem assigned_type (c : Config) (s : Cursor) (ty : Typ) :
    subtype ty (typ_rpair (Loc.type c) (loc_argument c ty s).1) = true := by
  cases ty <;> simp only [loc_argument]
  case Tfloat => exact float_type c s _ _ rfl
  case Tany64 => exact float_type c s _ _ rfl
  case Tsingle => apply float_type; split <;> rfl
  case Tlong => split <;> rfl
  all_goals
    split
    next r hr =>
      simp only [typ_rpair, Loc.type, mreg_type, (int_index hr).1]
      cases Archi.ppc64 c <;> rfl
    next => rfl

end Arguments

/-- Every pair of distinct argument positions is disjoint, even when a
    position is one component of a split long argument. -/
theorem loc_arguments_disjoint (c : Config) (s : Signature) :
    (regs_of_rpairs (loc_arguments c s)).Pairwise Loc.diff :=
  (Arguments.disjoint_rec c (proj_sig_args s) ⟨0,0,0⟩).1

/-- The argument types agree in order with the locations consumed by the
    caller, including Diab's widened single-precision stack slots. -/
theorem loc_arguments_type (c : Config) (s : Signature) :
    ListForall2 (fun ty p => subtype ty (typ_rpair (Loc.type c) p) = true)
      (proj_sig_args s) (loc_arguments c s) := by
  have aux (tys : List Typ) (cur : Cursor) :
      ListForall2 (fun ty p => subtype ty (typ_rpair (Loc.type c) p) = true)
        tys (loc_arguments_rec c tys cur) := by
    induction tys generalizing cur with
    | nil => exact .nil
    | cons ty tys ih => exact .cons (Arguments.assigned_type c cur ty) (ih _)
  exact aux _ ⟨0,0,0⟩

end LCC.PowerPC
