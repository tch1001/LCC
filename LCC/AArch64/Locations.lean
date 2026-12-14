/- AArch64 location disjointness and overlapping slot updates.
   Adapted from LCC.Backend.Locations and CompCert backend/Locations.v. -/
import LCC.AArch64.ConventionsProof
import LCC.Common.Values

namespace LCC.AArch64

abbrev mreg := Mreg
abbrev slot := Slot
abbrev loc := Loc

theorem slot_typesize_pos (ty : Typ) : 0 < slot_typesize ty := by
  cases ty <;> decide

theorem typealign_pos (ty : Typ) : 0 < typealign ty := slot_typesize_pos ty

theorem typealign_typesize (ty : Typ) : typealign ty ∣ slot_typesize ty := by
  cases ty <;> decide

namespace Loc

/-- `Locations.Loc.eq`. -/
def eq (p q : loc) : Decidable (p = q) := inferInstance

/-- `Locations.Loc.diff_dec`. -/
def diff_dec : (l₁ l₂ : loc) → Decidable (diff l₁ l₂)
  | .R r₁, .R r₂ => inferInstanceAs (Decidable (r₁ ≠ r₂))
  | .R _, .S _ _ _ => isTrue trivial
  | .S _ _ _, .R _ => isTrue trivial
  | .S s₁ d₁ t₁, .S s₂ d₂ t₂ =>
      inferInstanceAs (Decidable
        (s₁ ≠ s₂ ∨ d₁ + slot_typesize t₁ ≤ d₂ ∨
          d₂ + slot_typesize t₂ ≤ d₁))

instance diffDecidable (l₁ l₂ : loc) : Decidable (diff l₁ l₂) :=
  diff_dec l₁ l₂

/-- `Locations.Loc.same_not_diff`. -/
theorem same_not_diff (l : loc) : ¬ diff l l := by
  cases l with
  | R r => simp [diff]
  | S sl pos ty =>
      intro h
      rcases h with hne | hle | hle
      · exact hne rfl
      · have hp := slot_typesize_pos ty
        omega
      · have hp := slot_typesize_pos ty
        omega

/-- `Locations.Loc.diff_not_eq`. -/
theorem diff_not_eq {l₁ l₂ : loc} (h : diff l₁ l₂) : l₁ ≠ l₂ := by
  intro e
  subst l₂
  exact same_not_diff l₁ h

/-- `Locations.Loc.diff_sym`. -/
theorem diff_sym {l₁ l₂ : loc} (h : diff l₁ l₂) : diff l₂ l₁ := by
  cases l₁ with
  | R r₁ =>
      cases l₂ with
      | R r₂ => exact fun e => h e.symm
      | S _ _ _ => trivial
  | S s₁ d₁ t₁ =>
      cases l₂ with
      | R _ => trivial
      | S s₂ d₂ t₂ =>
          rcases h with hne | hle | hle
          · exact Or.inl fun e => hne e.symm
          · exact Or.inr (Or.inr hle)
          · exact Or.inr (Or.inl hle)

/-- `Locations.Loc.notin`. -/
def notin (l : loc) : List loc → Prop
  | [] => True
  | l₁ :: ls => diff l l₁ ∧ notin l ls

/-- `Locations.Loc.notin_dec`. -/
def notin_dec (l : loc) : (ll : List loc) → Decidable (notin l ll)
  | [] => isTrue trivial
  | a :: ll =>
      match diff_dec l a, notin_dec l ll with
      | isTrue ha, isTrue ht => isTrue ⟨ha, ht⟩
      | isFalse ha, _ => isFalse fun h => ha h.1
      | _, isFalse ht => isFalse fun h => ht h.2

instance notinDecidable (l : loc) (ll : List loc) : Decidable (notin l ll) :=
  notin_dec l ll

/-- `Locations.Loc.notin_iff`. -/
theorem notin_iff (l : loc) (ll : List loc) :
    notin l ll ↔ ∀ l' ∈ ll, diff l l' := by
  induction ll with
  | nil => simp [notin]
  | cons a ll ih =>
      simp only [notin, ih, List.mem_cons]
      constructor
      · rintro ⟨ha, ht⟩ l' (rfl | hmem)
        · exact ha
        · exact ht l' hmem
      · intro h
        exact ⟨h a (Or.inl rfl), fun l' hmem => h l' (Or.inr hmem)⟩

/-- `Locations.Loc.notin_not_in`. -/
theorem notin_not_in {l : loc} {ll : List loc} (h : notin l ll) : l ∉ ll := by
  intro hmem
  exact same_not_diff l ((notin_iff l ll).mp h l hmem)

/-- `Locations.Loc.disjoint`. -/
def disjoint (l₁ l₂ : List loc) : Prop :=
  ∀ x₁ ∈ l₁, ∀ x₂ ∈ l₂, diff x₁ x₂

/-- `Locations.Loc.disjoint_cons_left`. -/
theorem disjoint_cons_left {a : loc} {l₁ l₂ : List loc}
    (h : disjoint (a :: l₁) l₂) : disjoint l₁ l₂ := by
  intro x₁ hx₁ x₂ hx₂
  exact h x₁ (List.mem_cons_of_mem a hx₁) x₂ hx₂

/-- `Locations.Loc.disjoint_cons_right`. -/
theorem disjoint_cons_right {a : loc} {l₁ l₂ : List loc}
    (h : disjoint l₁ (a :: l₂)) : disjoint l₁ l₂ := by
  intro x₁ hx₁ x₂ hx₂
  exact h x₁ hx₁ x₂ (List.mem_cons_of_mem a hx₂)

/-- `Locations.Loc.disjoint_sym`. -/
theorem disjoint_sym {l₁ l₂ : List loc} (h : disjoint l₁ l₂) :
    disjoint l₂ l₁ := by
  intro x₂ hx₂ x₁ hx₁
  exact diff_sym (h x₁ hx₁ x₂ hx₂)

/-- `Locations.Loc.in_notin_diff`. -/
theorem in_notin_diff {l₁ l₂ : loc} {ll : List loc}
    (hn : notin l₁ ll) (hm : l₂ ∈ ll) : diff l₁ l₂ :=
  (notin_iff l₁ ll).mp hn l₂ hm

/-- `Locations.Loc.notin_disjoint`. -/
theorem notin_disjoint {l₁ l₂ : List loc}
    (h : ∀ x ∈ l₁, notin x l₂) : disjoint l₁ l₂ := by
  intro x₁ hx₁ x₂ hx₂
  exact (notin_iff x₁ l₂).mp (h x₁ hx₁) x₂ hx₂

/-- `Locations.Loc.disjoint_notin`. -/
theorem disjoint_notin {l₁ l₂ : List loc} {x : loc}
    (h : disjoint l₁ l₂) (hx : x ∈ l₁) : notin x l₂ :=
  (notin_iff x l₂).mpr fun y hy => h x hx y hy

/-- `Locations.Loc.norepet`: pairwise disjointness within a location list. -/
inductive norepet : List loc → Prop where
  | norepet_nil : norepet []
  | norepet_cons (hd : loc) (tl : List loc) :
      notin hd tl → norepet tl → norepet (hd :: tl)

/-- `Locations.Loc.norepet_dec`. -/
def norepet_dec : (ll : List loc) → Decidable (norepet ll)
  | [] => isTrue .norepet_nil
  | a :: ll =>
      match notin_dec a ll, norepet_dec ll with
      | isTrue hn, isTrue ht => isTrue (.norepet_cons a ll hn ht)
      | isFalse hn, _ => isFalse fun h => by cases h; contradiction
      | _, isFalse ht => isFalse fun h => by cases h; contradiction

instance norepetDecidable (ll : List loc) : Decidable (norepet ll) :=
  norepet_dec ll

/-- `Locations.Loc.no_overlap`. -/
def no_overlap (l₁ l₂ : List loc) : Prop :=
  ∀ r ∈ l₁, ∀ s ∈ l₂, r = s ∨ diff r s

end Loc

/-! ## Location maps -/

namespace Locmap

/-- `Locations.Locmap.t`. -/
abbrev t := loc → Val

/-- `Locations.Locmap.init`. -/
def init (x : Val) : t := fun _ => x

/-- `Locations.Locmap.get`. -/
def get (l : loc) (m : t) : Val := m l

/-- `Locations.Locmap.set`, including overlap invalidation and stack-slot
    normalization. -/
def set (l : loc) (v : Val) (m : t) : t := fun p =>
  if l = p then
    match l with
    | .R _ => v
    | .S _ _ ty => Val.load_result (chunk_of_type ty) v
  else if Loc.diff l p then m p else Vundef

/-- `Locations.Locmap.gss`. -/
@[simp] theorem gss (l : loc) (v : Val) (m : t) :
    set l v m l =
      match l with
      | .R _ => v
      | .S _ _ ty => Val.load_result (chunk_of_type ty) v := by
  simp [set]

/-- `Locations.Locmap.gss_reg`. -/
@[simp] theorem gss_reg (r : mreg) (v : Val) (m : t) :
    set (.R r) v m (.R r) = v := by simp [set]

/-- `Locations.Locmap.gss_typed`. -/
theorem gss_typed (l : loc) (v : Val) (m : t)
    (h : Val.has_type v (Loc.type l)) : set l v m l = v := by
  rw [gss]
  cases l with
  | R _ => rfl
  | S _ _ ty => exact Val.load_result_same v ty h

/-- `Locations.Locmap.gso`. -/
theorem gso {l p : loc} (v : Val) (m : t) (h : Loc.diff l p) :
    set l v m p = m p := by
  simp [set, Loc.diff_not_eq h, h]

/-- `Locations.Locmap.undef`. -/
def undef : List loc → t → t
  | [], m => m
  | l :: ll, m => undef ll (set l Vundef m)

/-- `Locations.Locmap.guo`. -/
theorem guo (ll : List loc) (l : loc) (m : t) (h : Loc.notin l ll) :
    undef ll m l = m l := by
  induction ll generalizing m with
  | nil => rfl
  | cons a ll ih =>
      exact (ih (set a Vundef m) h.2).trans
        (gso Vundef m (Loc.diff_sym h.1))

private theorem set_preserves_undef (a l : loc) (m : t)
    (h : m l = Vundef) : set a Vundef m l = Vundef := by
  unfold set
  by_cases e : a = l
  · subst a
    simp only [ite_true]
    cases l with
    | R _ => rfl
    | S _ _ ty => cases ty <;> rfl
  · rw [if_neg e]
    by_cases d : Loc.diff a l
    · simp [d, h]
    · simp [d]

private theorem undef_preserves (ll : List loc) (l : loc) (m : t)
    (h : m l = Vundef) : undef ll m l = Vundef := by
  induction ll generalizing m with
  | nil => exact h
  | cons a ll ih => exact ih (set a Vundef m) (set_preserves_undef a l m h)

/-- `Locations.Locmap.gus`. -/
theorem gus (ll : List loc) (l : loc) (m : t) (h : l ∈ ll) :
    undef ll m l = Vundef := by
  induction ll generalizing m with
  | nil => cases h
  | cons a ll ih =>
      rcases List.mem_cons.mp h with rfl | hmem
      · change undef ll (set l Vundef m) l = Vundef
        apply undef_preserves
        rw [gss]
        cases l with
        | R _ => rfl
        | S _ _ ty => cases ty <;> rfl
      · exact ih (set a Vundef m) hmem

/-- `Locations.Locmap.getpair`. -/
def getpair (p : Rpair loc) (m : t) : Val :=
  match p with
  | .One l => m l
  | .Twolong l₁ l₂ => Val.longofwords (m l₁) (m l₂)

/-- `Locations.Locmap.setpair`. -/
def setpair (p : Rpair mreg) (v : Val) (m : t) : t :=
  match p with
  | .One r => set (.R r) v m
  | .Twolong hi lo => set (.R lo) (Val.loword v) (set (.R hi) (Val.hiword v) m)

/-- `Locations.Locmap.getpair_exten`. -/
theorem getpair_exten (p : Rpair loc) (ls₁ ls₂ : t)
    (h : ∀ l ∈ regs_of_rpair p, ls₂ l = ls₁ l) :
    getpair p ls₂ = getpair p ls₁ := by
  cases p with
  | One l => exact h l (by simp [regs_of_rpair])
  | Twolong hi lo =>
      simp only [getpair]
      rw [h hi (by simp [regs_of_rpair]), h lo (by simp [regs_of_rpair])]

/-- `Locations.Locmap.gpo`. -/
theorem gpo (p : Rpair mreg) (v : Val) (m : t) (l : loc)
    (h : forall_rpair (fun r => Loc.diff l (.R r)) p) :
    setpair p v m l = m l := by
  cases p with
  | One r => exact gso v m (Loc.diff_sym h)
  | Twolong hi lo =>
      rcases h with ⟨hhi, hlo⟩
      rw [setpair, gso (Val.loword v) _ (Loc.diff_sym hlo),
        gso (Val.hiword v) m (Loc.diff_sym hhi)]

/-- `Locations.Locmap.setres`. -/
def setres : BuiltinRes mreg → Val → t → t
  | .BR r, v, m => set (.R r) v m
  | .BR_none, _, m => m
  | .BR_splitlong hi lo, v, m =>
      setres lo (Val.loword v) (setres hi (Val.hiword v) m)

end Locmap

end LCC.AArch64
