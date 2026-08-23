/-
  LCC — Lean C Compiler
  Port of MenhirLib `Alphabet.v` — typeclass machinery for comparable,
  finite and enumerable types, used to describe the alphabets (terminals,
  nonterminals, symbols, productions, states) of a verified LR(1) parser.

  Conventions:
  - Coq `comparison` (`Eq`/`Lt`/`Gt`) → Lean `Ordering` (`.eq`/`.lt`/`.gt`);
    Coq `CompOpp` → `Ordering.swap`.
  - Coq `positive` (used by `Numbered`) → Lean `Nat`.  Rationale: the
    generated parser must prove `safe_validator … = true` by kernel
    reduction (`native_decide` is banned project-wide), and Lean's kernel
    has GMP-accelerated `Nat` comparisons, while a binary `positive`
    would reduce constructor-by-constructor.  `inj_bound` is therefore an
    exclusive `Nat` bound (`inj x < inj_bound`) instead of Coq's
    `(inj x < Pos.succ inj_bound)%positive`.
  - The `StrictOrder` instance `ComparableLtStrictOrder` is rendered as
    two standalone lemmas (`comparableLt_irrefl`, `comparableLt_trans`);
    Lean core has no `StrictOrder` class.
  - The trailing module functors `ComparableM`,
    `OrderedTypeAlt_from_ComparableM` and `OrderedType_from_ComparableM`
    (bridges from `Comparable` to the Coq stdlib's `FSetAVL`/`FMapAVL`
    functors) have no separate Lean counterpart: the kernel-reducible
    AVL sets/maps in `LCC/MenhirLib/FSetAVL.lean` take a `[Comparable α]`
    instance directly.
-/

namespace LCC.MenhirLib

/-! ## Comparable types -/

/-- `Alphabet.Comparable`: a comparable type is equipped with a `compare`
    function that defines an order relation. -/
class Comparable (A : Type) where
  compare : A → A → Ordering
  /-- `Alphabet.compare_antisym`: `CompOpp (compare x y) = compare y x`. -/
  compare_antisym : ∀ x y : A, (compare x y).swap = compare y x
  /-- `Alphabet.compare_trans`. -/
  compare_trans : ∀ (x y z : A) (c : Ordering),
    compare x y = c → compare y z = c → compare x z = c

export Comparable (compare_antisym compare_trans)

/-- Swap is injective on `Ordering` (implicit in Coq's `CompOpp_iff`). -/
theorem Ordering.swap_inj : ∀ {o₁ o₂ : Ordering}, o₁.swap = o₂.swap → o₁ = o₂ := by
  intro o₁ o₂ h
  cases o₁ <;> cases o₂ <;> simp_all [Ordering.swap]

/-- `Alphabet.compare_refl`. -/
theorem compare_refl {A : Type} [Comparable A] (x : A) :
    Comparable.compare x x = Ordering.eq := by
  have h := compare_antisym x x
  cases hc : Comparable.compare x x with
  | eq => rfl
  | lt => rw [hc] at h; exact absurd h (by decide)
  | gt => rw [hc] at h; exact absurd h (by decide)

/-- Comparing against equal-comparing elements gives equal results on the
    left; not stated in Coq's `Alphabet.v` but implicit in its
    `PairComparable` obligation script (via `compare_antisym`/
    `compare_trans` shuffling). -/
theorem compare_eq_l {A : Type} [Comparable A] {x y : A}
    (h : Comparable.compare x y = Ordering.eq) (z : A) :
    Comparable.compare x z = Comparable.compare y z := by
  have hyx : Comparable.compare y x = Ordering.eq := by
    have h' := compare_antisym x y; rw [h] at h'; exact h'.symm
  cases hyz : Comparable.compare y z with
  | eq => exact compare_trans x y z _ h hyz
  | lt =>
    cases hxz : Comparable.compare x z with
    | lt => rfl
    | eq =>
      exfalso
      have hzx : Comparable.compare z x = Ordering.eq := by
        have h' := compare_antisym x z; rw [hxz] at h'; exact h'.symm
      have hzy : Comparable.compare z y = Ordering.eq := compare_trans z x y _ hzx h
      have hyz' : Comparable.compare y z = Ordering.eq := by
        have h' := compare_antisym z y; rw [hzy] at h'; exact h'.symm
      exact absurd (hyz'.symm.trans hyz) (by decide)
    | gt =>
      exfalso
      have hzx : Comparable.compare z x = Ordering.lt := by
        have h' := compare_antisym x z; rw [hxz] at h'; exact h'.symm
      have hyx' : Comparable.compare y x = Ordering.lt := compare_trans y z x _ hyz hzx
      exact absurd (hyx.symm.trans hyx') (by decide)
  | gt =>
    cases hxz : Comparable.compare x z with
    | gt => rfl
    | eq =>
      exfalso
      have hzx : Comparable.compare z x = Ordering.eq := by
        have h' := compare_antisym x z; rw [hxz] at h'; exact h'.symm
      have hzy : Comparable.compare z y = Ordering.eq := compare_trans z x y _ hzx h
      have hyz' : Comparable.compare y z = Ordering.eq := by
        have h' := compare_antisym z y; rw [hzy] at h'; exact h'.symm
      exact absurd (hyz'.symm.trans hyz) (by decide)
    | lt =>
      exfalso
      have hzy : Comparable.compare z y = Ordering.lt := by
        have h' := compare_antisym y z; rw [hyz] at h'; exact h'.symm
      have hxy' : Comparable.compare x y = Ordering.lt := compare_trans x z y _ hxz hzy
      exact absurd (h.symm.trans hxy') (by decide)

/-- Right-hand analogue of `compare_eq_l`. -/
theorem compare_eq_r {A : Type} [Comparable A] {y z : A}
    (h : Comparable.compare y z = Ordering.eq) (x : A) :
    Comparable.compare x y = Comparable.compare x z := by
  have h1 : Comparable.compare y x = Comparable.compare z x := compare_eq_l h x
  have a1 := compare_antisym x y
  have a2 := compare_antisym x z
  exact Ordering.swap_inj (by rw [a1, a2, h1])

/-- The strict order induced by a `Comparable`
    (`Alphabet.comparableLt`). -/
def comparableLt {A : Type} [Comparable A] (x y : A) : Prop :=
  Comparable.compare x y = Ordering.lt

/-- Irreflexivity half of Coq's `ComparableLtStrictOrder`. -/
theorem comparableLt_irrefl {A : Type} [Comparable A] (x : A) :
    ¬ comparableLt x x := by
  intro h; rw [comparableLt, compare_refl] at h; exact Ordering.noConfusion h

/-- Transitivity half of Coq's `ComparableLtStrictOrder`. -/
theorem comparableLt_trans {A : Type} [Comparable A] {x y z : A} :
    comparableLt x y → comparableLt y z → comparableLt x z :=
  fun h1 h2 => compare_trans x y z _ h1 h2

/-! ## `Nat` is comparable (Coq: `natComparable`, over `nat`) -/

/-- The comparison underlying `natComparable`, written with
    kernel-accelerated `Nat` tests (`Nat.decLt`/`Nat.decEq` reduce via
    GMP in the kernel). -/
def natCompare (x y : Nat) : Ordering :=
  if x < y then .lt else if x = y then .eq else .gt

private theorem natCompare_iff {x y : Nat} {c : Ordering} :
    natCompare x y = c ↔
      (x < y ∧ c = .lt) ∨ (x = y ∧ c = .eq) ∨ (y < x ∧ c = .gt) := by
  unfold natCompare
  by_cases h1 : x < y
  · rw [if_pos h1]
    constructor
    · intro h; exact Or.inl ⟨h1, h.symm⟩
    · rintro (⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> first | rfl | omega
  · rw [if_neg h1]
    by_cases h2 : x = y
    · rw [if_pos h2]
      constructor
      · intro h; exact Or.inr (Or.inl ⟨h2, h.symm⟩)
      · rintro (⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩) <;> first | rfl | omega
    · rw [if_neg h2]
      constructor
      · intro h; exact Or.inr (Or.inr ⟨by omega, h.symm⟩)
      · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩) <;> first | rfl | omega

/-- `Alphabet.natComparable`. -/
instance natComparable : Comparable Nat where
  compare := natCompare
  compare_antisym x y := by
    unfold natCompare
    by_cases h1 : x < y
    · rw [if_pos h1, if_neg (by omega : ¬ y < x), if_neg (by omega : ¬ y = x)]; rfl
    · by_cases h2 : x = y
      · subst h2; rw [if_neg h1, if_pos rfl]; rfl
      · rw [if_neg h1, if_neg h2, if_pos (by omega : y < x)]; rfl
  compare_trans x y z c h1 h2 := by
    rw [natCompare_iff] at h1 h2 ⊢
    rcases h1 with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;>
      rcases h2 with ⟨h2, hc⟩ | ⟨h2, hc⟩ | ⟨h2, hc⟩ <;>
        first
        | exact absurd hc (by decide)
        | exact Or.inl ⟨by omega, rfl⟩
        | exact Or.inr (Or.inl ⟨by omega, rfl⟩)
        | exact Or.inr (Or.inr ⟨by omega, rfl⟩)

/-! ## Pairs of comparables (Coq: `PairComparable`) -/

/-- The lexicographic comparison underlying `PairComparable`. -/
def pairCompare {A B : Type} [Comparable A] [Comparable B]
    (x y : A × B) : Ordering :=
  match Comparable.compare x.1 y.1 with
  | .eq => Comparable.compare x.2 y.2
  | .lt => .lt
  | .gt => .gt

/-- `Alphabet.PairComparable`. -/
instance PairComparable {A B : Type} [Comparable A] [Comparable B] :
    Comparable (A × B) where
  compare := pairCompare
  compare_antisym x y := by
    have h1 := compare_antisym x.1 y.1
    cases hxy : Comparable.compare x.1 y.1 <;> rw [hxy] at h1
    · simp only [pairCompare, hxy, ← h1]; rfl
    · simp only [pairCompare, hxy, ← h1]
      exact compare_antisym x.2 y.2
    · simp only [pairCompare, hxy, ← h1]; rfl
  compare_trans x y z c h1 h2 := by
    unfold pairCompare at h1 h2 ⊢
    cases hxy : Comparable.compare x.1 y.1 <;> simp only [hxy] at h1 <;>
      cases hyz : Comparable.compare y.1 z.1 <;> simp only [hyz] at h2
    -- xy = lt
    · have hxz := compare_trans x.1 y.1 z.1 _ hxy hyz
      simp only [hxz]; exact h1
    · have hxz : Comparable.compare x.1 z.1 = .lt := by
        rw [← compare_eq_r hyz x.1]; exact hxy
      simp only [hxz]; exact h1
    · rw [← h1] at h2; exact absurd h2 (by decide)
    -- xy = eq
    · have hxz : Comparable.compare x.1 z.1 = .lt := by
        rw [compare_eq_l hxy z.1]; exact hyz
      simp only [hxz]; exact h2
    · have hxz : Comparable.compare x.1 z.1 = .eq := by
        rw [compare_eq_l hxy z.1]; exact hyz
      simp only [hxz]; exact compare_trans x.2 y.2 z.2 _ h1 h2
    · have hxz : Comparable.compare x.1 z.1 = .gt := by
        rw [compare_eq_l hxy z.1]; exact hyz
      simp only [hxz]; exact h2
    -- xy = gt
    · rw [← h1] at h2; exact absurd h2 (by decide)
    · have hxz : Comparable.compare x.1 z.1 = .gt := by
        rw [← compare_eq_r hyz x.1]; exact hxy
      simp only [hxz]; exact h1
    · have hxz := compare_trans x.1 y.1 z.1 _ hxy hyz
      simp only [hxz]; exact h1

/-! ## Comparables with Leibniz equality -/

/-- `Alphabet.ComparableLeibnizEq`: special case of comparable, where the
    equality decided by `compare` is Leibniz equality. -/
class ComparableLeibnizEq (A : Type) [Comparable A] : Prop where
  compare_eq : ∀ x y : A, Comparable.compare x y = Ordering.eq → x = y

export ComparableLeibnizEq (compare_eq)

/-- `Alphabet.compare_eqb`: boolean equality for a `Comparable`. -/
def compare_eqb {A : Type} [Comparable A] (x y : A) : Bool :=
  match Comparable.compare x y with
  | .eq => true
  | _ => false

/-- `Alphabet.compare_eqb_iff`. -/
theorem compare_eqb_iff {A : Type} [Comparable A] [ComparableLeibnizEq A]
    {x y : A} : compare_eqb x y = true ↔ x = y := by
  constructor
  · intro h
    unfold compare_eqb at h
    cases hc : Comparable.compare x y <;> rw [hc] at h <;>
      first
      | exact Bool.noConfusion h
      | exact compare_eq x y hc
  · rintro rfl
    unfold compare_eqb
    rw [compare_refl]

/-- Convenient corollary: `compare_eqb x x = true`. -/
theorem compare_eqb_refl {A : Type} [Comparable A] (x : A) :
    compare_eqb x x = true := by
  unfold compare_eqb; rw [compare_refl]

/-- `Alphabet.NComparableLeibnizEq` (for `Nat`). -/
instance NComparableLeibnizEq : ComparableLeibnizEq Nat where
  compare_eq x y h := by
    have h' : natCompare x y = .eq := h
    rw [natCompare_iff] at h'
    rcases h' with ⟨_, h'⟩ | ⟨h', _⟩ | ⟨_, h'⟩ <;>
      first | exact h' | exact absurd h' (by decide)

/-- `Alphabet.PairComparableLeibnizEq`. -/
instance PairComparableLeibnizEq {A B : Type} [Comparable A] [Comparable B]
    [ComparableLeibnizEq A] [ComparableLeibnizEq B] :
    ComparableLeibnizEq (A × B) where
  compare_eq x y h := by
    have h' : pairCompare x y = .eq := h
    unfold pairCompare at h'
    cases hxy : Comparable.compare x.1 y.1 <;> simp only [hxy] at h'
    · exact absurd h' (by decide)
    · exact Prod.ext (compare_eq _ _ hxy) (compare_eq _ _ h')
    · exact absurd h' (by decide)

/-! ## Finite types -/

/-- `Alphabet.Finite`: a type with a list of all its elements. -/
class Finite (A : Type) where
  all_list : List A
  all_list_forall : ∀ x : A, x ∈ all_list

export Finite (all_list all_list_forall)

/-! ## Alphabets -/

/-- `Alphabet.Alphabet`: an alphabet is both `ComparableLeibnizEq` and
    `Finite`.  The three fields are registered as instances, mirroring
    Coq's `Existing Instance` declarations. -/
class Alphabet (A : Type) where
  AlphabetComparable : Comparable A
  AlphabetComparableLeibnizEq : @ComparableLeibnizEq A AlphabetComparable
  AlphabetFinite : Finite A

attribute [reducible] Alphabet.AlphabetComparable
attribute [reducible] Alphabet.AlphabetFinite
attribute [instance] Alphabet.AlphabetComparable
attribute [instance] Alphabet.AlphabetComparableLeibnizEq
attribute [instance] Alphabet.AlphabetFinite

/-! ## Numbered types -/

/-- `Alphabet.Numbered`: a convenient way to build `Alphabet` instances
    with good computational complexity, via an injection into `Nat`
    (Coq: into `positive`; see the header note on this deviation).
    `inj_bound_spec` uses an exclusive bound, so `surj` must enumerate
    the type on `0, 1, …, inj_bound - 1`. -/
class Numbered (A : Type) where
  inj : A → Nat
  surj : Nat → A
  surj_inj_compat : ∀ x : A, surj (inj x) = x
  inj_bound : Nat
  inj_bound_spec : ∀ x : A, inj x < inj_bound

/-- The comparison underlying `NumberedAlphabet`. -/
def numberedCompare {A : Type} [Numbered A] (x y : A) : Ordering :=
  natCompare (Numbered.inj x) (Numbered.inj y)

/-- `Alphabet.NumberedAlphabet`. -/
instance NumberedAlphabet {A : Type} [N : Numbered A] : Alphabet A :=
  let C : Comparable A :=
    { compare := numberedCompare
      compare_antisym := fun x y =>
        compare_antisym (Numbered.inj x) (Numbered.inj y)
      compare_trans := fun x y z c h1 h2 =>
        compare_trans (Numbered.inj x) (Numbered.inj y) (Numbered.inj z) c h1 h2 }
  { AlphabetComparable := C
    AlphabetComparableLeibnizEq :=
      @ComparableLeibnizEq.mk A C fun x y h => by
        have hinj : Numbered.inj x = Numbered.inj y :=
          compare_eq (Numbered.inj x) (Numbered.inj y) h
        have hx := Numbered.surj_inj_compat (A := A) x
        have hy := Numbered.surj_inj_compat (A := A) y
        rw [← hx, ← hy, hinj]
    AlphabetFinite :=
      { all_list := (List.range N.inj_bound).map Numbered.surj
        all_list_forall := fun x =>
          List.mem_map.mpr
            ⟨Numbered.inj x,
             List.mem_range.mpr (Numbered.inj_bound_spec x),
             Numbered.surj_inj_compat x⟩ } }

end LCC.MenhirLib
