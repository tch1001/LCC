import LCC.Cparser.Preprocess.Physical

namespace LCC.Cparser.Preprocess

/-- An ordinary character may be copied only when a longer phase-1
    replacement cannot start here. In particular, the second '?' of
    an unsuccessful trigraph can begin the next candidate. -/
def Ordinary (c : Char) (tail : List Char) : Prop :=
  (c = '\r' → ∀ rest, tail ≠ '\n' :: rest) ∧
  (c = '?' → ∀ d rest, tail = '?' :: d :: rest → trigraph d = none)

inductive Normalizes : List Char → List Char → Prop
  | nil : Normalizes [] []
  | crlf : Normalizes xs ys → Normalizes ('\r' :: '\n' :: xs) ('\n' :: ys)
  | tri : trigraph d = some r → Normalizes xs ys →
      Normalizes ('?' :: '?' :: d :: xs) (r :: ys)
  | copy : Ordinary c xs → Normalizes xs ys → Normalizes (c :: xs) (c :: ys)

inductive Splices : List Char → List Char → Prop
  | nil : Splices [] []
  | join : Splices xs ys → Splices ('\\' :: '\n' :: xs) ys
  | copy : (c = '\\' → ∀ rest, xs ≠ '\n' :: rest) → Splices xs ys →
      Splices (c :: xs) (c :: ys)

theorem normalize_correct (xs : List Char) : Normalizes xs (normalize xs) := by
  induction xs using normalize.induct with
  | case1 => exact .nil
  | case2 _ ih => exact .crlf ih
  | case3 _ _ _ h ih => rw [normalize, h]; exact .tri h ih
  | case4 _ _ h ih =>
    rw [normalize, h]
    exact .copy (by simp [Ordinary, h]) ih
  | case5 c cs h₁ h₂ ih =>
    rw [normalize] <;> first | assumption | exact .copy (by simp [Ordinary]; grind) ih

theorem Normalizes.unique (h : Normalizes xs ys) : normalize xs = ys := by
  induction h with
  | nil => rfl
  | crlf _ ih => rw [normalize, ih]
  | tri eq _ ih => rw [normalize, eq, ih]
  | @copy c xs ys ok _ ih =>
    unfold Ordinary at ok
    rw [normalize.eq_def]
    split <;> grind

theorem splice_correct (xs : List Char) : Splices xs (splice xs) := by
  induction xs using splice.induct with
  | case1 => exact .nil
  | case2 _ ih => exact .join ih
  | case3 c cs h ih => rw [splice] <;> first | assumption | exact .copy (by grind) ih

theorem Splices.unique (h : Splices xs ys) : splice xs = ys := by
  induction h with
  | nil => rfl
  | join _ ih => rw [splice, ih]
  | copy _ _ ih => rw [splice] <;> grind

/-- Every character that is left has a line. -/
theorem numbers_length (n : Nat) (cs : List Char) : (numbers n cs).length = (splice cs).length := by
  induction cs using splice.induct generalizing n with
  | case1 => rfl
  | case2 cs ih => rw [numbers, splice, ih]
  | case3 c cs no ih => rw [numbers.eq_3 _ _ _ no, splice.eq_3 _ _ no]; simp [ih]

def Physical (source : String) (out : List Char) : Prop :=
  (∀ c ∈ source.toList, admitted c = true) ∧
  ∃ cs, Normalizes source.toList cs ∧ '\r' ∉ cs ∧ endsLine cs = true ∧ Splices cs out

theorem physical_iff {source : String} {out : List Char} :
    physical source = some out ↔ Physical source out := by
  unfold physical
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true,
    List.contains_iff_mem, ← Bool.not_eq_true]
  constructor
  · split
    · intro h
      cases h
      rename_i valid
      exact ⟨valid.1.1, _, normalize_correct _, valid.1.2, valid.2, splice_correct _⟩
    · simp
  · rintro ⟨ok, cs, norm, cr, ending, joined⟩
    rw [norm.unique, if_pos ⟨⟨ok, cr⟩, ending⟩, joined.unique]

end LCC.Cparser.Preprocess
