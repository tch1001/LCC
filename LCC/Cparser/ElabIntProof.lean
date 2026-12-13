/-
  Direct refinement of Elab's executable integer scanner. For independent
  digit semantics, including both cases of hex letters, prove the scanner
  gets the right signed 64-bit representation of any fitting magnitude.
-/
import LCC.Cparser.Elab
import LCC.Cparser.ElabExprProof

namespace LCC.Cparser.ElabProof

def Radix (b : Nat) : Prop := b = 8 ∨ b = 10 ∨ b = 16

private def limit (base : Nat) : Nat :=
  match base with
  | 8 => 2305843009213693951
  | 10 => 1844674407370955161
  | _ => 1152921504606846975

/-- The step below is definitionally the loop body in Elab.parse_int.
    Having it named allows induction over the list of digits. -/
private def scannerStep (base : Nat) (c : Char) (v : Nat) :
    Except Elab.ParseIntError (ForInStep Nat) := do
  let d ← if '0' ≤ c && c ≤ '9' then pure (c.toNat - 48)
    else if 'A' ≤ c && c ≤ 'F' then pure (c.toNat - 55)
    else throw .Bad_digit
  if d ≥ base then throw .Bad_digit
  if v > limit base then throw .Overflow
  if base == 10 && v == limit base && d > 5 then throw .Overflow
  return .yield (v * base + d)

private theorem parse_loop (b : Nat) (s : String) :
    Elab.parse_int b s = (do
      let n ← forIn s.toList 0 (scannerStep b)
      return Elab.signed64 (Int.ofNat n)) := by
  rfl

private theorem digit_upper {c : Char} {d : Nat} (h : digit c = some d) :
    ('0' ≤ c.toUpper ∧ c.toUpper ≤ '9' ∧ d = c.toUpper.toNat - 48) ∨
    ('A' ≤ c.toUpper ∧ c.toUpper ≤ 'F' ∧ d = c.toUpper.toNat - 55) := by
  unfold digit at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  split at h
  · rename_i hc
    have hup : c.toUpper = c := by
      unfold Char.toUpper
      split
      · rename_i e
        change 97 ≤ c.val.toNat ∧ c.val.toNat ≤ 122 at e
        change 48 ≤ c.val.toNat ∧ c.val.toNat ≤ 57 at hc
        omega
      · rfl
    rw [hup]
    exact .inl ⟨hc.1, hc.2, (Option.some.inj h).symm⟩
  split at h
  · rename_i hc
    change 97 ≤ c.val.toNat ∧ c.val.toNat ≤ 102 at hc
    have hu : c.toUpper.toNat = c.toNat - 32 := by
      unfold Char.toUpper
      split
      · change (c.val + 4294967264).toNat = c.val.toNat - 32
        rw [UInt32.toNat_add, show (4294967264 : UInt32).toNat = 4294967264 from rfl]
        omega
      · rename_i e
        change ¬(97 ≤ c.val.toNat ∧ c.val.toNat ≤ 122) at e
        omega
    right
    change 65 ≤ c.toUpper.toNat ∧ c.toUpper.toNat ≤ 70 ∧ _
    change 97 ≤ c.toNat ∧ c.toNat ≤ 102 at hc
    have hd : 10 + c.toNat - 97 = d := Option.some.inj h
    omega
  split at h
  · rename_i hc
    have hup : c.toUpper = c := by
      unfold Char.toUpper
      split
      · rename_i e
        change 97 ≤ c.val.toNat ∧ c.val.toNat ≤ 122 at e
        change 65 ≤ c.val.toNat ∧ c.val.toNat ≤ 70 at hc
        omega
      · rfl
    rw [hup]
    have hd : 10 + c.toNat - 65 = d := Option.some.inj h
    exact .inr ⟨hc.1, hc.2, by omega⟩
  contradiction

theorem digits_ge {b v cs n} (base : Radix b) (h : digits b v cs = some n) : v ≤ n := by
  induction cs generalizing v with
  | nil => simp [digits] at h; omega
  | cons c cs ih =>
      simp [digits, Option.bind_eq_some_iff, guard] at h
      obtain ⟨d, _, _, h⟩ := h
      have step := ih h
      rcases base with rfl | rfl | rfl <;> omega

private theorem scannerStep_ok {b c v d} (base : Radix b) (hd : digit c = some d)
    (small : d < b) (bound : v * b + d < 2^64) :
    scannerStep b c.toUpper v = .ok (.yield (v * b + d)) := by
  have h₁ : ¬ v > limit b := by
    rcases base with rfl | rfl | rfl <;> simp [limit] <;> omega
  have h₂ : ¬(b = 10 ∧ v = limit b ∧ d > 5) := by
    rintro ⟨rfl, rfl, h⟩
    simp [limit] at bound
    omega
  rcases digit_upper hd with ⟨hc, hc', rfl⟩ | ⟨hc, hc', rfl⟩
  · simp [scannerStep, hc, hc', Nat.not_le.mpr small, h₁, and_assoc, h₂]
    rfl
  · have h0 : ¬ c.toUpper ≤ '9' := by
      change 65 ≤ c.toUpper.toNat at hc
      change ¬ c.toUpper.toNat ≤ 57
      omega
    simp [scannerStep, h0, hc, hc', Nat.not_le.mpr small, h₁, and_assoc, h₂]
    rfl

private theorem loop_ok {b v cs n} (base : Radix b) (h : digits b v cs = some n)
    (bound : n < 2^64) :
    forIn (cs.map Char.toUpper) v (scannerStep b) = .ok n := by
  induction cs generalizing v with
  | nil => simp [digits] at h; subst v; rfl
  | cons c cs ih =>
      simp [digits, Option.bind_eq_some_iff, guard] at h
      obtain ⟨d, hd, small, h⟩ := h
      rw [List.map_cons, List.forIn_cons, scannerStep_ok base hd small
        (Nat.lt_of_le_of_lt (digits_ge base h) bound)]
      exact ih h

theorem parse_int_correct {b s cs n} (base : Radix b) (spelling : s.toList = cs.map Char.toUpper)
    (h : digits b 0 cs = some n) (bound : n < 2^64) :
    Elab.parse_int b s = .ok (Elab.signed64 (Int.ofNat n)) := by
  rw [parse_loop, spelling, loop_ok base h bound]
  rfl

private def Allowed (cs : List Char) : Prop :=
  ∀ c ∈ cs, c ≠ 'U' ∧ c ≠ 'L'

private theorem digits_upper {b v cs n} (h : digits b v cs = some n) :
    Allowed (cs.map Char.toUpper) ∧ 'X' ∉ cs.map Char.toUpper := by
  induction cs generalizing v with
  | nil => simp [Allowed]
  | cons c cs ih =>
      simp [digits, Option.bind_eq_some_iff, guard] at h
      obtain ⟨d, hd, _, h⟩ := h
      have hc : c.toUpper ≠ 'U' ∧ c.toUpper ≠ 'L' ∧ c.toUpper ≠ 'X' := by
        simp only [Ne, ← Char.toNat_inj]
        change c.toUpper.toNat ≠ 85 ∧ c.toUpper.toNat ≠ 76 ∧ c.toUpper.toNat ≠ 88
        rcases digit_upper hd with ⟨l, r, _⟩ | ⟨l, r, _⟩
        · change c.toUpper.toNat ≤ 57 at r
          omega
        · change c.toUpper.toNat ≤ 70 at r
          omega
      obtain ⟨ok, absent⟩ := ih h
      rw [List.map_cons]
      exact ⟨by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact ⟨hc.1, hc.2.1⟩
        · exact ok _ hmem,
        fun hx => (List.mem_cons.mp hx).elim (Ne.symm hc.2.2) absent⟩

private theorem no_suffix {s : String} (valid : Allowed s.toList) (pat : String)
    (su : 'U' ∈ pat.toList ∨ 'L' ∈ pat.toList) : Elab.has_suffix s pat = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  change s.toSlice.endsWith pat = true at h
  rw [String.Slice.endsWith_string_iff, String.copy_toSlice] at h
  rcases su with hu | hl
  · exact (valid 'U' (h.subset hu)).1 rfl
  · exact (valid 'L' (h.subset hl)).2 rfl

private def scannerInput (s : String) : String × Nat :=
  if Elab.has_prefix s "0X" then (Elab.chop_first s 2, 16)
  else if Elab.has_prefix s "0" then (Elab.chop_first s 1, 8)
  else (s, 10)

private theorem not_hex {s : String} (noX : 'X' ∉ s.toList) : Elab.has_prefix s "0X" = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  exact noX ((String.startsWith_string_iff.mp h).subset (by decide))

private theorem scan_hex {s : String} {cs : List Char} {n : Nat}
    (spelling : s.toList = '0' :: 'X' :: cs.map Char.toUpper)
    (h : digits 16 0 cs = some n) (bound : n < 2^64) :
    Allowed s.toList ∧ Elab.parse_int (scannerInput s).2 (scannerInput s).1 =
      .ok (Elab.signed64 (Int.ofNat n)) := by
  have hex : Elab.has_prefix s "0X" = true := by
    apply String.startsWith_string_iff.mpr
    rw [spelling]
    exact ⟨_, rfl⟩
  constructor
  · rw [spelling]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc'
    · decide
    rcases List.mem_cons.mp hc' with rfl | hc''
    · decide
    exact (digits_upper h).1 _ hc''
  · simp only [scannerInput, hex, ↓reduceIte]
    apply parse_int_correct (Or.inr (Or.inr rfl)) _ h bound
    simp [Elab.chop_first, String.Slice.toString_eq, spelling]

private theorem scan_octal {s : String} {cs : List Char} {n : Nat}
    (spelling : s.toList = '0' :: cs.map Char.toUpper)
    (h : digits 8 0 ('0' :: cs) = some n) (bound : n < 2^64) :
    Allowed s.toList ∧ Elab.parse_int (scannerInput s).2 (scannerInput s).1 =
      .ok (Elab.signed64 (Int.ofNat n)) := by
  have oct : Elab.has_prefix s "0" = true := by
    apply String.startsWith_string_iff.mpr
    rw [spelling]
    exact ⟨_, rfl⟩
  have valid : Allowed s.toList ∧ 'X' ∉ s.toList := by
    rw [spelling]
    exact digits_upper h
  refine ⟨valid.1, ?_⟩
  simp only [scannerInput, not_hex valid.2, oct, Bool.false_eq_true, ↓reduceIte]
  have h' : digits 8 0 cs = some n := h
  apply parse_int_correct (Or.inl rfl) _ h' bound
  simp [Elab.chop_first, String.Slice.toString_eq, spelling]

private theorem scan_decimal {s : String} {n : Nat}
    (nozero : ∀ rest, s.toList ≠ '0' :: rest)
    (h : digits 10 0 s.toList = some n) (bound : n < 2^64) :
    Allowed s.toUpper.toList ∧ Elab.parse_int (scannerInput s.toUpper).2 (scannerInput s.toUpper).1 =
      .ok (Elab.signed64 (Int.ofNat n)) := by
  have spelling : s.toUpper.toList = s.toList.map Char.toUpper := String.toList_map
  have oct : Elab.has_prefix s.toUpper "0" = false := by
    apply Bool.eq_false_iff.mpr
    intro hp
    have pref := String.startsWith_string_iff.mp hp
    rw [spelling] at pref
    change ['0'] <+: s.toList.map Char.toUpper at pref
    cases he : s.toList with
    | nil => simp [he] at pref
    | cons c cs =>
        rw [he, List.map_cons, List.cons_prefix_cons] at pref
        have eq := pref.1.symm
        have hc : c = '0' := by
          unfold Char.toUpper at eq
          split at eq
          · rename_i e
            change 97 ≤ c.val.toNat ∧ c.val.toNat ≤ 122 at e
            have he' := congrArg Char.toNat eq
            change (c.val + 4294967264).toNat = 48 at he'
            rw [UInt32.toNat_add, show (4294967264 : UInt32).toNat = 4294967264 from rfl] at he'
            omega
          · exact eq
        exact nozero cs (by rw [he, hc])
  have valid : Allowed s.toUpper.toList ∧ 'X' ∉ s.toUpper.toList := by
    rw [spelling]
    exact digits_upper h
  refine ⟨valid.1, ?_⟩
  simp only [scannerInput, not_hex valid.2, oct, Bool.false_eq_true, ↓reduceIte]
  exact parse_int_correct (Or.inr (Or.inl rfl)) spelling h bound

private theorem scan_literal {s z} (h : literal s = some z) :
    Allowed s.toUpper.toList ∧
    Elab.parse_int (scannerInput s.toUpper).2 (scannerInput s.toUpper).1 = .ok z := by
  have ⟨lo, hi⟩ := literal_range h
  have s64 : Elab.signed64 z = z := by
    simp only [Elab.signed64]
    split <;> omega
  unfold literal at h
  split at h
  rename_i b cs he
  simp [guard, Option.bind_eq_some_iff] at h
  obtain ⟨_, n, hd, bound, rfl⟩ := h
  rw [← s64]
  split at he <;> cases he
  · rename_i spell
    exact scan_hex (by rw [String.toUpper, String.toList_map, spell]; rfl) hd (by omega)
  · rename_i spell
    exact scan_hex (by rw [String.toUpper, String.toList_map, spell]; rfl) hd (by omega)
  · rename_i spell _
    exact scan_octal (by rw [String.toUpper, String.toList_map, spell]; rfl) hd (by omega)
  · exact scan_decimal (by assumption) hd (by omega)

/-- For every unsuffixed 32-bit literal admitted by the independent
    specification Elab selects int, returns the decoded value and leaves
    both elaboration and diagnostic states alone. -/
theorem elab_int_constant_correct {s z} (h : literal s = some z) (l : loc) :
    Elab.elab_int_constant l s = pure (z, .IInt) := by
  have ⟨valid, scan⟩ := scan_literal h
  have ⟨lo, hi⟩ := literal_range h
  have repr : Elab.integer_representable z .IInt = true := by
    change (decide (z ≥ 0) && decide (z < 2^31)) = true
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨lo, hi⟩
  simp only [Elab.elab_int_constant,
    no_suffix valid "ULL" (by decide), no_suffix valid "LLU" (by decide),
    no_suffix valid "LL" (by decide), no_suffix valid "UL" (by decide),
    no_suffix valid "LU" (by decide), no_suffix valid "L" (by decide),
    no_suffix valid "U" (by decide), Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  unfold scannerInput at scan
  split at scan <;> simp_all only [↓reduceIte, Bool.false_eq_true]
  all_goals try split at scan <;> simp_all only [↓reduceIte, Bool.false_eq_true]
  all_goals simp [List.find?_cons, repr]

theorem elab_constant_correct {s z} (h : literal s = some z) (l : loc) :
    Elab.elab_constant l (.CONST_INT s) = pure (.CInt z .IInt s) := by
  rw [Elab.elab_constant, elab_int_constant_correct h]
  rfl

end LCC.Cparser.ElabProof
