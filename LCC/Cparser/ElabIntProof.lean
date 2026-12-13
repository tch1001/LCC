/-
  Direct refinement of Elab's executable integer scanner. For independent
  digit semantics, including both cases of hex letters, prove the scanner
  returns the signed 64-bit representation exactly when the value fits,
  and rejects all larger valid digit strings with an overflow error.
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

private def scannerDigit (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - 48)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 55)
  else none

private theorem scannerDigit_upper {c d} (h : digit c = some d) :
    scannerDigit c.toUpper = some d := by
  rcases digit_upper h with ⟨hc, hc', rfl⟩ | ⟨hc, hc', rfl⟩
  · simp [scannerDigit, hc, hc']
  · have h0 : ¬ c.toUpper ≤ '9' := by
      change 65 ≤ c.toUpper.toNat at hc
      change ¬ c.toUpper.toNat ≤ 57
      omega
    simp [scannerDigit, h0, hc, hc']

private theorem scannerDigit_sound {c d} (h : scannerDigit c = some d) :
    digit c = some d := by
  unfold scannerDigit at h
  unfold digit
  split at h
  · rename_i test
    rw [if_pos test]
    exact h
  · rename_i test
    rw [if_neg test]
    split at h
    · rename_i hex
      have h0 : ¬ 'a' ≤ c := by
        have hF := (of_decide_eq_true (Bool.and_eq_true_iff.mp hex).2)
        change c.toNat ≤ 70 at hF
        change ¬ 97 ≤ c.toNat
        omega
      simp [h0, hex]
      have hd := Option.some.inj h
      change 10 + c.toNat - 65 = d
      omega
    · contradiction

private def accumulate (base v d : Nat) : Except Elab.ParseIntError (ForInStep Nat) := do
  if d ≥ base then throw .Bad_digit
  if v > limit base then throw .Overflow
  if base == 10 && v == limit base && d > 5 then throw .Overflow
  return .yield (v * base + d)

private theorem scannerStep_eq (b v : Nat) (c : Char) :
    scannerStep b c v = match scannerDigit c with
      | none => .error .Bad_digit
      | some d => accumulate b v d := by
  by_cases numeric : ('0' ≤ c && c ≤ '9') = true
  · simp only [scannerStep, scannerDigit, numeric, ↓reduceIte]
    rfl
  by_cases hex : ('A' ≤ c && c ≤ 'F') = true
  · simp only [scannerStep, scannerDigit, numeric, hex, ↓reduceIte]
    rfl
  · simp only [scannerStep, scannerDigit, numeric, hex]
    rfl

/-- Elab's two overflow guards implement precisely the unsigned 64-bit
    bound, including the special last digit for base ten. -/
private theorem accumulate_eq {b} (base : Radix b) (v d : Nat) :
    accumulate b v d =
      if d ≥ b then .error .Bad_digit
      else if v * b + d < 2^64 then .ok (.yield (v * b + d)) else .error .Overflow := by
  by_cases bad : d ≥ b
  · simp only [accumulate, bad, ↓reduceIte]
    rfl
  by_cases high : v > limit b
  · have bound : ¬ v * b + d < 2^64 := by
      rcases base with rfl | rfl | rfl <;> simp [limit] at * <;> omega
    simp only [accumulate, bad, high, bound, ↓reduceIte]
    rfl
  by_cases edge : (b == 10 && v == limit b && decide (d > 5)) = true
  · have bound : ¬ v * b + d < 2^64 := by
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at edge
      obtain ⟨⟨rfl, rfl⟩, _⟩ := edge
      simp [limit]
      omega
    simp only [accumulate, bad, high, edge, bound, ↓reduceIte]
    rfl
  · have bound : v * b + d < 2^64 := by
      rcases base with rfl | rfl | rfl <;> simp [limit] at * <;> omega
    simp only [accumulate, bad, high, edge, bound, ↓reduceIte]
    rfl

private theorem loop_exact {b v cs n} (base : Radix b) (h : digits b v cs = some n)
    (bound : v < 2^64) :
    forIn (cs.map Char.toUpper) v (scannerStep b) =
      if n < 2^64 then .ok n else .error .Overflow := by
  induction cs generalizing v with
  | nil =>
      simp [digits] at h
      subst v
      rw [if_pos bound]
      rfl
  | cons c cs ih =>
      simp [digits, Option.bind_eq_some_iff, guard] at h
      obtain ⟨d, hd, small, h⟩ := h
      rw [List.map_cons, List.forIn_cons, scannerStep_eq, scannerDigit_upper hd]
      simp only [accumulate_eq base, Nat.not_le.mpr small, ↓reduceIte]
      by_cases fits : v * b + d < 2^64
      · rw [if_pos fits]
        exact ih h fits
      · have := digits_ge base h
        rw [if_neg fits, if_neg (show ¬n < 2^64 by omega)]
        rfl

/-- Exact success/overflow split on every valid digit sequence in any
    of Elab's three bases. The supplier of the digits normalizes case. -/
theorem parse_int_exact {b s cs n} (base : Radix b) (spelling : s.toList = cs.map Char.toUpper)
    (h : digits b 0 cs = some n) :
    Elab.parse_int b s =
      if n < 2^64 then .ok (Elab.signed64 (Int.ofNat n)) else .error .Overflow := by
  rw [parse_loop, spelling, loop_exact base h (by decide)]
  split <;> rfl

theorem parse_int_correct {b s cs n} (base : Radix b) (spelling : s.toList = cs.map Char.toUpper)
    (h : digits b 0 cs = some n) (bound : n < 2^64) :
    Elab.parse_int b s = .ok (Elab.signed64 (Int.ofNat n)) := by
  rw [parse_int_exact base spelling h, if_pos bound]

private theorem loop_sound {b v cs n} (base : Radix b) (bound : v < 2^64)
    (h : forIn cs v (scannerStep b) = .ok n) :
    digits b v cs = some n ∧ n < 2^64 := by
  induction cs generalizing v with
  | nil =>
      change Except.ok v = _ at h
      cases h
      exact ⟨rfl, bound⟩
  | cons c cs ih =>
      rw [List.forIn_cons, scannerStep_eq] at h
      cases hd : scannerDigit c with
      | none => rw [hd] at h; contradiction
      | some d =>
          rw [hd] at h
          simp only [accumulate_eq base] at h
          split at h
          · contradiction
          rename_i small
          split at h
          · rename_i fits
            have ⟨val, hn⟩ := ih fits h
            exact ⟨by simp [digits, scannerDigit_sound hd, guard, Nat.lt_of_not_ge small, val], hn⟩
          · contradiction

/-- Conversely, even on untrusted strings without any digit or case
    premise, every successful scanner result has a fitting witness. -/
theorem parse_int_sound {b s z} (base : Radix b) (h : Elab.parse_int b s = .ok z) :
    ∃ n, digits b 0 s.toList = some n ∧ n < 2^64 ∧ z = Elab.signed64 (Int.ofNat n) := by
  rw [parse_loop] at h
  cases eq : forIn s.toList 0 (scannerStep b) with
  | error => rw [eq] at h; contradiction
  | ok n =>
      rw [eq] at h
      have ⟨ds, fits⟩ := loop_sound base (by decide) eq
      exact ⟨n, ds, fits, (Except.ok.inj h).symm⟩

/-- Complete characterization on case-normalized input, including
    malformed digit sequences and magnitudes that do not fit. -/
theorem parse_int_iff {b s z} (base : Radix b) (upper : s.toUpper = s) :
    Elab.parse_int b s = .ok z ↔
      ∃ n, digits b 0 s.toList = some n ∧ n < 2^64 ∧ z = Elab.signed64 (Int.ofNat n) := by
  constructor
  · exact parse_int_sound base
  · rintro ⟨n, hd, bound, rfl⟩
    apply parse_int_correct base _ hd bound
    simpa [String.toUpper] using (congrArg String.toList upper).symm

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
