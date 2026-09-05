/-
  LCC — Lean C Compiler
  Port of the *real-valued* theorems of CompCert `lib/Floats.v`: everything
  that `LCC/Lib/Floats.lean` (the Mathlib-free kernel file with the
  definitions and the bit-level results) had to leave out because it needs
  the real-number semantics of IEEE arithmetic (`B2R`, `BofZ_*`,
  `ZofB_range_*`, `Bconv_*`, `Bcompare_correct`, `integer_representable_*`).

  Source of truth: /home/degen2/lcc/lib/Floats.v (CompCert a354849).
  Line numbers in the doc comments refer to that file.

  ## What this file relies on

  * `LCC/Lib/Floats.lean` — the definitions (`Float.add`, `Float.cmp`,
    `Float.of_int`, `Float.to_intu`, `Float.from_words`, `Float32'.of_double`, …)
    and the theorems already there (`cmp_*`, `of_to_bits`, `to_of_bits`,
    `cmpOfComparison_*`, `normalized_nan`, `expand_nan_proof`).
  * `LCC/Lib/IEEE754_extra_reals.lean` — `integer_representable_n`/`_n2p`/`_2p`,
    `BofZ_exact`/`BofZ_representable`, `ZofB_correct`, `ZofB_range_pos`,
    `Bconv_BofZ`, `ZofB_range_Bconv`.
  * `LCC/Lib/IEEE754_extra_reals2.lean` — `BofZ_plus`/`BofZ_minus`/`BofZ_mult`,
    `ZofB_range_minus`, `Bmult2_Bplus`, `Bdiv_mult_inverse`,
    `Bcompare_Bconv_widen`.
  * `LCC/Flocq/Reals/BSN.lean` (`B2R`, `B2R_Bsign_inj`), `BSN_Arith.lean`
    (`Bplus_commut`, `Bmult_commut`), `BSN_Compare.lean` (`Bcompare_correct`),
    `BSN_DivSqrt.lean` (transport lemmas).

  ## Round-to-odd (wave 4, closed)

  `LCC/Lib/IEEE754_extra_odd.lean` (`round_odd_flt/fix`, `Zrnd_odd_int'`,
  `BofZ_round_odd`) is imported; the five Floats.v theorems whose Coq proofs
  need it (`Float.of_longu_of_long_2`, `Float32.int_round_odd_plus`,
  `of_long_round_odd`, `of_longu_double_2`, `of_long_double_2`) are proved
  here.  Coq's `Z.land`/`Z.lor` (in `int_round_odd_plus`/`of_long_round_odd`)
  are Mathlib's `Int.land`/`Int.lor` (`Mathlib.Data.Int.Bitwise`; core Lean
  has no bitwise `Int` operations), and their bit-level proofs go through the
  kernel's `int_round_odd_bits` with the bridge `Zbits.Ztestbit = Int.testBit`.

  ## Adaptations

  * `Zpos m` is `((m.toNat : Nat) : Int)`; `IZR n` is `(n : ℝ)`; `Z.ltb n 0`
    is `decide (n < 0)`; Coq `two_p 32` is `(2 : Int) ^ 32`.
  * The `ox…` constants of Floats.v (`ox8000_0000`, `ox7FFF_FFFF`,
    `ox4330_0000`, `ox4530_0000`) are defined here (they do not exist in
    `Floats.lean`), with the same definitions.
  * `from_words_value`/`from_words_value'` go through the kernel's
    `binary_float_of_bits_aux` (Coq's `B2R_FF2B`/`is_finite_FF2B`/`Bsign_FF2B`
    are replaced by the Lean-only `FF2B_eq_finite`, which rewrites the
    dependent `FF2B` application once the decoded `full_float` is known).
  * Coq's `Floats.integer_representable_n` (Floats.v:34) shadows
    `IEEE754_extra.integer_representable_n`; here it is
    `LCC.integer_representable_n` next to `LCC.Flocq.integer_representable_n`
    and every use in this file is qualified.
  * The `cmp_of_comparison_*` family already exists in `Floats.lean` under the
    Lean-style names `cmpOfComparison_*`; CompCert-named aliases are provided
    here for search-and-replace porting.
  * Coq's `Int64.ofwords_add''` (signed value from the two halves) is not in
    `Integers.lean`; a private copy `Float.ofwords_add''` is proved here from
    `I64.ofwords_add'` + `BitVec.toInt_eq_toNat_cond`.
  * `ox8000_0000_signed_unsigned` must not go through `BitVec.toNat_add`
    (`% 2^32` on `Nat`): the kernel then hits "deep recursion" when checking
    the `omega` certificate; the `Int`-level `I32.add_unsigned` +
    `I32.unsigned_repr_eq` route is fine.
-/

import LCC.Lib.Floats
import LCC.Lib.IEEE754_extra_reals
import LCC.Lib.IEEE754_extra_reals2
import LCC.Lib.IEEE754_extra_odd
import Mathlib.Data.Int.Bitwise
import LCC.Flocq.Reals.BSN_Arith
import LCC.Flocq.Reals.BSN_DivSqrt
import LCC.Flocq.Reals.BSN_Compare

namespace LCC

noncomputable section

open Flocq BinaryFloat

/-! ## Small bridges (Lean-only; private copies of `IEEE754_extra_reals.lean`'s) -/

/-- `bpow radix2` of a natural exponent is the cast of the integer power. -/
private theorem bpow2_natCast (k : Nat) :
    bpow radix2 (k : Int) = (((2 : Int) ^ k : Int) : ℝ) := by
  rw [← IZR_Zpower radix2 (by positivity : (0 : Int) ≤ (k : Int)),
    Zpower_of_nonneg _ (by positivity)]
  simp [radix2]

private theorem bpow2_32 : bpow radix2 32 = (((2 : Int) ^ 32 : Int) : ℝ) := by
  exact_mod_cast bpow2_natCast 32

private theorem bpow2_52 : bpow radix2 52 = (((2 : Int) ^ 52 : Int) : ℝ) := by
  exact_mod_cast bpow2_natCast 52

private theorem bpow2_84 : bpow radix2 84 = (((2 : Int) ^ 84 : Int) : ℝ) := by
  exact_mod_cast bpow2_natCast 84

/-- Coq's `compute_this`/`smart_omega` numerals, for `omega`. -/
private theorem two_pow_52 : (2 : Int) ^ 52 = 4503599627370496 := by norm_num
private theorem two_pow_53 : (2 : Int) ^ 53 = 9007199254740992 := by norm_num
private theorem two_pow_32 : (2 : Int) ^ 32 = 4294967296 := by norm_num
private theorem two_pow_84 : (2 : Int) ^ 84 = 19342813113834066795298816 := by norm_num
private theorem two_pow_64_nat : (2 : Nat) ^ 64 = 18446744073709551616 := by decide

/-- `q ||| 1` sets the low bit (Coq's `Z.lor _ 1` in `int_round_odd_shifts`). -/
private theorem lor_one_eq (q : Nat) : q ||| 1 = if q % 2 = 1 then q else q + 1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or]
  cases i with
  | zero => simp only [Nat.testBit_zero]; split_ifs <;> simp <;> omega
  | succ i =>
    rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
    have : (1 : Nat) / 2 = 0 := rfl
    rw [this, Nat.zero_testBit, Bool.or_false]
    split_ifs with h
    · rfl
    · congr 1; omega

/-! ## Top-level lemmas — Floats.v:34–105 -/

/-- Floats.v `integer_representable_n` (Floats.v:34): the binary64 instance
    of `IEEE754_extra.integer_representable_n`. -/
theorem integer_representable_n (n : Int) (h : -(2 : Int) ^ 53 ≤ n ∧ n ≤ 2 ^ 53) :
    integer_representable 53 1024 n :=
  Flocq.integer_representable_n 53 1024 n h

/-- Floats.v `cmp_of_comparison_swap` (Floats.v:61) — alias of
    `cmpOfComparison_swap`. -/
theorem cmp_of_comparison_swap (c : Comparison) (x : Option Ordering) :
    cmpOfComparison (swapComparison c) x = cmpOfComparison c (x.map Ordering.swap) :=
  cmpOfComparison_swap c x

/-- Floats.v `cmp_of_comparison_ne_eq` (Floats.v:69). -/
theorem cmp_of_comparison_ne_eq (x : Option Ordering) :
    cmpOfComparison .Cne x = !(cmpOfComparison .Ceq x) :=
  cmpOfComparison_ne_eq x

/-- Floats.v `cmp_of_comparison_lt_eq_false` (Floats.v:75). -/
theorem cmp_of_comparison_lt_eq_false (x : Option Ordering)
    (h1 : cmpOfComparison .Clt x = true) (h2 : cmpOfComparison .Ceq x = true) : False :=
  cmpOfComparison_lt_eq_false x h1 h2

/-- Floats.v `cmp_of_comparison_le_lt_eq` (Floats.v:81). -/
theorem cmp_of_comparison_le_lt_eq (x : Option Ordering) :
    cmpOfComparison .Cle x = (cmpOfComparison .Clt x || cmpOfComparison .Ceq x) :=
  cmpOfComparison_le_lt_eq x

/-- Floats.v `cmp_of_comparison_gt_eq_false` (Floats.v:87). -/
theorem cmp_of_comparison_gt_eq_false (x : Option Ordering)
    (h1 : cmpOfComparison .Cgt x = true) (h2 : cmpOfComparison .Ceq x = true) : False :=
  cmpOfComparison_gt_eq_false x h1 h2

/-- Floats.v `cmp_of_comparison_ge_gt_eq` (Floats.v:93). -/
theorem cmp_of_comparison_ge_gt_eq (x : Option Ordering) :
    cmpOfComparison .Cge x = (cmpOfComparison .Cgt x || cmpOfComparison .Ceq x) :=
  cmpOfComparison_ge_gt_eq x

/-- Floats.v `cmp_of_comparison_lt_gt_false` (Floats.v:99). -/
theorem cmp_of_comparison_lt_gt_false (x : Option Ordering)
    (h1 : cmpOfComparison .Clt x = true) (h2 : cmpOfComparison .Cgt x = true) : False :=
  cmpOfComparison_lt_gt_false x h1 h2

/-- Floats.v `quiet_nan_64_proof` (Floats.v:127): the normalized 64-bit
    payload is a valid NaN payload (`Floats.lean` inlines this into
    `quiet_nan_64` via `normalized_nan`). -/
theorem quiet_nan_64_proof (p : Pos) : Flocq.nan_pl 53 (quiet_nan_64_payload p) = true :=
  normalized_nan _ 52 (by decide)

/-- Floats.v `quiet_nan_32_proof` (Floats.v:139). -/
theorem quiet_nan_32_proof (p : Pos) : Flocq.nan_pl 24 (quiet_nan_32_payload p) = true :=
  normalized_nan _ 23 (by decide)

/-! ## Decoding a `from_words` encoding (Lean-only helpers) -/

/-- `binary_float_of_bits_aux` on a *normal* encoding (the branch Coq's
    `from_words_value` reaches after `rewrite split_bits_or; simpl`). -/
private theorem binary_float_of_bits_aux_normal (mw ew : Nat) (v : Int) (s : Bool) (m e : Int)
    (hs : split_bits mw ew v = (s, m, e)) (he0 : e ≠ 0) (he1 : e ≠ (2 : Int) ^ ew - 1)
    (hm : 0 < m + (2 : Int) ^ mw) (e' : Int)
    (he' : e' = e + emin (mw + 1) (2 ^ (ew - 1)) - 1) :
    binary_float_of_bits_aux mw ew v =
      .F754_finite s (Pos.ofNat2 (m + (2 : Int) ^ mw).toNat) e' := by
  subst he'
  unfold binary_float_of_bits_aux
  rw [hs]
  simp only [if_neg he0, if_neg he1, if_pos hm]

/-- Rewriting under the dependent `FF2B` once the `full_float` is known
    (Coq gets this from `B2R_FF2B`/`is_finite_FF2B`/`Bsign_FF2B`). -/
private theorem FF2B_eq_finite {prec emax : Nat} (ff : FullFloat) (s : Bool) (m : Pos) (e : Int)
    (hff : ff = .F754_finite s m e) (h : valid_binary prec emax ff = true) :
    ∃ h', FF2B ff h = .B754_finite s m e h' := by
  subst hff
  exact ⟨h, rfl⟩

/-! ## Double-precision floats — Floats.v `Module Float` -/

namespace Float

open Flocq BinaryFloat

/-! ### Commutativity — Floats.v:356–369 -/

/-- Floats.v `Float.add_commut` (Floats.v:356). -/
theorem add_commut (x y : Float) (h : x.is_nan = false ∨ y.is_nan = false) :
    add x y = add y x := by
  unfold add
  apply Bplus_commut
  cases x <;> cases y <;> first | rfl | (simp [is_nan] at h)

/-- Floats.v `Float.mul_commut` (Floats.v:363). -/
theorem mul_commut (x y : Float) (h : x.is_nan = false ∨ y.is_nan = false) :
    mul x y = mul y x := by
  unfold mul
  apply Bmult_commut
  cases x <;> cases y <;> first | rfl | (simp [is_nan] at h)

/-- Floats.v `Float.mul2_add` (Floats.v:372). -/
theorem mul2_add (f : Float) : add f f = mul f (of_int (I32.repr 2)) := by
  unfold add mul of_int
  rw [show I32.signed (I32.repr 2) = 2 by decide]
  apply Bmult2_Bplus
  intro x y hx _
  cases x <;> first | rfl | (simp [is_nan] at hx)

/-- Floats.v `Float.div_mul_inverse` (Floats.v:385). -/
theorem div_mul_inverse (x y z : Float) (h : exact_inverse y = some z) :
    div x y = mul x z := by
  unfold div mul
  refine Bdiv_mult_inverse _ _ _ _ _ _ ?_ h
  intro x y z hx _ _
  cases x <;> first | rfl | (simp [is_nan] at hx)

/-! ### Comparisons — Floats.v:396–437: all seven `cmp_*` theorems are
    already in `LCC/Lib/Floats.lean` (`Float.cmp_swap`, `cmp_ne_eq`,
    `cmp_lt_eq_false`, `cmp_le_lt_eq`, `cmp_gt_eq_false`, `cmp_ge_gt_eq`,
    `cmp_lt_gt_false`), as are `of_to_bits`/`to_of_bits` (Floats.v:442–461). -/

/-! ### Unsigned ↔ signed int conversions — Floats.v:464–601 -/

/-- Floats.v `Float.ox8000_0000 := Int.repr Int.half_modulus` (Floats.v:464). -/
def ox8000_0000 : Int32 := I32.repr I32.half_modulus

/-- Floats.v `Float.ox7FFF_FFFF := Int.repr Int.max_signed` (Floats.v:465). -/
def ox7FFF_FFFF : Int32 := I32.repr I32.max_signed

private theorem unsigned_ox8000_0000 : I32.unsigned ox8000_0000 = 2147483648 := by decide
private theorem signed_ox8000_0000 : I32.signed ox8000_0000 = -2147483648 := by decide

/-- `Int.ltu x y = false` reads `unsigned y ≤ unsigned x` (Coq: `unfold Int.ltu;
    destruct zlt`). -/
private theorem ltu_false (x y : Int32) (h : I32.ltu x y = false) :
    I32.unsigned y ≤ I32.unsigned x := by
  simp only [I32.ltu, BitVec.ult_eq_decide, decide_eq_false_iff_not, not_lt] at h
  simp only [I32.unsigned]
  omega

/-- `signed x = unsigned x - modulus` at or above the half-modulus (the second
    branch of Coq's `Int.signed`). -/
private theorem signed_of_half_le (x : Int32) (h : I32.half_modulus ≤ I32.unsigned x) :
    I32.signed x = I32.unsigned x - I32.modulus := by
  have hx := x.isLt
  simp only [I32.unsigned, I32.signed, I32.half_modulus, I32.modulus,
    BitVec.toInt_eq_toNat_cond] at *
  split <;> omega

/-- Floats.v `Float.of_intu_of_int_1` (Floats.v:467). -/
theorem of_intu_of_int_1 (x : Int32) (h : I32.ltu x ox8000_0000 = true) :
    of_intu x = of_int x := by
  have hlt := I32.ltu_inv x _ h
  rw [unsigned_ox8000_0000] at hlt
  unfold of_intu of_int
  rw [I32.signed_eq_unsigned x (by simp only [I32.max_signed]; omega)]

/-- Floats.v `Float.of_intu_of_int_2` (Floats.v:477). -/
theorem of_intu_of_int_2 (x : Int32) (h : I32.ltu x ox8000_0000 = false) :
    of_intu x = add (of_int (I32.sub x ox8000_0000)) (of_intu ox8000_0000) := by
  have hx := I32.unsigned_range x
  simp only [I32.modulus] at hx
  have hge := ltu_false _ _ h
  rw [unsigned_ox8000_0000] at hge
  have hy := I32.signed_range (I32.sub x ox8000_0000)
  simp only [I32.min_signed, I32.max_signed] at hy
  have Ry : integer_representable 53 1024 (I32.signed (I32.sub x ox8000_0000)) :=
    Flocq.integer_representable_n 53 1024 _
      ⟨by rw [two_pow_53]; omega, by rw [two_pow_53]; omega⟩
  have R8 : integer_representable 53 1024 (I32.unsigned ox8000_0000) := by
    rw [unsigned_ox8000_0000]
    exact integer_representable_2p 53 1024 31 (by norm_num)
  unfold add of_intu of_int
  rw [BofZ_plus _ _ _ Ry R8]
  congr 1
  have hsx := signed_of_half_le x (by simp only [I32.half_modulus]; exact hge)
  simp only [I32.modulus] at hsx
  rw [I32.sub_signed, signed_ox8000_0000, hsx,
    I32.signed_repr _ (by simp only [I32.min_signed]; omega)
      (by simp only [I32.max_signed]; omega), unsigned_ox8000_0000]
  ring

/-- Floats.v `Float.of_intu_of_int_3` (Floats.v:496).  Coq's `bit_solve` case analysis
    (`EITHER`) is replaced by `BitVec.and_twoPow` + `Nat.and_two_pow_sub_one_eq_mod`
    on the unsigned values. -/
theorem of_intu_of_int_3 (x : Int32) :
    of_intu x = sub (of_int (I32.and x ox7FFF_FFFF)) (of_int (I32.and x ox8000_0000)) := by
  have R : ∀ n : Int32, integer_representable 53 1024 (I32.signed n) := fun n => by
    have h := I32.signed_range n
    simp only [I32.min_signed, I32.max_signed] at h
    exact Flocq.integer_representable_n 53 1024 _
      ⟨by rw [two_pow_53]; omega, by rw [two_pow_53]; omega⟩
  unfold sub of_int
  rw [BofZ_minus _ _ _ (R _) (R _)]
  unfold of_intu
  congr 1
  have hx := x.isLt
  have hlo : (I32.and x ox7FFF_FFFF).toNat = x.toNat % 2 ^ 31 := by
    show (x &&& ox7FFF_FFFF).toNat = _
    rw [BitVec.toNat_and, show ox7FFF_FFFF.toNat = 2 ^ 31 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod]
  have hhi : (I32.and x ox8000_0000).toNat = if x.getLsbD 31 then 2 ^ 31 else 0 := by
    show (x &&& ox8000_0000).toNat = _
    rw [show ox8000_0000 = BitVec.twoPow 32 31 by decide, BitVec.and_twoPow]
    split <;> simp [BitVec.toNat_twoPow]
  rw [show x.getLsbD 31 = decide (x.toNat / 2 ^ 31 % 2 = 1) from
    Nat.testBit_eq_decide_div_mod_eq] at hhi
  simp only [I32.unsigned, I32.signed]
  rw [BitVec.toInt_eq_toNat_cond (I32.and x ox7FFF_FFFF),
    BitVec.toInt_eq_toNat_cond (I32.and x ox8000_0000), hlo, hhi]
  have e31 : (2 : Nat) ^ 31 = 2147483648 := by norm_num
  have e32 : (2 : Nat) ^ 32 = 4294967296 := by norm_num
  simp only [e31, e32, decide_eq_true_eq] at *
  split_ifs <;> omega

private theorem cmp_Clt_Bcompare (x y : Float) (h : cmp .Clt x y = true) :
    Bcompare x y = some .lt := by
  unfold cmp compare at h
  revert h
  cases Bcompare x y with
  | none => simp [cmpOfComparison]
  | some o => cases o <;> simp [cmpOfComparison]

/-- Floats.v `Float.to_intu_to_int_1` (Floats.v:536). -/
theorem to_intu_to_int_1 (x : Float) (n : Int32)
    (h1 : cmp .Clt x (of_intu ox8000_0000) = true) (h2 : to_intu x = some n) :
    to_int x = some n := by
  unfold to_intu at h2
  cases hz : ZofB_range x 0 I32.max_unsigned with
  | none => rw [hz] at h2; simp at h2
  | some p =>
    rw [hz] at h2
    have hn : I32.repr p = n := Option.some.inj h2
    obtain ⟨A, B, C⟩ := ZofB_range_inversion x _ _ p hz
    obtain ⟨EQy, FINy, _⟩ := BofZ_exact (prec := 53) (emax := 1024) (I32.unsigned ox8000_0000)
      (by rw [unsigned_ox8000_0000]; norm_num)
    have EQy' : (of_intu ox8000_0000).B2R = ((I32.unsigned ox8000_0000 : Int) : ℝ) := EQy
    have FINy' : (of_intu ox8000_0000).is_finite = true := FINy
    have FINx : x.is_finite = true := by
      rw [ZofB_correct] at C
      split at C
      · assumption
      · simp at C
    have hlt : p < 2147483648 := by
      rcases Int.lt_or_eq_of_le A with hpos | hzero
      · obtain ⟨P, _⟩ := ZofB_range_pos x p C hpos
        have CMP := cmp_Clt_Bcompare _ _ h1
        rw [Bcompare_correct x _ FINx FINy'] at CMP
        have hlt' := Rcompare_Lt_inv (Option.some.inj CMP)
        rw [EQy', unsigned_ox8000_0000] at hlt'
        have : (p : ℝ) < ((2147483648 : Int) : ℝ) := lt_of_le_of_lt P hlt'
        exact_mod_cast this
      · omega
    unfold to_int
    rw [ZofB_range_intro x _ _ p C (by simp only [I32.min_signed]; omega)
      (by simp only [I32.max_signed]; omega), ← hn]
    rfl

/-- Floats.v `Float.to_intu_to_int_2` (Floats.v:566). -/
theorem to_intu_to_int_2 (x : Float) (n : Int32)
    (h1 : cmp .Clt x (of_intu ox8000_0000) = false) (h2 : to_intu x = some n) :
    to_int (sub x (of_intu ox8000_0000)) = some (I32.sub n ox8000_0000) := by
  unfold to_intu at h2
  cases hz : ZofB_range x 0 I32.max_unsigned with
  | none => rw [hz] at h2; simp at h2
  | some p =>
    rw [hz] at h2
    have hn : I32.repr p = n := Option.some.inj h2
    obtain ⟨A, B, C⟩ := ZofB_range_inversion x _ _ p hz
    obtain ⟨EQy, FINy, _⟩ := BofZ_exact (prec := 53) (emax := 1024) (I32.unsigned ox8000_0000)
      (by rw [unsigned_ox8000_0000]; norm_num)
    have EQy' : (of_intu ox8000_0000).B2R = ((I32.unsigned ox8000_0000 : Int) : ℝ) := EQy
    have FINy' : (of_intu ox8000_0000).is_finite = true := FINy
    have FINx : x.is_finite = true := by
      rw [ZofB_correct] at C
      split at C
      · assumption
      · simp at C
    have GE : ((2147483648 : Int) : ℝ) ≤ x.B2R := by
      unfold cmp compare at h1
      rw [Bcompare_correct x _ FINx FINy', EQy', unsigned_ox8000_0000] at h1
      generalize hc : Rcompare x.B2R (((2147483648 : Int)) : ℝ) = o at h1
      cases o with
      | lt => simp [cmpOfComparison] at h1
      | eq => exact (Rcompare_Eq_inv hc).ge
      | gt => exact (Rcompare_Gt_inv hc).le
    have EQ : ZofB_range (sub x (of_intu ox8000_0000)) I32.min_signed I32.max_signed =
        some (p - 2147483648) := by
      unfold sub of_intu
      rw [unsigned_ox8000_0000]
      have hz' : ZofB_range x 0 (2 * 2147483648 - 1) = some p := by
        rw [show (2 * 2147483648 - 1 : Int) = I32.max_unsigned by norm_num [I32.max_unsigned]]
        exact hz
      have := ZofB_range_minus binop_nan .mode_NE x p 2147483648 hz' (by norm_num) GE
      rw [show (-2147483648 : Int) = I32.min_signed by norm_num [I32.min_signed],
        show (2147483648 - 1 : Int) = I32.max_signed by norm_num [I32.max_signed]] at this
      exact this
    unfold to_int
    rw [EQ, Option.map_some, ← hn]
    congr 1
    show BitVec.ofInt 32 (p - 2147483648) = BitVec.ofInt 32 p - BitVec.ofInt 32 2147483648
    rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, ← BitVec.sub_eq_add_neg]

/-! ### `from_words` as an integer conversion — Floats.v:603–683 -/

/-- Floats.v `Float.ox4330_0000 := Int.repr 1127219200` (Floats.v:603). -/
def ox4330_0000 : Int32 := I32.repr 1127219200

private theorem unsigned_ox4330_0000 : I32.unsigned ox4330_0000 = 1127219200 := by decide

/-- Floats.v `Float.split_bits_or` (Floats.v:605). -/
theorem split_bits_or (x : Int32) :
    split_bits 52 11 (I64.unsigned (I64.ofwords ox4330_0000 x)) =
      (false, I32.unsigned x, 1075) := by
  rw [I64.ofwords_add', unsigned_ox4330_0000]
  have hj : (1127219200 : Int) * 2 ^ 32 + I32.unsigned x =
      join_bits 52 11 false (I32.unsigned x) 1075 := by
    simp only [join_bits, Bool.false_eq_true, ↓reduceIte]
    norm_num
  rw [hj]
  have hx := I32.unsigned_range x
  simp only [I32.modulus] at hx
  exact split_join_bits 52 11 false _ 1075 ⟨hx.1, by rw [two_pow_52]; omega⟩
    ⟨by norm_num, by norm_num⟩

/-- Floats.v `Float.from_words_value` (Floats.v:618). -/
theorem from_words_value (x : Int32) :
    (from_words ox4330_0000 x).B2R = bpow radix2 52 + ((I32.unsigned x : Int) : ℝ) ∧
      (from_words ox4330_0000 x).is_finite = true ∧
      (from_words ox4330_0000 x).Bsign = false := by
  have hx := I32.unsigned_range x
  simp only [I32.modulus] at hx
  have hff := binary_float_of_bits_aux_normal 52 11 _ false (I32.unsigned x) 1075
    (split_bits_or x) (by norm_num) (by norm_num) (by rw [two_pow_52]; omega) 0
    (by simp only [emin]; norm_num)
  obtain ⟨hb, heq⟩ : ∃ h, from_words ox4330_0000 x =
      .B754_finite false (Pos.ofNat2 (I32.unsigned x + (2 : Int) ^ 52).toNat) 0 h := by
    unfold from_words of_bits Flocq.b64_of_bits Flocq.binary_float_of_bits
    exact FF2B_eq_finite _ false _ 0 hff _
  rw [heq]
  refine ⟨?_, rfl, rfl⟩
  rw [B2R_finite]
  show ((cond_Zopp false (((Pos.ofNat2 (I32.unsigned x + (2 : Int) ^ 52).toNat).toNat : Nat) : Int)
      : Int) : ℝ) * bpow radix2 0 = _
  rw [cond_Zopp_false, Pos.toNat_ofNat2 _ (by rw [two_pow_52]; omega),
    Int.toNat_of_nonneg (by rw [two_pow_52]; omega),
    show bpow radix2 (0 : Int) = 1 from zpow_zero _, mul_one, bpow2_52]
  push_cast
  ring

/-- Floats.v `Float.from_words_eq` (Floats.v:634). -/
theorem from_words_eq (x : Int32) :
    from_words ox4330_0000 x = BofZ (2 ^ 52 + I32.unsigned x) := by
  have hx := I32.unsigned_range x
  simp only [I32.modulus] at hx
  obtain ⟨A, B, C⟩ := from_words_value x
  obtain ⟨D, E, F⟩ := BofZ_exact (prec := 53) (emax := 1024) (2 ^ 52 + I32.unsigned x)
    (by rw [two_pow_52, two_pow_53]; omega)
  apply B2R_Bsign_inj _ _ B E
  · rw [A, D, bpow2_52]
    push_cast
    ring
  · rw [C, F]
    symm
    apply decide_eq_false
    rw [two_pow_52]
    omega

/-- Floats.v `Float.of_intu_from_words` (Floats.v:647). -/
theorem of_intu_from_words (x : Int32) :
    of_intu x = sub (from_words ox4330_0000 x) (from_words ox4330_0000 I32.zero) := by
  have hx := I32.unsigned_range x
  simp only [I32.modulus] at hx
  rw [from_words_eq, from_words_eq]
  unfold sub
  rw [BofZ_minus _ _ _
    (Flocq.integer_representable_n 53 1024 _
      ⟨by rw [two_pow_52, two_pow_53]; omega, by rw [two_pow_52, two_pow_53]; omega⟩)
    (Flocq.integer_representable_n 53 1024 _
      ⟨by rw [I32.unsigned_zero]; norm_num, by rw [I32.unsigned_zero]; norm_num⟩)]
  unfold of_intu
  congr 1
  rw [I32.unsigned_zero]
  ring

/-- Floats.v `Float.ox8000_0000_signed_unsigned` (Floats.v:658). -/
theorem ox8000_0000_signed_unsigned (x : Int32) :
    I32.unsigned (I32.add x ox8000_0000) = I32.signed x + I32.half_modulus := by
  -- Not via `BitVec.toNat_add`: the `%`-form makes the kernel recurse deeply.
  rw [I32.add_unsigned, I32.unsigned_repr_eq, unsigned_ox8000_0000]
  have hx := x.isLt
  simp only [I32.unsigned, I32.signed, I32.half_modulus, I32.modulus, BitVec.toInt_eq_toNat_cond]
  split <;> omega

/-- Floats.v `Float.of_int_from_words` (Floats.v:670). -/
theorem of_int_from_words (x : Int32) :
    of_int x = sub (from_words ox4330_0000 (I32.add x ox8000_0000))
                   (from_words ox4330_0000 ox8000_0000) := by
  have hx := I32.signed_range x
  simp only [I32.min_signed, I32.max_signed] at hx
  rw [from_words_eq, from_words_eq, ox8000_0000_signed_unsigned, unsigned_ox8000_0000]
  simp only [I32.half_modulus]
  unfold sub
  rw [BofZ_minus _ _ _
    (Flocq.integer_representable_n 53 1024 _
      ⟨by rw [two_pow_52, two_pow_53]; omega, by rw [two_pow_52, two_pow_53]; omega⟩)
    (Flocq.integer_representable_n 53 1024 _ ⟨by norm_num, by norm_num⟩)]
  unfold of_int
  congr 1
  ring

/-- Floats.v `Float.ox4530_0000 := Int.repr 1160773632` (Floats.v:685). -/
def ox4530_0000 : Int32 := I32.repr 1160773632

private theorem unsigned_ox4530_0000 : I32.unsigned ox4530_0000 = 1160773632 := by decide

/-- Floats.v `Float.split_bits_or'` (Floats.v:687). -/
theorem split_bits_or' (x : Int32) :
    split_bits 52 11 (I64.unsigned (I64.ofwords ox4530_0000 x)) =
      (false, I32.unsigned x, 1107) := by
  rw [I64.ofwords_add', unsigned_ox4530_0000]
  have hj : (1160773632 : Int) * 2 ^ 32 + I32.unsigned x =
      join_bits 52 11 false (I32.unsigned x) 1107 := by
    simp only [join_bits, Bool.false_eq_true, ↓reduceIte]
    norm_num
  rw [hj]
  have hx := I32.unsigned_range x
  simp only [I32.modulus] at hx
  exact split_join_bits 52 11 false _ 1107 ⟨hx.1, by rw [two_pow_52]; omega⟩
    ⟨by norm_num, by norm_num⟩

/-- Floats.v `Float.from_words_value'` (Floats.v:700); Coq's `two_p 32` is
    `(2 : Int) ^ 32`. -/
theorem from_words_value' (x : Int32) :
    (from_words ox4530_0000 x).B2R = bpow radix2 84 + ((I32.unsigned x * 2 ^ 32 : Int) : ℝ) ∧
      (from_words ox4530_0000 x).is_finite = true ∧
      (from_words ox4530_0000 x).Bsign = false := by
  have hx := I32.unsigned_range x
  simp only [I32.modulus] at hx
  have hff := binary_float_of_bits_aux_normal 52 11 _ false (I32.unsigned x) 1107
    (split_bits_or' x) (by norm_num) (by norm_num) (by rw [two_pow_52]; omega) 32
    (by simp only [emin]; norm_num)
  obtain ⟨hb, heq⟩ : ∃ h, from_words ox4530_0000 x =
      .B754_finite false (Pos.ofNat2 (I32.unsigned x + (2 : Int) ^ 52).toNat) 32 h := by
    unfold from_words of_bits Flocq.b64_of_bits Flocq.binary_float_of_bits
    exact FF2B_eq_finite _ false _ 32 hff _
  rw [heq]
  refine ⟨?_, rfl, rfl⟩
  rw [B2R_finite]
  show ((cond_Zopp false (((Pos.ofNat2 (I32.unsigned x + (2 : Int) ^ 52).toNat).toNat : Nat) : Int)
      : Int) : ℝ) * bpow radix2 32 = _
  rw [cond_Zopp_false, Pos.toNat_ofNat2 _ (by rw [two_pow_52]; omega),
    Int.toNat_of_nonneg (by rw [two_pow_52]; omega), bpow2_32, bpow2_84]
  push_cast
  ring

/-- Floats.v `Float.from_words_eq'` (Floats.v:718). -/
theorem from_words_eq' (x : Int32) :
    from_words ox4530_0000 x = BofZ (2 ^ 84 + I32.unsigned x * 2 ^ 32) := by
  have hx := I32.unsigned_range x
  simp only [I32.modulus] at hx
  obtain ⟨A, B, C⟩ := from_words_value' x
  have hrep : integer_representable 53 1024 (2 ^ 84 + I32.unsigned x * 2 ^ 32) := by
    rw [show (2 : Int) ^ 84 + I32.unsigned x * 2 ^ 32 = (2 ^ 52 + I32.unsigned x) * 2 ^ 32 by ring]
    exact integer_representable_n2p 53 1024 _ 32
      ⟨by rw [two_pow_52, two_pow_53]; omega, by rw [two_pow_52, two_pow_53]; omega⟩
      (by norm_num)
  obtain ⟨D, E, F⟩ := BofZ_representable (prec := 53) (emax := 1024) _ hrep
  apply B2R_Bsign_inj _ _ B E
  · rw [A, D, bpow2_84]
    push_cast
    ring
  · rw [C, F]
    symm
    apply decide_eq_false
    rw [two_pow_84, two_pow_32]
    omega

/-- Floats.v `Float.of_longu_from_words` (Floats.v:734). Coq's `two_p 20` is `(2 : Int) ^ 20`. -/
theorem of_longu_from_words (l : Int64) :
    of_longu l =
      add (sub (from_words ox4530_0000 (I64.hiword l))
               (from_words ox4530_0000 (I32.repr (2 ^ 20))))
          (from_words ox4330_0000 (I64.loword l)) := by
  have hh := I32.unsigned_range (I64.hiword l)
  have hl := I32.unsigned_range (I64.loword l)
  simp only [I32.modulus] at hh hl
  have hdec := I64.ofwords_add' (I64.loword l) (I64.hiword l)
  rw [I64.ofwords_recompose] at hdec
  have p20 : I32.unsigned (I32.repr (2 ^ 20)) = 1048576 := by
    rw [show ((2 : Int) ^ 20) = 1048576 by norm_num]; decide
  rw [from_words_eq, from_words_eq', from_words_eq', p20]
  have R1 : integer_representable 53 1024 (2 ^ 84 + I32.unsigned (I64.hiword l) * 2 ^ 32) := by
    rw [show (2 : Int) ^ 84 + I32.unsigned (I64.hiword l) * 2 ^ 32 =
      (2 ^ 52 + I32.unsigned (I64.hiword l)) * 2 ^ 32 by ring]
    exact integer_representable_n2p 53 1024 _ 32
      ⟨by rw [two_pow_52, two_pow_53]; omega, by rw [two_pow_52, two_pow_53]; omega⟩
      (by norm_num)
  have R2 : integer_representable 53 1024 (2 ^ 84 + 1048576 * 2 ^ 32) := by
    rw [show (2 : Int) ^ 84 + 1048576 * 2 ^ 32 = (2 ^ 52 + 1048576) * 2 ^ 32 by ring]
    exact integer_representable_n2p 53 1024 _ 32 ⟨by norm_num, by norm_num⟩ (by norm_num)
  have R3 : integer_representable 53 1024 ((I32.unsigned (I64.hiword l) - 1048576) * 2 ^ 32) :=
    integer_representable_n2p 53 1024 _ 32
      ⟨by rw [two_pow_53]; omega, by rw [two_pow_53]; omega⟩ (by norm_num)
  have R4 : integer_representable 53 1024 (2 ^ 52 + I32.unsigned (I64.loword l)) :=
    Flocq.integer_representable_n 53 1024 _
      ⟨by rw [two_pow_52, two_pow_53]; omega, by rw [two_pow_52, two_pow_53]; omega⟩
  unfold sub
  rw [BofZ_minus _ _ _ R1 R2,
    show (2 : Int) ^ 84 + I32.unsigned (I64.hiword l) * 2 ^ 32 - (2 ^ 84 + 1048576 * 2 ^ 32) =
      (I32.unsigned (I64.hiword l) - 1048576) * 2 ^ 32 by ring]
  unfold add
  rw [BofZ_plus _ _ _ R3 R4]
  unfold of_longu
  congr 1
  rw [hdec, two_pow_52, two_pow_32]
  ring

/-- Coq `Int64.ofwords_add''` (Integers.v), not yet in `Integers.lean`: the
    signed value of a 64-bit integer from its halves. -/
private theorem ofwords_add'' (l : Int64) :
    I64.signed l = I32.signed (I64.hiword l) * 2 ^ 32 + I32.unsigned (I64.loword l) := by
  have hdec := I64.ofwords_add' (I64.loword l) (I64.hiword l)
  rw [I64.ofwords_recompose] at hdec
  have hL := l.isLt
  have hH := (I64.hiword l).isLt
  have hl := (I64.loword l).isLt
  simp only [I64.unsigned, I64.signed, I32.unsigned, I32.signed, BitVec.toInt_eq_toNat_cond] at *
  split <;> split <;> omega

/-- Floats.v `Float.of_long_from_words` (Floats.v:766). -/
theorem of_long_from_words (l : Int64) :
    of_long l =
      add (sub (from_words ox4530_0000 (I32.add (I64.hiword l) ox8000_0000))
               (from_words ox4530_0000 (I32.repr (2 ^ 20 + 2 ^ 31))))
          (from_words ox4330_0000 (I64.loword l)) := by
  have hh := I32.signed_range (I64.hiword l)
  have hl := I32.unsigned_range (I64.loword l)
  simp only [I32.min_signed, I32.max_signed] at hh
  simp only [I32.modulus] at hl
  have hdec := ofwords_add'' l
  have p : I32.unsigned (I32.repr (2 ^ 20 + 2 ^ 31)) = 2148532224 := by
    rw [show ((2 : Int) ^ 20 + 2 ^ 31) = 2148532224 by norm_num]; decide
  rw [from_words_eq, from_words_eq', from_words_eq', p, ox8000_0000_signed_unsigned]
  simp only [I32.half_modulus]
  have R1 : integer_representable 53 1024
      (2 ^ 84 + (I32.signed (I64.hiword l) + 2147483648) * 2 ^ 32) := by
    rw [show (2 : Int) ^ 84 + (I32.signed (I64.hiword l) + 2147483648) * 2 ^ 32 =
      (2 ^ 52 + I32.signed (I64.hiword l) + 2147483648) * 2 ^ 32 by ring]
    exact integer_representable_n2p 53 1024 _ 32
      ⟨by rw [two_pow_52, two_pow_53]; omega, by rw [two_pow_52, two_pow_53]; omega⟩
      (by norm_num)
  have R2 : integer_representable 53 1024 (2 ^ 84 + 2148532224 * 2 ^ 32) := by
    rw [show (2 : Int) ^ 84 + 2148532224 * 2 ^ 32 = (2 ^ 52 + 2148532224) * 2 ^ 32 by ring]
    exact integer_representable_n2p 53 1024 _ 32 ⟨by norm_num, by norm_num⟩ (by norm_num)
  have R3 : integer_representable 53 1024 ((I32.signed (I64.hiword l) - 1048576) * 2 ^ 32) :=
    integer_representable_n2p 53 1024 _ 32
      ⟨by rw [two_pow_53]; omega, by rw [two_pow_53]; omega⟩ (by norm_num)
  have R4 : integer_representable 53 1024 (2 ^ 52 + I32.unsigned (I64.loword l)) :=
    Flocq.integer_representable_n 53 1024 _
      ⟨by rw [two_pow_52, two_pow_53]; omega, by rw [two_pow_52, two_pow_53]; omega⟩
  unfold sub
  rw [BofZ_minus _ _ _ R1 R2,
    show (2 : Int) ^ 84 + (I32.signed (I64.hiword l) + 2147483648) * 2 ^ 32 -
        (2 ^ 84 + 2148532224 * 2 ^ 32) =
      (I32.signed (I64.hiword l) - 1048576) * 2 ^ 32 by ring]
  unfold add
  rw [BofZ_plus _ _ _ R3 R4]
  unfold of_long
  congr 1
  rw [hdec, two_pow_52, two_pow_32]
  ring

/-! ### 64-bit conversions from 32-bit halves — Floats.v:805–850 -/

/-- Floats.v `Float.of_longu_decomp` (Floats.v:805). -/
theorem of_longu_decomp (l : Int64) :
    of_longu l = add (mul (of_intu (I64.hiword l)) (BofZ (2 ^ 32)))
                     (of_intu (I64.loword l)) := by
  have hh := I32.unsigned_range (I64.hiword l)
  have hl := I32.unsigned_range (I64.loword l)
  simp only [I32.modulus] at hh hl
  have hdec := I64.ofwords_add' (I64.loword l) (I64.hiword l)
  rw [I64.ofwords_recompose] at hdec
  unfold of_longu of_intu add mul
  rw [BofZ_mult _ _ _
      (Flocq.integer_representable_n 53 1024 _
        ⟨by rw [two_pow_53]; omega, by rw [two_pow_53]; omega⟩)
      (integer_representable_2p 53 1024 32 (by norm_num)) (by norm_num),
    BofZ_plus _ _ _
      (integer_representable_n2p 53 1024 _ 32
        ⟨by rw [two_pow_53]; omega, by rw [two_pow_53]; omega⟩ (by norm_num))
      (Flocq.integer_representable_n 53 1024 _
        ⟨by rw [two_pow_53]; omega, by rw [two_pow_53]; omega⟩),
    hdec]

/-- Floats.v `Float.of_long_decomp` (Floats.v:828). -/
theorem of_long_decomp (l : Int64) :
    of_long l = add (mul (of_int (I64.hiword l)) (BofZ (2 ^ 32)))
                    (of_intu (I64.loword l)) := by
  have hh := I32.signed_range (I64.hiword l)
  have hl := I32.unsigned_range (I64.loword l)
  simp only [I32.min_signed, I32.max_signed] at hh
  simp only [I32.modulus] at hl
  have hdec := ofwords_add'' l
  unfold of_long of_int of_intu add mul
  rw [BofZ_mult _ _ _
      (Flocq.integer_representable_n 53 1024 _
        ⟨by rw [two_pow_53]; omega, by rw [two_pow_53]; omega⟩)
      (integer_representable_2p 53 1024 32 (by norm_num)) (by norm_num),
    BofZ_plus _ _ _
      (integer_representable_n2p 53 1024 _ 32
        ⟨by rw [two_pow_53]; omega, by rw [two_pow_53]; omega⟩ (by norm_num))
      (Flocq.integer_representable_n 53 1024 _
        ⟨by rw [two_pow_53]; omega, by rw [two_pow_53]; omega⟩),
    hdec]

/-! ### Unsigned ↔ signed long conversions — Floats.v:855–930 -/

/-- Floats.v `Float.of_longu_of_long_1` (Floats.v:855). -/
theorem of_longu_of_long_1 (x : Int64) (h : I64.ltu x (I64.repr I64.half_modulus) = true) :
    of_longu x = of_long x := by
  have e : (2 : Nat) ^ 64 = 18446744073709551616 := by decide
  have hlt : 2 * x.toNat < 2 ^ 64 := by
    simp only [I64.ltu, BitVec.ult_eq_decide, decide_eq_true_eq] at h
    have h8 : (I64.repr I64.half_modulus).toNat = 9223372036854775808 := by decide
    rw [e]
    omega
  unfold of_longu of_long
  simp only [I64.unsigned, I64.signed]
  rw [BitVec.toInt_eq_toNat_of_lt hlt]

/-- Floats.v `Float.of_longu_of_long_2` (Floats.v:865). -/
theorem of_longu_of_long_2 (x : Int64)
    (h : I64.ltu x (I64.repr I64.half_modulus) = false) :
    of_longu x = mul (of_long (I64.or (I64.shru x I64.one) (I64.and x I64.one)))
                     (of_int (I32.repr 2)) := by
  have hx := x.isLt
  rw [two_pow_64_nat] at hx
  have hge : 9223372036854775808 ≤ x.toNat := by
    simp only [I64.ltu, BitVec.ult_eq_decide, decide_eq_false_iff_not, not_lt] at h
    have h8 : (I64.repr I64.half_modulus).toNat = 9223372036854775808 := by decide
    omega
  -- the value of `n := x >> 1 | x & 1` (Coq's `NB`)
  have hnat : (I64.or (I64.shru x I64.one) (I64.and x I64.one)).toNat =
      if x.toNat % 2 = 0 then x.toNat / 2
      else if (x.toNat / 2) % 2 = 1 then x.toNat / 2 else x.toNat / 2 + 1 := by
    simp only [I64.or, I64.shru, I64.and, BitVec.toNat_or, BitVec.toNat_and,
      BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight]
    have h1 : I64.one.toNat = 1 := by decide
    rw [h1, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod, pow_one]
    rcases Nat.mod_two_eq_zero_or_one x.toNat with h0 | h0
    · rw [h0, Nat.or_zero, if_pos rfl]
    · rw [h0, lor_one_eq, if_neg (by decide : ¬ (1 : Nat) = 0)]
  generalize I64.or (I64.shru x I64.one) (I64.and x I64.one) = n at hnat
  have hlt : 2 * n.toNat < 2 ^ 64 := by rw [two_pow_64_nat, hnat]; split_ifs <;> omega
  have hsn : I64.signed n = (n.toNat : Int) := BitVec.toInt_eq_toNat_of_lt hlt
  -- Coq's `EQ`
  have EQ : I64.signed n * 2 = int_round_odd (I64.unsigned x) ((1 : Nat) : Int) := by
    rw [hsn]
    unfold int_round_odd
    rw [Int.toNat_natCast, pow_one]
    simp only [I64.unsigned]
    rw [hnat]
    split_ifs <;> omega
  have big : (18446744073709551616 : Int) ≤ 2 ^ 1024 - 2 ^ (1024 - 53) := by
    set_option exponentiation.threshold 2048 in norm_num
  unfold of_longu of_long mul of_int
  have h2 : I32.signed (I32.repr 2) = 2 ^ 1 := by decide
  rw [h2, BofZ_mult_2p binop_nan _ 1
      (abs_le.mpr ⟨by rw [hsn]; omega, by rw [hsn]; omega⟩)
      (by rw [hsn, two_pow_53, abs_of_nonneg (by omega), hnat]; split_ifs <;> omega)
      (by norm_num),
    pow_one, EQ]
  exact BofZ_round_odd (I64.unsigned x) 1 (by norm_num)
    (abs_le.mpr ⟨by simp only [I64.unsigned]; omega, by simp only [I64.unsigned]; omega⟩)
    (by norm_num)
    (by simp only [I64.unsigned]; rw [abs_of_nonneg (by omega)]; norm_num; omega)

/-! ### 32-bit conversions through 64-bit ones — Floats.v:937–1002 -/

/-- Floats.v `Float.ZofB_range_widen` (Floats.v:937). -/
theorem ZofB_range_widen (f : Float) (n min1 max1 min2 max2 : Int)
    (h : ZofB_range f min1 max1 = some n) (h1 : min2 ≤ min1) (h2 : max1 ≤ max2) :
    ZofB_range f min2 max2 = some n := by
  obtain ⟨A, B, C⟩ := ZofB_range_inversion f min1 max1 n h
  exact ZofB_range_intro f min2 max2 n C (by omega) (by omega)

/-- Floats.v `Float.to_int_to_long` (Floats.v:950). -/
theorem to_int_to_long (f : Float) (n : Int32) (h : to_int f = some n) :
    to_long f = some (I64.repr (I32.signed n)) := by
  unfold to_int at h
  cases hz : ZofB_range f I32.min_signed I32.max_signed with
  | none => rw [hz] at h; simp at h
  | some z =>
    rw [hz] at h
    have hn : I32.repr z = n := Option.some.inj h
    obtain ⟨A, B, _⟩ := ZofB_range_inversion f _ _ z hz
    unfold to_long
    rw [ZofB_range_widen f z _ _ _ _ hz (by decide) (by decide), ← hn, I32.signed_repr z A B]
    rfl

/-- Floats.v `Float.to_intu_to_longu` (Floats.v:961). -/
theorem to_intu_to_longu (f : Float) (n : Int32) (h : to_intu f = some n) :
    to_longu f = some (I64.repr (I32.unsigned n)) := by
  unfold to_intu at h
  cases hz : ZofB_range f 0 I32.max_unsigned with
  | none => rw [hz] at h; simp at h
  | some z =>
    rw [hz] at h
    have hn : I32.repr z = n := Option.some.inj h
    obtain ⟨A, B, _⟩ := ZofB_range_inversion f _ _ z hz
    unfold to_longu
    rw [ZofB_range_widen f z _ _ _ _ hz le_rfl (by decide), ← hn, I32.unsigned_repr z A B]
    rfl

/-- Floats.v `Float.to_intu_to_long` (Floats.v:972). -/
theorem to_intu_to_long (f : Float) (n : Int32) (h : to_intu f = some n) :
    to_long f = some (I64.repr (I32.unsigned n)) := by
  unfold to_intu at h
  cases hz : ZofB_range f 0 I32.max_unsigned with
  | none => rw [hz] at h; simp at h
  | some z =>
    rw [hz] at h
    have hn : I32.repr z = n := Option.some.inj h
    obtain ⟨A, B, _⟩ := ZofB_range_inversion f _ _ z hz
    unfold to_long
    rw [ZofB_range_widen f z _ _ _ _ hz (by decide) (by decide), ← hn, I32.unsigned_repr z A B]
    rfl

/-- Floats.v `Float.of_int_of_long` (Floats.v:983). -/
theorem of_int_of_long (n : Int32) : of_int n = of_long (I64.repr (I32.signed n)) := by
  unfold of_int of_long
  have h := I32.signed_range n
  simp only [I32.min_signed, I32.max_signed] at h
  rw [I64.signed_repr _ (by simp only [I64.min_signed]; omega)
    (by simp only [I64.max_signed]; omega)]

/-- Floats.v `Float.of_intu_of_longu` (Floats.v:990). -/
theorem of_intu_of_longu (n : Int32) : of_intu n = of_longu (I64.repr (I32.unsigned n)) := by
  unfold of_intu of_longu
  have h := I32.unsigned_range n
  simp only [I32.modulus] at h
  rw [I64.unsigned_repr _ h.1 (by simp only [I64.max_unsigned]; omega)]

/-- Floats.v `Float.of_intu_of_long` (Floats.v:997). -/
theorem of_intu_of_long (n : Int32) : of_intu n = of_long (I64.repr (I32.unsigned n)) := by
  unfold of_intu of_long
  have h := I32.unsigned_range n
  simp only [I32.modulus] at h
  rw [I64.signed_repr _ (by simp only [I64.min_signed]; omega)
    (by simp only [I64.max_signed]; omega)]

end Float

/-! ## Single-precision floats — Floats.v `Module Float32` -/

namespace Float32'

open Flocq BinaryFloat

/-! ### Commutativity — Floats.v:1111–1124 -/

/-- Floats.v `Float32.add_commut` (Floats.v:1111). -/
theorem add_commut (x y : Float32') (h : x.is_nan = false ∨ y.is_nan = false) :
    add x y = add y x := by
  unfold add
  apply Bplus_commut
  cases x <;> cases y <;> first | rfl | (simp [is_nan] at h)

/-- Floats.v `Float32.mul_commut` (Floats.v:1118). -/
theorem mul_commut (x y : Float32') (h : x.is_nan = false ∨ y.is_nan = false) :
    mul x y = mul y x := by
  unfold mul
  apply Bmult_commut
  cases x <;> cases y <;> first | rfl | (simp [is_nan] at h)

/-- Floats.v `Float32.mul2_add` (Floats.v:1127). -/
theorem mul2_add (f : Float32') : add f f = mul f (of_int (I32.repr 2)) := by
  unfold add mul of_int
  rw [show I32.signed (I32.repr 2) = 2 by decide]
  apply Bmult2_Bplus
  intro x y hx _
  cases x <;> first | rfl | (simp [is_nan] at hx)

/-- Floats.v `Float32.div_mul_inverse` (Floats.v:1140). -/
theorem div_mul_inverse (x y z : Float32') (h : exact_inverse y = some z) :
    div x y = mul x z := by
  unfold div mul
  refine Bdiv_mult_inverse _ _ _ _ _ _ ?_ h
  intro x y z hx _ _
  cases x <;> first | rfl | (simp [is_nan] at hx)

/-! ### Comparisons — Floats.v:1151–1192 are in `LCC/Lib/Floats.lean`
    (`Float32'.cmp_swap`, …, `cmp_lt_gt_false`), as are `of_to_bits`/`to_of_bits`
    (Floats.v:1204–1222). -/

/-- Floats.v `Float32.cmp_double` (Floats.v:1194). -/
theorem cmp_double (f1 f2 : Float32') (c : Comparison) :
    cmp c f1 f2 = Float.cmp c (to_double f1) (to_double f2) := by
  unfold cmp Float.cmp compare Float.compare to_double Float.of_single
  congr 1
  symm
  exact Bcompare_Bconv_widen (by norm_num) (by norm_num) _ _ f1 f2

/-! ### Conversions from ints via doubles — Floats.v:1225–1240 -/

/-- Floats.v `Float32.of_int_double` (Floats.v:1225). -/
theorem of_int_double (n : Int32) : of_int n = of_double (Float.of_int n) := by
  have h := I32.signed_range n
  simp only [I32.min_signed, I32.max_signed] at h
  unfold of_int of_double Float.to_single Float.of_int
  symm
  exact Bconv_BofZ Float.to_single_nan _
    (Flocq.integer_representable_n 53 1024 _
      ⟨by rw [two_pow_53]; omega, by rw [two_pow_53]; omega⟩)

/-- Floats.v `Float32.of_intu_double` (Floats.v:1232). -/
theorem of_intu_double (n : Int32) : of_intu n = of_double (Float.of_intu n) := by
  have h := I32.unsigned_range n
  simp only [I32.modulus] at h
  unfold of_intu of_double Float.to_single Float.of_intu
  symm
  exact Bconv_BofZ Float.to_single_nan _
    (Flocq.integer_representable_n 53 1024 _
      ⟨by rw [two_pow_53]; omega, by rw [two_pow_53]; omega⟩)

/-! ### Conversions to ints via doubles — Floats.v:1243–1282 -/

/-- Floats.v `Float32.to_int_double` (Floats.v:1243). -/
theorem to_int_double (f : Float32') (n : Int32) (h : to_int f = some n) :
    Float.to_int (to_double f) = some n := by
  unfold to_int at h
  cases hz : ZofB_range f I32.min_signed I32.max_signed with
  | none => rw [hz] at h; simp at h
  | some z =>
    rw [hz] at h
    unfold Float.to_int to_double Float.of_single
    rw [ZofB_range_Bconv _ _ _ _ (by norm_num) (by norm_num) le_rfl le_rfl
      Float.of_single_nan .mode_NE f z hz]
    exact h

/-- Floats.v `Float32.to_intu_double` (Floats.v:1253). -/
theorem to_intu_double (f : Float32') (n : Int32) (h : to_intu f = some n) :
    Float.to_intu (to_double f) = some n := by
  unfold to_intu at h
  cases hz : ZofB_range f 0 I32.max_unsigned with
  | none => rw [hz] at h; simp at h
  | some z =>
    rw [hz] at h
    unfold Float.to_intu to_double Float.of_single
    rw [ZofB_range_Bconv _ _ _ _ (by norm_num) (by norm_num) le_rfl le_rfl
      Float.of_single_nan .mode_NE f z hz]
    exact h

/-- Floats.v `Float32.to_long_double` (Floats.v:1263). -/
theorem to_long_double (f : Float32') (n : Int64) (h : to_long f = some n) :
    Float.to_long (to_double f) = some n := by
  unfold to_long at h
  cases hz : ZofB_range f I64.min_signed I64.max_signed with
  | none => rw [hz] at h; simp at h
  | some z =>
    rw [hz] at h
    unfold Float.to_long to_double Float.of_single
    rw [ZofB_range_Bconv _ _ _ _ (by norm_num) (by norm_num) le_rfl le_rfl
      Float.of_single_nan .mode_NE f z hz]
    exact h

/-- Floats.v `Float32.to_longu_double` (Floats.v:1273). -/
theorem to_longu_double (f : Float32') (n : Int64) (h : to_longu f = some n) :
    Float.to_longu (to_double f) = some n := by
  unfold to_longu at h
  cases hz : ZofB_range f 0 I64.max_unsigned with
  | none => rw [hz] at h; simp at h
  | some z =>
    rw [hz] at h
    unfold Float.to_longu to_double Float.of_single
    rw [ZofB_range_Bconv _ _ _ _ (by norm_num) (by norm_num) le_rfl le_rfl
      Float.of_single_nan .mode_NE f z hz]
    exact h

/-! ### Conversions from 64-bit ints via doubles (round to odd) — Floats.v:1283–1448 -/

/-- `Zbits.Ztestbit` (Coq `Z.testbit`) is Mathlib's `Int.testBit`. -/
private theorem Ztestbit_eq_testBit (x : Int) (i : Nat) :
    Zbits.Ztestbit x i = Int.testBit x i := by
  cases x with
  | ofNat m => exact Zbits.Ztestbit_natCast m i
  | negSucc m =>
    show decide ((Int.negSucc m >>> i) % 2 = 1) = !m.testBit i
    have hs : Int.negSucc m >>> i = Int.negSucc (m >>> i) := rfl
    rw [hs, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow, Int.negSucc_eq]
    generalize m / 2 ^ i = k
    rcases Nat.mod_two_eq_zero_or_one k with hk | hk
    · simp [hk]; omega
    · simp [hk]; omega

/-- Coq `Z.bits_opp` + `Z.ones_spec_*`: the bits of `-(2^p)`. -/
private theorem testBit_neg_two_pow (p i : Nat) :
    Int.testBit (-(2 : Int) ^ p) i = decide (p ≤ i) := by
  have e : (-(2 : Int) ^ p) = Int.negSucc (2 ^ p - 1) := by
    rw [Int.negSucc_eq, Nat.cast_sub Nat.one_le_two_pow]; push_cast; ring
  rw [e]
  show (!((2 ^ p - 1).testBit i)) = decide (p ≤ i)
  rw [Nat.testBit_two_pow_sub_one, ← decide_not, decide_eq_decide]
  exact Nat.not_lt

/-- Coq `Z.land_ones`: `Z.land n (2^p - 1) = n mod 2^p`. -/
private theorem land_two_pow_sub_one (n : Int) (p : Nat) :
    Int.land n ((2 : Int) ^ p - 1) = n % 2 ^ p := by
  have e : ((2 : Int) ^ p - 1) = Int.ofNat (2 ^ p - 1) := by
    rw [Int.ofNat_eq_natCast, Nat.cast_sub Nat.one_le_two_pow]; push_cast; ring
  have hP : (0 : Nat) < 2 ^ p := Nat.two_pow_pos p
  rw [e]
  cases n with
  | ofNat m =>
    show Int.ofNat (m &&& (2 ^ p - 1)) = _
    rw [Nat.and_two_pow_sub_one_eq_mod, Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]
    push_cast; rfl
  | negSucc m =>
    show Int.ofNat (Nat.ldiff (2 ^ p - 1) m) = _
    have hb : Nat.ldiff (2 ^ p - 1) m = 2 ^ p - (m % 2 ^ p + 1) := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_ldiff, Nat.testBit_two_pow_sub_one,
        Nat.testBit_two_pow_sub_succ (Nat.mod_lt m hP), Nat.testBit_mod_two_pow]
      by_cases hi : i < p <;> simp [hi]
    rw [hb, Int.ofNat_eq_natCast]
    have hm := Nat.mod_lt m hP
    have hdiv := Nat.div_add_mod m (2 ^ p)
    have hPI : ((2 ^ p : Nat) : Int) = (2 : Int) ^ p := by push_cast; rfl
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one, Int.negSucc_eq, ← hPI]
    have hdivI : ((2 ^ p : Nat) : Int) * ((m / 2 ^ p : Nat) : Int) + ((m % 2 ^ p : Nat) : Int)
        = (m : Int) := by exact_mod_cast hdiv
    have : (-((m : Int) + 1)) = ((2 ^ p : Nat) : Int) - ((m % 2 ^ p : Nat) : Int) - 1
        + ((2 ^ p : Nat) : Int) * (-((m / 2 ^ p : Nat) : Int) - 1) := by
      linarith [hdivI]
    rw [this, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
    omega

/-- Floats.v `Float32.int_round_odd_plus` (Floats.v:1288).  Coq's `Z.land`/`Z.lor`
    are Mathlib's `Int.land`/`Int.lor`; `p : Nat` for Coq's `0 <= p`. -/
theorem int_round_odd_plus (p : Nat) (n : Int) :
    int_round_odd n p =
      Int.land (Int.lor n (Int.land n (2 ^ p - 1) + (2 ^ p - 1))) (-(2 : Int) ^ p) := by
  have hP : (0 : Int) < 2 ^ p := by positivity
  have hPn : (0 : Nat) < 2 ^ p := Nat.two_pow_pos p
  have hPI : ((2 ^ p : Nat) : Int) = (2 : Int) ^ p := by push_cast; rfl
  rw [land_two_pow_sub_one]
  have B := Int.emod_nonneg n hP.ne'
  have B' := Int.emod_lt_of_pos n hP
  -- `m := n mod 2^p + (2^p - 1)` as a natural number
  set r : Nat := (n % 2 ^ p).toNat with hr
  have hrI : n % 2 ^ p = (r : Int) := (Int.toNat_of_nonneg B).symm
  have hrlt : r < 2 ^ p := by omega
  have hm : n % 2 ^ p + (2 ^ p - 1) = Int.ofNat (r + (2 ^ p - 1)) := by
    rw [Int.ofNat_eq_natCast, hrI, Nat.cast_add, Nat.cast_sub Nat.one_le_two_pow]; push_cast; ring
  rw [hm]
  -- bits of `m`
  have D : (r + (2 ^ p - 1)).testBit p = decide (r ≠ 0) := by
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_decide]
    rcases Nat.eq_zero_or_pos r with h0 | h0
    · rw [h0, Nat.zero_add, Nat.div_eq_of_lt (by omega)]; simp
    · rw [Nat.div_eq_of_lt_le (k := 1) (by omega) (by omega)]; simp; omega
  have E : ∀ i, p < i → (r + (2 ^ p - 1)).testBit i = false := by
    intro i hi
    apply Nat.testBit_lt_two_pow
    calc r + (2 ^ p - 1) < 2 ^ p + 2 ^ p := by omega
      _ = 2 ^ (p + 1) := by ring
      _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hi
  have tb : ∀ i, (Int.ofNat (r + (2 ^ p - 1))).testBit i = (r + (2 ^ p - 1)).testBit i :=
    fun _ => rfl
  apply int_round_odd_bits
  · intro i hi
    rw [Ztestbit_eq_testBit, Int.testBit_land, testBit_neg_two_pow]
    simp [Nat.not_le.mpr hi]
  · rw [Ztestbit_eq_testBit, Ztestbit_eq_testBit, Int.testBit_land, Int.testBit_lor,
      testBit_neg_two_pow]
    rw [tb, D, hrI]
    by_cases h0 : r = 0
    · simp [h0]
    · simp [h0]
  · intro i hi
    rw [Ztestbit_eq_testBit, Ztestbit_eq_testBit, Int.testBit_land, Int.testBit_lor,
      testBit_neg_two_pow]
    rw [tb, E i hi]
    simp [hi.le]

/-- Floats.v `Float32.of_long_round_odd` (Floats.v:1329). -/
theorem of_long_round_odd (n : Int) (conv_nan : Float → { x : Float32' // x.is_nan = true })
    (h : 2 ^ 36 ≤ |n| ∧ |n| < 2 ^ 64) :
    BofZ (prec := 24) (emax := 128) n =
      Bconv conv_nan .mode_NE
        (BofZ (prec := 53) (emax := 1024)
          (Int.land (Int.lor n (Int.land n 2047 + 2047)) (-2048))) := by
  have plus := int_round_odd_plus 11 n
  rw [show (2 : Int) ^ 11 - 1 = 2047 by norm_num, show -(2 : Int) ^ 11 = -2048 by norm_num,
    Nat.cast_ofNat] at plus
  rw [← plus]
  have habs := abs_le.mp h.2.le
  have hlo : -(2 : Int) ^ 64 ≤ int_round_odd n 11 := by
    have := int_round_odd_exact 11 (-(2 ^ 64)) (by norm_num)
      ⟨-(2 ^ 53), by rw [show ((11 : Int)).toNat = 11 from rfl]; norm_num⟩
    rw [← this]
    exact int_round_odd_le _ _ _ (by norm_num) habs.1
  have hhi : int_round_odd n 11 ≤ 2 ^ 64 := by
    have := int_round_odd_exact 11 (2 ^ 64) (by norm_num)
      ⟨2 ^ 53, by rw [show ((11 : Int)).toNat = 11 from rfl]; norm_num⟩
    rw [← this]
    exact int_round_odd_le _ _ _ (by norm_num) habs.2
  have hrep : integer_representable 53 1024 (int_round_odd n 11) := by
    unfold int_round_odd at hlo hhi ⊢
    rw [show ((11 : Int)).toNat = 11 from rfl] at hlo hhi ⊢
    generalize (if n % 2 ^ 11 = 0 ∨ n / 2 ^ 11 % 2 = 1 then n / 2 ^ 11 else n / 2 ^ 11 + 1) = q
      at hlo hhi ⊢
    refine integer_representable_n2p_wide 53 1024 q 11 ⟨?_, ?_⟩ (by norm_num)
    · rw [two_pow_53]; norm_num at hlo; omega
    · rw [two_pow_53]; norm_num at hhi; omega
  rw [Bconv_BofZ conv_nan _ hrep]
  have big : (2 : Int) ^ 64 ≤ 2 ^ 128 - 2 ^ (128 - 24) := by norm_num
  exact BofZ_round_odd n 11 (by norm_num)
    (abs_le.mpr ⟨by linarith, by linarith⟩) (by norm_num) h.1

/-- Floats.v `Float32.of_longu_double_1` (Floats.v:1350). -/
theorem of_longu_double_1 (n : Int64) (h : I64.unsigned n ≤ 2 ^ 53) :
    of_longu n = of_double (Float.of_longu n) := by
  have h0 := I64.unsigned_range n
  unfold of_longu of_double Float.to_single Float.of_longu
  symm
  exact Bconv_BofZ Float.to_single_nan _
    (Flocq.integer_representable_n 53 1024 _ ⟨by rw [two_pow_53]; omega, h⟩)

/-- Coq's `Int64.bit_solve` step shared by `of_longu_double_2`/`of_long_double_2`:
    the unsigned value of the masked word is the round-to-odd of the unsigned
    value of `n` on 11 bits. -/
private theorem unsigned_round_odd_mask (n : Int64) :
    I64.unsigned (I64.and (I64.or n (I64.add (I64.and n (I64.repr 2047)) (I64.repr 2047)))
                          (I64.repr (-2048))) = int_round_odd (I64.unsigned n) 11 := by
  have h2047 : I64.repr 2047 = BitVec.ofNat 64 2047 := by decide
  have h2047n : (I64.repr 2047).toNat = 2047 := by decide
  have hM : I64.repr (-2048) = ~~~ (BitVec.ofNat 64 2047) := by decide
  have hbits2047 : ∀ i, (BitVec.ofNat 64 2047).getLsbD i = (decide (i < 64) && decide (i < 11)) := by
    intro i
    rw [BitVec.getLsbD_ofNat, show (2047 : Nat) = 2 ^ 11 - 1 from rfl, Nat.testBit_two_pow_sub_one]
  -- the value of the low word `n & 2047 + 2047`
  have hr : (I64.and n (I64.repr 2047)).toNat = n.toNat % 2048 := by
    rw [I64.and, BitVec.toNat_and, h2047n,
      show (2047 : Nat) = 2 ^ 11 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have ht : (I64.add (I64.and n (I64.repr 2047)) (I64.repr 2047)).toNat = n.toNat % 2048 + 2047 := by
    rw [I64.add, BitVec.toNat_add_of_lt (by rw [hr, h2047n, two_pow_64_nat]; omega), hr, h2047n]
  have hrlt : n.toNat % 2048 < 2048 := Nat.mod_lt _ (by norm_num)
  have tb : ∀ (y : Int64) i, Zbits.Ztestbit (I64.unsigned y) i = y.getLsbD i :=
    fun y i => Zbits.Ztestbit_natCast y.toNat i
  have key : ∀ i, (I64.and (I64.or n (I64.add (I64.and n (I64.repr 2047)) (I64.repr 2047)))
      (I64.repr (-2048))).getLsbD i =
      ((n.getLsbD i || (n.toNat % 2048 + 2047).testBit i) && (decide (i < 64) && decide (11 ≤ i))) := by
    intro i
    rw [I64.and, I64.or, BitVec.getLsbD_and, BitVec.getLsbD_or, hM, BitVec.getLsbD_not, hbits2047,
      show (I64.add (I64.and n (I64.repr 2047)) (I64.repr 2047)).getLsbD i
        = (n.toNat % 2048 + 2047).testBit i from by rw [← ht]; rfl]
    by_cases hi : i < 64 <;> by_cases hi' : 11 ≤ i <;> simp [hi, hi']
    all_goals omega
  symm
  have key2 : int_round_odd (I64.unsigned n) ((11 : Nat) : Int) =
      I64.unsigned (I64.and (I64.or n (I64.add (I64.and n (I64.repr 2047)) (I64.repr 2047)))
        (I64.repr (-2048))) := by
    refine int_round_odd_bits _ _ 11 ?_ ?_ ?_
    · intro i hi
      rw [tb, key]
      simp [Nat.not_le.mpr hi]
    · rw [tb, tb, key]
      have D : (n.toNat % 2048 + 2047).testBit 11 = decide (n.toNat % 2048 ≠ 0) := by
        rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_decide]
        omega
      rw [D]
      simp only [I64.unsigned]
      by_cases h0 : n.toNat % 2048 = 0
      · have : ((n.toNat : Nat) : Int) % 2048 = 0 := by omega
        simp [h0, this]
      · have : ¬ ((n.toNat : Nat) : Int) % 2048 = 0 := by omega
        simp [h0, this]
    · intro i hi
      rw [tb, tb, key]
      have E : (n.toNat % 2048 + 2047).testBit i = false := by
        apply Nat.testBit_lt_two_pow
        calc n.toNat % 2048 + 2047 < 2 ^ 12 := by omega
          _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hi
      rw [E]
      by_cases h64 : i < 64
      · simp [h64, hi.le]
      · simp [h64, BitVec.getLsbD_of_ge n i (by omega)]
  exact_mod_cast key2

/-- Floats.v `Float32.of_longu_double_2` (Floats.v:1359). -/
theorem of_longu_double_2 (n : Int64) (h : 2 ^ 36 ≤ I64.unsigned n) :
    of_longu n = of_double (Float.of_longu
      (I64.and (I64.or n (I64.add (I64.and n (I64.repr 2047)) (I64.repr 2047)))
               (I64.repr (-2048)))) := by
  have hr := I64.unsigned_range n
  simp only [I64.modulus] at hr
  unfold of_longu of_double Float.to_single Float.of_longu
  rw [of_long_round_odd _ Float.to_single_nan
    ⟨by rw [abs_of_nonneg hr.1]; exact h, by rw [abs_of_nonneg hr.1]; norm_num; omega⟩]
  congr 2
  rw [unsigned_round_odd_mask]
  have plus := int_round_odd_plus 11 (I64.unsigned n)
  rw [show (2 : Int) ^ 11 - 1 = 2047 by norm_num, show -(2 : Int) ^ 11 = -2048 by norm_num,
    Nat.cast_ofNat] at plus
  exact plus.symm

/-- Floats.v `Float32.of_long_double_1` (Floats.v:1397). -/
theorem of_long_double_1 (n : Int64) (h : |I64.signed n| ≤ 2 ^ 53) :
    of_long n = of_double (Float.of_long n) := by
  have h' := abs_le.mp h
  unfold of_long of_double Float.to_single Float.of_long
  symm
  exact Bconv_BofZ Float.to_single_nan _
    (Flocq.integer_representable_n 53 1024 _ ⟨h'.1, h'.2⟩)

/-- Floats.v `Float32.of_long_double_2` (Floats.v:1405). -/
theorem of_long_double_2 (n : Int64) (h : 2 ^ 36 ≤ |I64.signed n|) :
    of_long n = of_double (Float.of_long
      (I64.and (I64.or n (I64.add (I64.and n (I64.repr 2047)) (I64.repr 2047)))
               (I64.repr (-2048)))) := by
  have hr := I64.signed_range n
  simp only [I64.min_signed, I64.max_signed] at hr
  unfold of_long of_double Float.to_single Float.of_long
  rw [of_long_round_odd _ Float.to_single_nan ⟨h, by rw [abs_lt]; norm_num; omega⟩]
  congr 2
  have plus := int_round_odd_plus 11 (I64.signed n)
  rw [show (2 : Int) ^ 11 - 1 = 2047 by norm_num, show -(2 : Int) ^ 11 = -2048 by norm_num,
    Nat.cast_ofNat] at plus
  rw [← plus]
  -- signed vs unsigned: `int_round_odd` commutes with subtracting `2^64` (Coq: `eqmod_divides`)
  have hm := unsigned_round_odd_mask n
  generalize I64.and (I64.or n (I64.add (I64.and n (I64.repr 2047)) (I64.repr 2047)))
    (I64.repr (-2048)) = m at hm
  have hn := n.isLt
  have hm' := m.isLt
  rw [two_pow_64_nat] at hn hm'
  simp only [I64.signed, I64.unsigned, BitVec.toInt_eq_toNat_cond, two_pow_64_nat] at hm ⊢
  unfold int_round_odd at hm ⊢
  rw [show ((11 : Int)).toNat = 11 from rfl] at hm ⊢
  norm_num at hm ⊢
  split_ifs at hm ⊢ <;> omega

end Float32'

end

end LCC
