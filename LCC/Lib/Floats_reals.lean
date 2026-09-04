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
  * `LCC/Lib/IEEE754_extra_reals.lean` — `integer_representable_n`/`_n2p`,
    `BofZ_exact`/`BofZ_representable`, `ZofB_correct`, `ZofB_range_pos`,
    `Bconv_BofZ`, `ZofB_range_Bconv`.
  * `LCC/Flocq/Reals/BSN.lean` (`B2R`, `B2R_Bsign_inj`), `BSN_Arith.lean`
    (`Bplus_commut`, `Bmult_commut`), `BSN_Compare.lean` (`Bcompare_correct`),
    `BSN_DivSqrt.lean` (transport lemmas).

  ## What is deferred — `TODO(floats-wave4)`

  Two sibling files are being produced concurrently and are NOT imported
  here: `LCC/Lib/IEEE754_extra_reals2.lean` (`BofZ_plus/minus/mult/mult_2p`,
  `ZofB_minus`, `ZofB_range_minus`, `Bmult2_Bplus`, `Bdiv_mult_inverse`,
  `Bcompare_Bconv_widen`) and `LCC/Lib/IEEE754_extra_odd.lean`
  (`round_odd_flt/fix`, `Zrnd_odd_int`, `BofZ_round_odd`).  Every Floats.v
  theorem whose Coq proof needs one of those is left as a
  `-- TODO(floats-wave4): <name> — needs <lemma>` comment at the place where
  it belongs, with its intended Lean statement, so the next agent only has to
  prove it.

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
-/

import LCC.Lib.Floats
import LCC.Lib.IEEE754_extra_reals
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

-- TODO(floats-wave4): `Float.mul2_add` (Floats.v:372) — needs
-- `IEEE754_extra.Bmult2_Bplus` (IEEE754_extra.v:919, `IEEE754_extra_reals2.lean`).
-- Intended statement:
--   theorem mul2_add (f : Float) : add f f = mul f (of_int (I32.repr 2))
-- Proof: `apply Bmult2_Bplus`, then the NaN-handler side condition
-- `∀ x y, x.is_nan = true → y.is_nan = false → binop_nan x y = binop_nan x x`
-- by `cases x` (only `B754_nan` survives) + `Archi.choose_nan_64` picking the
-- head of `cons_pl x (cons_pl y [])` = `cons_pl x []` (x86_64 `choose_nan_64_idem`
-- is `rfl` here because `choose_nan_64` is "first NaN argument").

-- TODO(floats-wave4): `Float.div_mul_inverse` (Floats.v:385) — needs
-- `IEEE754_extra.Bdiv_mult_inverse` (IEEE754_extra.v:1040, `IEEE754_extra_reals2.lean`).
-- Intended statement:
--   theorem div_mul_inverse (x y z : Float) (h : exact_inverse y = some z) :
--       div x y = mul x z
-- Proof: `apply Bdiv_mult_inverse _ _ _ _ h`, NaN-handler side condition
-- `∀ x y z, x.is_nan = true → y.is_nan = false → z.is_nan = false →
--   binop_nan x y = binop_nan x z` by `cases x; cases y; cases z`.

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

/-- Floats.v `Float.of_intu_of_int_1` (Floats.v:467). -/
theorem of_intu_of_int_1 (x : Int32) (h : I32.ltu x ox8000_0000 = true) :
    of_intu x = of_int x := by
  have hlt := I32.ltu_inv x _ h
  rw [unsigned_ox8000_0000] at hlt
  unfold of_intu of_int
  rw [I32.signed_eq_unsigned x (by simp only [I32.max_signed]; omega)]

-- TODO(floats-wave4): `Float.of_intu_of_int_2` (Floats.v:477) — needs
-- `IEEE754_extra.BofZ_plus` (IEEE754_extra.v:323, `IEEE754_extra_reals2.lean`).
-- Intended statement:
--   theorem of_intu_of_int_2 (x : Int32) (h : I32.ltu x ox8000_0000 = false) :
--       of_intu x = add (of_int (I32.sub x ox8000_0000)) (of_intu ox8000_0000)
-- Proof: `unfold add of_intu of_int; rw [BofZ_plus _ _ Ry R8]` with
-- `Ry := Flocq.integer_representable_n 53 1024 (I32.signed y) (I32.signed_range …)`,
-- `R8 := integer_representable_2p 53 1024 31 (by norm_num)` (and
-- `unsigned_ox8000_0000`), then `congr 1` and `I32.signed_repr` on
-- `y = I32.sub x ox8000_0000` using `unsigned x ≥ 2^31` from `h`.

-- TODO(floats-wave4): `Float.of_intu_of_int_3` (Floats.v:496) — needs
-- `IEEE754_extra.BofZ_minus` (IEEE754_extra.v:353, `IEEE754_extra_reals2.lean`).
-- Intended statement:
--   theorem of_intu_of_int_3 (x : Int32) :
--       of_intu x = sub (of_int (I32.and x ox7FFF_FFFF)) (of_int (I32.and x ox8000_0000))
-- Proof: `unfold sub of_int; rw [BofZ_minus _ _ (R _) (R _)]`, then the
-- integer identity `unsigned x = signed (x &&& 0x7FFF_FFFF) - signed (x &&& 0x8000_0000)`
-- (bit-level, `I32.and`, `BitVec.toInt_eq_toNat_cond`).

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

-- TODO(floats-wave4): `Float.to_intu_to_int_2` (Floats.v:566) — needs
-- `IEEE754_extra.ZofB_range_minus` (IEEE754_extra.v:872, `IEEE754_extra_reals2.lean`).
-- Intended statement:
--   theorem to_intu_to_int_2 (x : Float) (n : Int32)
--       (h1 : cmp .Clt x (of_intu ox8000_0000) = false) (h2 : to_intu x = some n) :
--       to_int (sub x (of_intu ox8000_0000)) = some (I32.sub n ox8000_0000)
-- Proof: as `to_intu_to_int_1` for the setup (`ZofB_range_inversion`, `BofZ_exact`
-- on `2^31`, `ZofB_correct` for `FINx`), then `B2R x ≥ 2^31` from
-- `Bcompare_correct` + `h1` (the `Rcompare` is `.eq` or `.gt`), then
-- `ZofB_range_minus hz (by …) (…) : ZofB_range (sub x y) min_signed max_signed = some (p - 2^31)`
-- and `I32.unsigned_repr`/`I32.sub` on the integer side.

/-! ### `from_words` as an integer conversion — Floats.v:603–683 -/

/-- Floats.v `Float.ox4330_0000 := Int.repr 1127219200` (Floats.v:603). -/
def ox4330_0000 : Int32 := I32.repr 1127219200

private theorem unsigned_ox4330_0000 : I32.unsigned ox4330_0000 = 1127219200 := by decide

private theorem two_pow_52 : (2 : Int) ^ 52 = 4503599627370496 := by norm_num
private theorem two_pow_53 : (2 : Int) ^ 53 = 9007199254740992 := by norm_num
private theorem two_pow_32 : (2 : Int) ^ 32 = 4294967296 := by norm_num
private theorem two_pow_84 : (2 : Int) ^ 84 = 19342813113834066795298816 := by norm_num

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

-- TODO(floats-wave4): `Float.of_intu_from_words` (Floats.v:647) — needs
-- `IEEE754_extra.BofZ_minus` (IEEE754_extra.v:353, `IEEE754_extra_reals2.lean`).
-- Intended statement:
--   theorem of_intu_from_words (x : Int32) :
--       of_intu x = sub (from_words ox4330_0000 x) (from_words ox4330_0000 I32.zero)
-- Proof: `rw [from_words_eq, from_words_eq]; unfold sub; rw [BofZ_minus _ _ R1 R2]`
-- with `R1/R2 := Flocq.integer_representable_n 53 1024 _ …`, then
-- `unfold of_intu; congr 1; rw [I32.unsigned_zero]; ring`.

/-- Floats.v `Float.ox8000_0000_signed_unsigned` (Floats.v:658). -/
theorem ox8000_0000_signed_unsigned (x : Int32) :
    I32.unsigned (I32.add x ox8000_0000) = I32.signed x + I32.half_modulus := by
  -- Not via `BitVec.toNat_add`: the `%`-form makes the kernel recurse deeply.
  rw [I32.add_unsigned, I32.unsigned_repr_eq, unsigned_ox8000_0000]
  have hx := x.isLt
  simp only [I32.unsigned, I32.signed, I32.half_modulus, I32.modulus, BitVec.toInt_eq_toNat_cond]
  split <;> omega

-- TODO(floats-wave4): `Float.of_int_from_words` (Floats.v:670) — needs
-- `IEEE754_extra.BofZ_minus` (IEEE754_extra.v:353, `IEEE754_extra_reals2.lean`).
-- Intended statement:
--   theorem of_int_from_words (x : Int32) :
--       of_int x = sub (from_words ox4330_0000 (I32.add x ox8000_0000))
--                      (from_words ox4330_0000 ox8000_0000)
-- Proof: `rw [from_words_eq, from_words_eq, ox8000_0000_signed_unsigned,
-- unsigned_ox8000_0000]; unfold sub; rw [BofZ_minus _ _ R1 R2]; unfold of_int;
-- congr 1; simp only [I32.half_modulus]; ring`.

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

-- TODO(floats-wave4): `Float.of_longu_from_words` (Floats.v:734) — needs
-- `IEEE754_extra.BofZ_minus` and `BofZ_plus` (IEEE754_extra.v:353/323,
-- `IEEE754_extra_reals2.lean`).  Intended statement:
--   theorem of_longu_from_words (l : Int64) :
--       of_longu l =
--         add (sub (from_words ox4530_0000 (I64.hiword l))
--                  (from_words ox4530_0000 (I32.repr (2 ^ 20))))
--             (from_words ox4330_0000 (I64.loword l))
-- Proof: `rw [from_words_eq, from_words_eq', from_words_eq']`, `unfold sub add`,
-- `rw [BofZ_minus _ _ R1 R2, BofZ_plus _ _ R3 R4]` with the four
-- `integer_representable_n2p`/`_n` side conditions of the Coq proof, then
-- `unfold of_longu; congr 1; rw [← I64.ofwords_recompose l, I64.ofwords_add']; ring`.

-- TODO(floats-wave4): `Float.of_long_from_words` (Floats.v:766) — needs
-- `BofZ_minus`/`BofZ_plus`.  Intended statement:
--   theorem of_long_from_words (l : Int64) :
--       of_long l =
--         add (sub (from_words ox4530_0000 (I32.add (I64.hiword l) ox8000_0000))
--                  (from_words ox4530_0000 (I32.repr (2 ^ 20 + 2 ^ 31))))
--             (from_words ox4330_0000 (I64.loword l))
-- Proof: as `of_longu_from_words` plus `ox8000_0000_signed_unsigned` and the
-- signed decomposition `I64.signed l = I32.signed (hiword l) * 2^32 + I32.unsigned (loword l)`
-- (Coq `Int64.ofwords_add''`, not yet in `Integers.lean`; prove it from
-- `BitVec.toInt_eq_toNat_cond` + `I64.ofwords_add'`).

/-! ### 64-bit conversions from 32-bit halves — Floats.v:805–850 -/

-- TODO(floats-wave4): `Float.of_longu_decomp` (Floats.v:805) — needs
-- `IEEE754_extra.BofZ_mult` and `BofZ_plus` (IEEE754_extra.v:386/323,
-- `IEEE754_extra_reals2.lean`).  Intended statement:
--   theorem of_longu_decomp (l : Int64) :
--       of_longu l = add (mul (of_intu (I64.hiword l)) (BofZ (2 ^ 32)))
--                        (of_intu (I64.loword l))
-- Proof: `unfold of_longu of_intu add mul; rw [BofZ_mult _ _ R1 R2 (by norm_num),
-- BofZ_plus _ _ R3 R4]; congr 1; rw [← I64.ofwords_recompose l, I64.ofwords_add']`.

-- TODO(floats-wave4): `Float.of_long_decomp` (Floats.v:828) — needs
-- `BofZ_mult`/`BofZ_plus`.  Intended statement:
--   theorem of_long_decomp (l : Int64) :
--       of_long l = add (mul (of_int (I64.hiword l)) (BofZ (2 ^ 32)))
--                       (of_intu (I64.loword l))
-- Proof: as `of_longu_decomp` with the signed decomposition (`Int64.ofwords_add''`).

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

-- TODO(floats-wave4): `Float.of_longu_of_long_2` (Floats.v:865) — needs
-- `IEEE754_extra.BofZ_mult_2p` (IEEE754_extra.v:415, `IEEE754_extra_reals2.lean`)
-- and `IEEE754_extra.BofZ_round_odd` (IEEE754_extra.v:609, `IEEE754_extra_odd.lean`).
-- Intended statement:
--   theorem of_longu_of_long_2 (x : Int64)
--       (h : I64.ltu x (I64.repr I64.half_modulus) = false) :
--       of_longu x = mul (of_long (I64.or (I64.shru x I64.one) (I64.and x I64.one)))
--                        (of_int (I32.repr 2))
-- Proof: the bit-level identity `I64.signed n * 2 = int_round_odd (I64.unsigned x) 1`
-- via `int_round_odd_bits` (`LCC/Lib/IEEE754_extra.lean`) + `BitVec.getLsbD` lemmas
-- for `I64.or`/`shru`/`and`, then `BofZ_mult_2p` and `BofZ_round_odd (p := 1)`.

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

-- TODO(floats-wave4): `Float32.mul2_add` (Floats.v:1127) — needs
-- `IEEE754_extra.Bmult2_Bplus` (IEEE754_extra.v:919, `IEEE754_extra_reals2.lean`).
-- Intended statement:
--   theorem mul2_add (f : Float32') : add f f = mul f (of_int (I32.repr 2))
-- Proof: as `Float.mul2_add` with `Archi.choose_nan_32`.

-- TODO(floats-wave4): `Float32.div_mul_inverse` (Floats.v:1140) — needs
-- `IEEE754_extra.Bdiv_mult_inverse` (IEEE754_extra.v:1040, `IEEE754_extra_reals2.lean`).
-- Intended statement:
--   theorem div_mul_inverse (x y z : Float32') (h : exact_inverse y = some z) :
--       div x y = mul x z

/-! ### Comparisons — Floats.v:1151–1192 are in `LCC/Lib/Floats.lean`
    (`Float32'.cmp_swap`, …, `cmp_lt_gt_false`), as are `of_to_bits`/`to_of_bits`
    (Floats.v:1204–1222). -/

-- TODO(floats-wave4): `Float32.cmp_double` (Floats.v:1194) — needs
-- `IEEE754_extra.Bcompare_Bconv_widen` (IEEE754_extra.v:1429, `IEEE754_extra_reals2.lean`).
-- Intended statement:
--   theorem cmp_double (f1 f2 : Float32') (c : Comparison) :
--       cmp c f1 f2 = Float.cmp c (to_double f1) (to_double f2)
-- Proof: `unfold cmp Float.cmp compare Float.compare to_double Float.of_single;
-- congr 1; symm; exact Bcompare_Bconv_widen (by norm_num) (by norm_num) _ _ f1 f2`.

/-! ### Conversions from ints via doubles — Floats.v:1225–1240 -/

private theorem two_pow_53 : (2 : Int) ^ 53 = 9007199254740992 := by norm_num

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

-- TODO(floats-wave4): `Float32.int_round_odd_plus` (Floats.v:1288) — a pure
-- integer bit-level identity (`Z.land`/`Z.lor` on `Int`, via
-- `int_round_odd_bits` of `LCC/Lib/IEEE754_extra.lean`).  Not attempted here
-- because its only client is `of_long_round_odd` (below), which needs
-- wave 4's `BofZ_round_odd`.  Intended statement:
--   theorem int_round_odd_plus (p : Nat) (n : Int) :
--       int_round_odd n p = (n ||| (n &&& (2 ^ p - 1) + (2 ^ p - 1))) &&& (-(2 ^ p))
-- Proof: `int_round_odd_bits n _ p` with the three bit conditions from
-- `Int.testBit_land`/`Int.testBit_lor`/`Int.testBit_neg`-style lemmas
-- (`Zbits.Ztestbit` is `decide ((x >>> i) % 2 = 1)`).

-- TODO(floats-wave4): `Float32.of_long_round_odd` (Floats.v:1329) — needs
-- `IEEE754_extra.BofZ_round_odd` (IEEE754_extra.v:609, `IEEE754_extra_odd.lean`)
-- and `int_round_odd_plus` (above).  Intended statement:
--   theorem of_long_round_odd (n : Int) (conv_nan : Float → { x : Float32' // x.is_nan = true })
--       (h : 2 ^ 36 ≤ |n| ∧ |n| < 2 ^ 64) :
--       BofZ (prec := 24) (emax := 128) n =
--         Bconv conv_nan .mode_NE
--           (BofZ (prec := 53) (emax := 1024) ((n ||| (n &&& 2047 + 2047)) &&& (-2048)))
-- Proof: `rw [← int_round_odd_plus 11]`, `int_round_odd_le` bounds, `Bconv_BofZ`
-- (`integer_representable_n2p_wide 53 1024 _ 11`), then `BofZ_round_odd (p := 11)`.

/-- Floats.v `Float32.of_longu_double_1` (Floats.v:1350). -/
theorem of_longu_double_1 (n : Int64) (h : I64.unsigned n ≤ 2 ^ 53) :
    of_longu n = of_double (Float.of_longu n) := by
  have h0 := I64.unsigned_range n
  unfold of_longu of_double Float.to_single Float.of_longu
  symm
  exact Bconv_BofZ Float.to_single_nan _
    (Flocq.integer_representable_n 53 1024 _ ⟨by rw [two_pow_53]; omega, h⟩)

-- TODO(floats-wave4): `Float32.of_longu_double_2` (Floats.v:1359) — needs
-- `of_long_round_odd` (above, wave 4).  Intended statement:
--   theorem of_longu_double_2 (n : Int64) (h : 2 ^ 36 ≤ I64.unsigned n) :
--       of_longu n = of_double (Float.of_longu
--         (I64.and (I64.or n (I64.add (I64.and n (I64.repr 2047)) (I64.repr 2047)))
--                  (I64.repr (-2048))))
-- Proof: `unfold of_longu; rw [of_long_round_odd _ Float.to_single_nan ⟨h, …⟩]`,
-- then `congr 2` and the `Int64` bit identity `I64.unsigned (… &&& …) = (unsigned n ||| …) &&& -2048`
-- (`BitVec.toNat_and/or`, `I64.unsigned_repr` on the `2047` mask, `int_round_odd_le`
-- for the range).

/-- Floats.v `Float32.of_long_double_1` (Floats.v:1397). -/
theorem of_long_double_1 (n : Int64) (h : |I64.signed n| ≤ 2 ^ 53) :
    of_long n = of_double (Float.of_long n) := by
  have h' := abs_le.mp h
  unfold of_long of_double Float.to_single Float.of_long
  symm
  exact Bconv_BofZ Float.to_single_nan _
    (Flocq.integer_representable_n 53 1024 _ ⟨h'.1, h'.2⟩)

-- TODO(floats-wave4): `Float32.of_long_double_2` (Floats.v:1405) — needs
-- `of_long_round_odd` (above, wave 4).  Intended statement:
--   theorem of_long_double_2 (n : Int64) (h : 2 ^ 36 ≤ |I64.signed n|) :
--       of_long n = of_double (Float.of_long
--         (I64.and (I64.or n (I64.add (I64.and n (I64.repr 2047)) (I64.repr 2047)))
--                  (I64.repr (-2048))))
-- Proof: as `of_longu_double_2` with `I64.signed_repr` and the signed bit identity
-- (Coq: `Int64.bits_signed`, `eqmod_divides` on the low 11 bits).

end Float32'

end

end LCC
