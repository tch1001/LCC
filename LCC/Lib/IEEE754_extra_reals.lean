/-
  LCC — Lean C Compiler
  Port of the *real-valued* half of CompCert `lib/IEEE754_extra.v`:
  everything that `LCC/Lib/IEEE754_extra.lean` (the Mathlib-free kernel file)
  had to leave as TODO markers because it mentions `B2R`, `round`,
  `generic_format` or `Ztrunc`.

  Source of truth: /home/degen2/lcc/lib/IEEE754_extra.v (CompCert a354849),
  with Flocq 4.2.2 in /home/degen2/lcc/flocq.  Line numbers in the doc
  comments refer to that file.

  ## What this file relies on

  * `LCC/Flocq/Reals/BSN.lean` (wave 1 of the BinarySingleNaN port):
    `BinaryFloat.B2R`, `generic_format_B2R`, `B2R_Bsign_inj`,
    `abs_B2R_lt_emax`, `binary_normalize_correct`, `binary_overflow_correct`,
    `binary_round_aux_correct'`, `BofZ_correct`.
  * The reals substrate (`Generic_fmt`, `FLT`, `Round_NE`, `Bracket`,
    `CalcDiv`) for `round`/`generic_format`/`ZnearestE`/`Fdiv_core_correct`.

  It deliberately does **not** import the wave-2 arithmetic files
  (`BSN_Arith`, `BSN_DivSqrt`, `BSN_Compare`): every CompCert lemma whose Coq
  proof quotes `Bplus_correct`/`Bminus_correct`/`Bmult_correct`/
  `Bdiv_correct`/`Bcompare_correct` is left as a
  `-- PORTED(IEEE754_extra_reals2.lean)` note at the place where it belongs
  (a TODO until `IEEE754_extra_reals2.lean` landed).
  The one exception is `Bparse_correct`, whose Coq proof uses the *auxiliary*
  `Bdiv_correct_aux` (the `SFdiv_core_binary` + `binary_round_aux` core, not
  `Bdiv` itself): a private copy `SFdiv_core_round_correct` is proved here
  from `Fdiv_core_correct` + `binary_round_aux_correct'`.

  ## Adaptations (see also `docs/progress/Flocq-BSN.md` §2)

  * `prec`/`emax` are the kernel's `Nat` parameters; Coq's `Prec_gt_0`/
    `Prec_lt_emax` context is the `PrecGt0`/`PrecLtEmax` classes of BSN.lean.
    Coq's `2^emax - 2^(emax - prec)` (with `Z` subtraction in the exponent)
    is written `(2 : Int) ^ emax - 2 ^ (emax - prec)` with `Nat` subtraction,
    exactly as `IEEE754_extra.int_upper_bound_eq` already does; the two agree
    because `prec < emax`.
  * The exponent `p` of `integer_representable_n2p` & co. (Coq: `0 ≤ p`) is a
    `Nat`, so `2^p` is `(2 : Int) ^ p`.
  * `Zpos m` is `((m.toNat : Nat) : Int)`; `IZR n` is the coercion `(n : ℝ)`;
    `Z.ltb n 0` is `decide (n < 0)`.
  * CompCert states overflow branches with `B2FF`; the kernel's
    `binary_overflow` is a `SpecFloat`, so they are stated with `B2SF`
    (the `BofZ_correct` precedent of BSN.lean §11).
  * `Bparse_correct`'s overflow branch `B2FF (Bparse …) = F754_infinity false`
    is stated as `Bparse b m e = B754_infinity false` (which is stronger and
    is what the `B2FF` equation means on the payload-carrying type).
  * Coq's `Z.log2`/`Z.log2_up` are the kernel's `Zlog2`/`Zlog2_up`
    (`LCC/Lib/IEEE754_extra.lean`); their specifications are proved here from
    core Lean's `Nat.log2` lemmas.
-/

import LCC.Lib.IEEE754_extra
import LCC.Flocq.Reals.BSN
import LCC.Flocq.Reals.Round_NE
import LCC.Flocq.Reals.CalcDiv

namespace LCC.Flocq

noncomputable section

open Bracket

/-! ## Small bridges used throughout -/

/-- `bpow radix2` of a natural exponent is the cast of the integer power
    (Coq inlines `IZR_Zpower` everywhere). -/
private theorem bpow2_natCast (k : Nat) :
    bpow radix2 (k : Int) = (((2 : Int) ^ k : Int) : ℝ) := by
  rw [← IZR_Zpower radix2 (by positivity : (0 : Int) ≤ (k : Int)),
    Zpower_of_nonneg _ (by positivity)]
  simp [radix2]

/-- `Zpower radix2.val` of a natural exponent is the plain `Int` power. -/
private theorem Zpower2_natCast (k : Nat) :
    Zpower radix2.val (k : Int) = (2 : Int) ^ k := by
  rw [Zpower_of_nonneg _ (by positivity)]
  simp [radix2]

/-- `F2R ⟨n, 0⟩ = IZR n`. -/
private theorem F2R_exp0 (n : Int) : F2R (⟨n, 0⟩ : FlocqFloat radix2) = (n : ℝ) := by
  show (n : ℝ) * bpow radix2 0 = _
  rw [show bpow radix2 (0 : Int) = 1 from zpow_zero _, mul_one]

/-- `Rlt_bool (IZR n) 0 = Z.ltb n 0`. -/
private theorem Rlt_bool_IZR_0 (n : Int) : Rlt_bool ((n : Int) : ℝ) 0 = decide (n < 0) := by
  unfold Rlt_bool
  refine decide_eq_decide.mpr ⟨fun hh => ?_, fun hh => ?_⟩
  · exact_mod_cast hh
  · exact_mod_cast hh

/-- The `Rcompare (IZR n) 0` sign match that `binary_normalize_correct`
    produces, reduced to `Z.ltb n 0`. -/
private theorem sign_match_IZR (n : Int) (szero : Bool) (hz : n ≠ 0) :
    (match Rcompare ((n : Int) : ℝ) 0 with
      | .eq => szero | .lt => true | .gt => false) = decide (n < 0) := by
  rw [show (0 : ℝ) = ((0 : Int) : ℝ) by norm_num, Rcompare_IZR]
  unfold Zcompare
  by_cases h0 : n < 0
  · rw [if_pos h0, decide_eq_true h0]
  · rw [if_neg h0, decide_eq_false h0, if_neg hz]

namespace BinaryFloat

variable {prec emax : Nat}

/-! ## `Bsign_pos0` / `B2R_inj_pos0` — IEEE754_extra.v:64–86 -/

/-- `IEEE754_extra.Bsign_pos0` (IEEE754_extra.v:64). -/
theorem Bsign_pos0 (x : BinaryFloat prec emax) (h : x.is_finite_pos0 = true) :
    x.Bsign = Rlt_bool x.B2R 0 := by
  cases x with
  | B754_zero s =>
    cases s
    · rw [B2R_zero, Rlt_bool_false (le_refl _)]; rfl
    · exact Bool.noConfusion h
  | B754_infinity s => exact Bool.noConfusion h
  | B754_nan s pl hp => exact Bool.noConfusion h
  | B754_finite s m e hb =>
    have hm := Pos.toNat_pos m
    rw [B2R_finite]
    cases s
    · rw [Rlt_bool_false]
      · rfl
      · exact F2R_ge_0 radix2 _ (by show (0 : Int) ≤ cond_Zopp false _; simp [cond_Zopp])
    · rw [Rlt_bool_true]
      · rfl
      · exact F2R_lt_0 radix2 _ (by show cond_Zopp true _ < (0 : Int); simp [cond_Zopp]; omega)

/-- `IEEE754_extra.B2R_inj_pos0` (IEEE754_extra.v:75). -/
theorem B2R_inj_pos0 (x y : BinaryFloat prec emax)
    (hx : x.is_finite_pos0 = true) (hy : y.is_finite_pos0 = true)
    (h : x.B2R = y.B2R) : x = y := by
  refine B2R_Bsign_inj x y (is_finite_of_is_finite_pos0 x hx)
    (is_finite_of_is_finite_pos0 y hy) h ?_
  rw [Bsign_pos0 x hx, Bsign_pos0 y hy, h]

end BinaryFloat

/-! ## Integers that can be represented exactly — IEEE754_extra.v:117–201 -/

/-- `IEEE754_extra.integer_representable` (IEEE754_extra.v:117):
    `Z.abs n <= 2^emax - 2^(emax - prec) /\ generic_format radix2 fexp (IZR n)`. -/
def integer_representable (prec emax : Nat) (n : Int) : Prop :=
  |n| ≤ (2 : Int) ^ emax - 2 ^ (emax - prec) ∧
    generic_format radix2 (fexp prec emax) (n : ℝ)

/-- The `FLT_format` witness behind `integer_representable_n2p`'s second
    conjunct: `n * 2^p` with `|n| < 2^prec` and `emin ≤ p`. -/
private theorem generic_format_int_mul_pow2 (prec emax : Nat) [PrecGt0 prec]
    [PrecLtEmax prec emax] (n : Int) (p : Nat)
    (hn : |n| < (2 : Int) ^ prec) :
    generic_format radix2 (fexp prec emax) ((n * 2 ^ p : Int) : ℝ) := by
  have hp := PrecGt0.out (prec := prec)
  have hpe := PrecLtEmax.out (prec := prec) (emax := emax)
  refine generic_format_FLT radix2 (emin prec emax) ((prec : Nat) : Int) _
    ⟨⟨n, (p : Int)⟩, ?_, ?_, ?_⟩
  · show ((n * 2 ^ p : Int) : ℝ) = (n : ℝ) * bpow radix2 (p : Int)
    rw [bpow2_natCast]
    push_cast
    ring
  · show |n| < Zpower radix2.val (prec : Int)
    rw [Zpower2_natCast]
    exact hn
  · show emin prec emax ≤ (p : Int)
    unfold emin
    omega

/-- `IEEE754_extra.integer_representable_n2p` (IEEE754_extra.v:130). -/
theorem integer_representable_n2p (prec emax : Nat) [PrecGt0 prec] [PrecLtEmax prec emax]
    (n : Int) (p : Nat) (hn : -(2 : Int) ^ prec < n ∧ n < 2 ^ prec)
    (hp : (p : Int) ≤ (emax : Int) - (prec : Int)) :
    integer_representable prec emax (n * 2 ^ p) := by
  have hpe := PrecLtEmax.out (prec := prec) (emax := emax)
  refine ⟨?_, generic_format_int_mul_pow2 prec emax n p (abs_lt.mpr hn)⟩
  rw [abs_mul, abs_of_pos (by positivity : (0 : Int) < 2 ^ p),
    int_upper_bound_eq prec emax hpe.le]
  have h1 : |n| ≤ 2 ^ prec - 1 := by
    have := abs_lt.mpr hn
    omega
  have h2 : (2 : Int) ^ p ≤ 2 ^ (emax - prec) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  exact mul_le_mul h1 h2 (by positivity) (by omega)

/-- `IEEE754_extra.integer_representable_2p` (IEEE754_extra.v:146). -/
theorem integer_representable_2p (prec emax : Nat) [PrecGt0 prec] [PrecLtEmax prec emax]
    (p : Nat) (hp : (p : Int) ≤ (emax : Int) - 1) :
    integer_representable prec emax (2 ^ p) := by
  have hp0 := PrecGt0.out (prec := prec)
  have hpe := PrecLtEmax.out (prec := prec) (emax := emax)
  refine ⟨?_, ?_⟩
  · rw [abs_of_pos (by positivity : (0 : Int) < 2 ^ p)]
    have h1 : (2 : Int) ^ p ≤ 2 ^ (emax - 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have h2 : (2 : Int) ^ emax = 2 ^ (emax - 1) * 2 := by
      rw [← pow_succ]; congr 1; omega
    have h3 : (2 : Int) ^ (emax - prec) ≤ 2 ^ (emax - 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    omega
  · have := generic_format_int_mul_pow2 prec emax 1 p
      (by rw [abs_one]; exact one_lt_pow₀ (by norm_num) (by omega))
    rwa [one_mul] at this

/-- `IEEE754_extra.integer_representable_opp` (IEEE754_extra.v:165). -/
theorem integer_representable_opp (prec emax : Nat) (n : Int)
    (h : integer_representable prec emax n) : integer_representable prec emax (-n) := by
  obtain ⟨A, B⟩ := h
  refine ⟨by rwa [abs_neg], ?_⟩
  rw [Int.cast_neg]
  exact generic_format_opp radix2 _ _ B

/-- `IEEE754_extra.integer_representable_n2p_wide` (IEEE754_extra.v:172). -/
theorem integer_representable_n2p_wide (prec emax : Nat) [PrecGt0 prec] [PrecLtEmax prec emax]
    (n : Int) (p : Nat) (hn : -(2 : Int) ^ prec ≤ n ∧ n ≤ 2 ^ prec)
    (hp : (p : Int) < (emax : Int) - (prec : Int)) :
    integer_representable prec emax (n * 2 ^ p) := by
  have hp0 := PrecGt0.out (prec := prec)
  have hpe := PrecLtEmax.out (prec := prec) (emax := emax)
  by_cases h1 : n = 2 ^ prec
  · rw [h1, ← pow_add]
    exact integer_representable_2p prec emax (prec + p) (by push_cast; omega)
  by_cases h2 : n = -(2 ^ prec)
  · rw [h2, neg_mul, ← pow_add]
    exact integer_representable_opp prec emax _
      (integer_representable_2p prec emax (prec + p) (by push_cast; omega))
  · exact integer_representable_n2p prec emax n p
      ⟨lt_of_le_of_ne hn.1 (Ne.symm h2), lt_of_le_of_ne hn.2 h1⟩ (by omega)

/-- `IEEE754_extra.integer_representable_n` (IEEE754_extra.v:188). -/
theorem integer_representable_n (prec emax : Nat) [PrecGt0 prec] [PrecLtEmax prec emax]
    (n : Int) (hn : -(2 : Int) ^ prec ≤ n ∧ n ≤ 2 ^ prec) :
    integer_representable prec emax n := by
  have hpe := PrecLtEmax.out (prec := prec) (emax := emax)
  have := integer_representable_n2p_wide prec emax n 0 hn (by push_cast; omega)
  rwa [pow_zero, mul_one] at this

/-- `IEEE754_extra.round_int_no_overflow` (IEEE754_extra.v:196). -/
theorem round_int_no_overflow (prec emax : Nat) [PrecGt0 prec] [PrecLtEmax prec emax]
    (n : Int) (h : |n| ≤ (2 : Int) ^ emax - 2 ^ (emax - prec)) :
    |round radix2 (fexp prec emax) (round_mode .mode_NE) (n : ℝ)| < bpow radix2 (emax : Int) := by
  have hp0 := PrecGt0.out (prec := prec)
  have hpe := PrecLtEmax.out (prec := prec) (emax := emax)
  show |round radix2 (fexp prec emax) ZnearestE (n : ℝ)| < _
  rw [← round_NE_abs]
  have hbound : ((2 : Int) ^ emax - 2 ^ (emax - prec) : Int) =
      (2 ^ prec - 1) * 2 ^ (emax - prec) := int_upper_bound_eq prec emax hpe.le
  refine lt_of_le_of_lt (round_le_generic radix2 (fexp prec emax) ZnearestE _
    (((2 : Int) ^ emax - 2 ^ (emax - prec) : Int) : ℝ) ?_ ?_) ?_
  · rw [hbound]
    refine generic_format_int_mul_pow2 prec emax (2 ^ prec - 1) (emax - prec) ?_
    have : (0:Int) < 2 ^ prec := by positivity
    rw [abs_of_nonneg (by omega)]
    omega
  · rw [← Int.cast_abs]
    exact_mod_cast h
  · rw [bpow2_natCast]
    have : (0 : Int) < 2 ^ (emax - prec) := by positivity
    exact_mod_cast (by omega : (2 : Int) ^ emax - 2 ^ (emax - prec) < 2 ^ emax)

namespace BinaryFloat

variable {prec emax : Nat}

/-! ## `BofZ` — IEEE754_extra.v:206–290.  `BofZ_correct` is BSN.lean §11. -/

/-- `IEEE754_extra.BofZ_finite` (IEEE754_extra.v:236). -/
theorem BofZ_finite [PrecGt0 prec] [PrecLtEmax prec emax] (n : Int)
    (h : |n| ≤ (2 : Int) ^ emax - 2 ^ (emax - prec)) :
    (BofZ (prec := prec) (emax := emax) n).B2R
        = round radix2 (fexp prec emax) (round_mode .mode_NE) (n : ℝ) ∧
      (BofZ (prec := prec) (emax := emax) n).is_finite = true ∧
      (BofZ (prec := prec) (emax := emax) n).Bsign = decide (n < 0) := by
  have hc := BofZ_correct prec emax n
  rw [if_pos (Rlt_bool_true (round_int_no_overflow prec emax n h))] at hc
  exact hc

/-- `IEEE754_extra.BofZ_representable` (IEEE754_extra.v:247). -/
theorem BofZ_representable [PrecGt0 prec] [PrecLtEmax prec emax] (n : Int)
    (h : integer_representable prec emax n) :
    (BofZ (prec := prec) (emax := emax) n).B2R = (n : ℝ) ∧
      (BofZ (prec := prec) (emax := emax) n).is_finite = true ∧
      (BofZ (prec := prec) (emax := emax) n).Bsign = decide (n < 0) := by
  obtain ⟨P, Q⟩ := h
  obtain ⟨A, B, C⟩ := BofZ_finite (prec := prec) (emax := emax) n P
  refine ⟨?_, B, C⟩
  rw [A]
  exact round_generic radix2 (fexp prec emax) _ _ Q

/-- `IEEE754_extra.BofZ_exact` (IEEE754_extra.v:258). -/
theorem BofZ_exact [PrecGt0 prec] [PrecLtEmax prec emax] (n : Int)
    (h : -(2 : Int) ^ prec ≤ n ∧ n ≤ 2 ^ prec) :
    (BofZ (prec := prec) (emax := emax) n).B2R = (n : ℝ) ∧
      (BofZ (prec := prec) (emax := emax) n).is_finite = true ∧
      (BofZ (prec := prec) (emax := emax) n).Bsign = decide (n < 0) :=
  BofZ_representable n (integer_representable_n prec emax n h)

/-- `IEEE754_extra.BofZ_finite_pos0` (IEEE754_extra.v:268). -/
theorem BofZ_finite_pos0 [PrecGt0 prec] [PrecLtEmax prec emax] (n : Int)
    (h : |n| ≤ (2 : Int) ^ emax - 2 ^ (emax - prec)) :
    (BofZ (prec := prec) (emax := emax) n).is_finite_pos0 = true := by
  have hp0 := PrecGt0.out (prec := prec)
  have hpe := PrecLtEmax.out (prec := prec) (emax := emax)
  obtain ⟨A, B, C⟩ := BofZ_finite (prec := prec) (emax := emax) n h
  revert A B C
  generalize BofZ (prec := prec) (emax := emax) n = f
  intro A B C
  cases f with
  | B754_infinity s => exact Bool.noConfusion B
  | B754_nan s pl hp => exact Bool.noConfusion B
  | B754_finite s m e hb => rfl
  | B754_zero s =>
    show (!s) = true
    simp only [Bsign] at C
    rw [C, B2R_zero] at *
    by_cases hn : n < 0
    · exfalso
      -- `round n ≤ round (-1) = -1`, contradicting `round n = 0`
      have h1 : round radix2 (fexp prec emax) (round_mode .mode_NE) (n : ℝ) ≤ -1 := by
        have hrep : integer_representable prec emax (-1) := by
          have := integer_representable_opp prec emax _
            (integer_representable_2p prec emax 0 (by omega))
          simpa using this
        have := round_le_generic radix2 (fexp prec emax) (round_mode .mode_NE)
          (n : ℝ) (((-1 : Int)) : ℝ) hrep.2 (by exact_mod_cast (by omega : n ≤ -1))
        simpa using this
      rw [← A] at h1
      norm_num at h1
    · simp [hn]

/-- `IEEE754_extra.BofZ_finite_equal` (IEEE754_extra.v:288). -/
theorem BofZ_finite_equal [PrecGt0 prec] [PrecLtEmax prec emax] (x y : Int)
    (hx : |x| ≤ (2 : Int) ^ emax - 2 ^ (emax - prec))
    (hy : |y| ≤ (2 : Int) ^ emax - 2 ^ (emax - prec))
    (h : (BofZ (prec := prec) (emax := emax) x).B2R = (BofZ (prec := prec) (emax := emax) y).B2R) :
    BofZ (prec := prec) (emax := emax) x = BofZ y :=
  B2R_inj_pos0 _ _ (BofZ_finite_pos0 x hx) (BofZ_finite_pos0 y hy) h

-- PORTED(IEEE754_extra_reals2.lean): `IEEE754_extra.BofZ_plus` (IEEE754_extra.v:300),
-- `BofZ_minus` (:331), `BofZ_mult` (:365), `BofZ_mult_2p` (:412) are proved from
-- `Bplus_correct`/`Bminus_correct`/`Bmult_correct` (wave 2, `BSN_Arith.lean`) +
-- `BofZ_representable`/`BofZ_correct` + `B2R_Bsign_inj`; port them once
-- `BSN_Arith.lean` lands (their statements are direct: `Bplus nan mode_NE
-- (BofZ p) (BofZ q) = BofZ (p + q)` under `integer_representable p/q`).

-- PORTED(IEEE754_extra_odd.lean): `IEEE754_extra.round_odd_flt` (:492), `round_odd_fix`
-- (:507), `Zrnd_odd_int` (:546), `BofZ_round_odd` (:610) need Flocq's
-- `Round_odd.v` (`Zrnd_odd`, `valid_rnd_odd`, `round_N_odd`), which has no
-- LCC port yet (`LCC/Flocq/Reals/` has no `Round_odd.lean`).

end BinaryFloat

namespace BinaryFloat

variable {prec emax : Nat}

/-! ## Conversion from a FP number to an integer — IEEE754_extra.v:673–847 -/

/-- The inline `EQ` of Coq's `ZofB_correct`:
    `Ztrunc (cond_Ropp s x) = cond_Zopp s (Ztrunc x)`. -/
private theorem Ztrunc_cond_Ropp (s : Bool) (x : ℝ) :
    Ztrunc (cond_Ropp s x) = cond_Zopp s (Ztrunc x) := by
  cases s
  · rfl
  · show Ztrunc (-x) = -(Ztrunc x)
    exact Ztrunc_opp x

/-- `IEEE754_extra.ZofB_correct` (IEEE754_extra.v:682). -/
theorem ZofB_correct (f : BinaryFloat prec emax) :
    ZofB f = if f.is_finite then some (Ztrunc f.B2R) else none := by
  cases f with
  | B754_zero s =>
    simp only [ZofB, is_finite, if_true, B2R_zero]
    rw [show (0 : ℝ) = ((0 : Int) : ℝ) by norm_num, Ztrunc_IZR]
  | B754_infinity s => rfl
  | B754_nan s pl hp => rfl
  | B754_finite s m e hb =>
    simp only [ZofB, is_finite, if_true, B2R_finite]
    have hm := Pos.toNat_pos m
    by_cases he : e = 0
    · subst he
      rw [if_pos rfl, F2R_exp0, Ztrunc_IZR]
    · rw [if_neg he]
      by_cases hpos : 0 < e
      · rw [if_pos hpos]
        congr 1
        have hb : bpow radix2 e = (((2 : Int) ^ e.toNat : Int) : ℝ) := by
          conv_lhs => rw [show e = ((e.toNat : Nat) : Int) by omega]
          exact bpow2_natCast _
        have : F2R (⟨cond_Zopp s ((m.toNat : Nat) : Int), e⟩ : FlocqFloat radix2)
            = ((cond_Zopp s ((m.toNat : Nat) : Int) * 2 ^ e.toNat : Int) : ℝ) := by
          show (cond_Zopp s ((m.toNat : Nat) : Int) : ℝ) * bpow radix2 e = _
          rw [hb]
          push_cast
          ring
        rw [this, Ztrunc_IZR]
      · rw [if_neg hpos]
        congr 1
        have hb : bpow radix2 e = ((((2 : Int) ^ (-e).toNat : Int)) : ℝ)⁻¹ := by
          conv_lhs => rw [show e = -(((-e).toNat : Nat) : Int) by omega]
          rw [bpow_opp, bpow2_natCast]
        have : F2R (⟨cond_Zopp s ((m.toNat : Nat) : Int), e⟩ : FlocqFloat radix2)
            = cond_Ropp s ((((m.toNat : Nat) : Int) : ℝ)
                / ((((2 : Int) ^ (-e).toNat : Int)) : ℝ)) := by
          show (cond_Zopp s ((m.toNat : Nat) : Int) : ℝ) * bpow radix2 e = _
          rw [IZR_cond_Zopp, ← cond_Ropp_mult_l, hb, div_eq_mul_inv]
        rw [this, Ztrunc_cond_Ropp, Ztrunc_div _ _ (by positivity),
          Int.tdiv_eq_ediv_of_nonneg (by omega)]

/-- `IEEE754_extra.Ztrunc_range_pos` (IEEE754_extra.v:703). -/
theorem Ztrunc_range_pos (x : ℝ) (h : 0 < Ztrunc x) :
    ((Ztrunc x : Int) : ℝ) ≤ x ∧ x < ((Ztrunc x + 1 : Int) : ℝ) := by
  have hx : 0 ≤ x := by
    by_contra hneg
    replace hneg := not_le.mp hneg
    have : Ztrunc x = Zceil x := Ztrunc_ceil hneg.le
    rw [this] at h
    have : Zceil x ≤ 0 := Int.ceil_nonpos.mpr hneg.le
    omega
  rw [Ztrunc_floor hx]
  refine ⟨Zfloor_lb x, ?_⟩
  push_cast
  exact Zfloor_ub x

/-- `IEEE754_extra.Ztrunc_range_zero` (IEEE754_extra.v:720). -/
theorem Ztrunc_range_zero (x : ℝ) (h : Ztrunc x = 0) : -1 < x ∧ x < 1 := by
  by_cases hx : 0 ≤ x
  · rw [Ztrunc_floor hx] at h
    have := (Int.floor_eq_iff.mp h)
    push_cast at this
    constructor <;> linarith [this.1, this.2]
  · replace hx := not_le.mp hx
    rw [Ztrunc_ceil hx.le] at h
    have := (Int.ceil_eq_iff.mp h)
    push_cast at this
    constructor <;> linarith [this.1, this.2]

/-- `IEEE754_extra.ZofB_range_pos` (IEEE754_extra.v:739). -/
theorem ZofB_range_pos (f : BinaryFloat prec emax) (n : Int) (h : ZofB f = some n)
    (hn : 0 < n) : (n : ℝ) ≤ f.B2R ∧ f.B2R < ((n + 1 : Int) : ℝ) := by
  rw [ZofB_correct] at h
  split at h
  · have hn' := Option.some.inj h
    subst hn'
    exact Ztrunc_range_pos _ hn
  · simp at h

/-- `IEEE754_extra.ZofB_range_neg` (IEEE754_extra.v:746). -/
theorem ZofB_range_neg (f : BinaryFloat prec emax) (n : Int) (h : ZofB f = some n)
    (hn : n < 0) : ((n - 1 : Int) : ℝ) < f.B2R ∧ f.B2R ≤ (n : ℝ) := by
  rw [ZofB_correct] at h
  split at h
  · have hn' := Option.some.inj h
    subst hn'
    have A := Ztrunc_range_pos (-f.B2R) (by rw [Ztrunc_opp]; omega)
    rw [Ztrunc_opp] at A
    obtain ⟨B, C⟩ := A
    push_cast at B C ⊢
    constructor <;> linarith
  · simp at h

/-- `IEEE754_extra.ZofB_range_zero` (IEEE754_extra.v:760). -/
theorem ZofB_range_zero (f : BinaryFloat prec emax) (h : ZofB f = some 0) :
    -1 < f.B2R ∧ f.B2R < 1 := by
  rw [ZofB_correct] at h
  split at h
  · exact Ztrunc_range_zero _ (Option.some.inj h)
  · simp at h

/-- `IEEE754_extra.ZofB_range_nonneg` (IEEE754_extra.v:767). -/
theorem ZofB_range_nonneg (f : BinaryFloat prec emax) (n : Int) (h : ZofB f = some n)
    (hn : 0 ≤ n) : -1 < f.B2R ∧ f.B2R < ((n + 1 : Int) : ℝ) := by
  by_cases hz : n = 0
  · subst hz
    have := ZofB_range_zero f h
    push_cast
    exact ⟨this.1, by linarith [this.2]⟩
  · obtain ⟨A, B⟩ := ZofB_range_pos f n h (by omega)
    refine ⟨?_, B⟩
    have : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith

/-- `IEEE754_extra.ZofBofZ_exact` (IEEE754_extra.v:779). -/
theorem ZofBofZ_exact [PrecGt0 prec] [PrecLtEmax prec emax] (n : Int)
    (h : integer_representable prec emax n) :
    ZofB (BofZ (prec := prec) (emax := emax) n) = some n := by
  obtain ⟨A, B, C⟩ := BofZ_representable (prec := prec) (emax := emax) n h
  rw [ZofB_correct, if_pos B, A, Ztrunc_IZR]

/-- `IEEE754_extra.Zfloor_minus` (IEEE754_extra.v:788). -/
theorem Zfloor_minus (x : ℝ) (n : Int) : Zfloor (x - (n : ℝ)) = Zfloor x - n :=
  Int.floor_sub_intCast x n

-- PORTED(IEEE754_extra_reals2.lean): `IEEE754_extra.ZofB_minus` (IEEE754_extra.v:797) and
-- `ZofB_range_minus` (:842) need `Bminus_correct` (wave 2, `BSN_Arith.lean`)
-- and `Sterbenz.sterbenz_aux`; everything else they use (`ZofB_range_nonneg`,
-- `integer_representable_n`, `BofZ_exact`, `Zfloor_minus`, `Ztrunc_floor`,
-- `ZofB_range_inversion`) is available here.

/-- `IEEE754_extra.ZofB_range_correct` (IEEE754_extra.v:821).
    (`Z.leb` is `decide`; the `let n := Ztrunc (B2R f)` is inlined.) -/
theorem ZofB_range_correct (f : BinaryFloat prec emax) (zmin zmax : Int) :
    ZofB_range f zmin zmax =
      if f.is_finite && decide (zmin ≤ Ztrunc f.B2R) && decide (Ztrunc f.B2R ≤ zmax)
      then some (Ztrunc f.B2R) else none := by
  unfold ZofB_range
  rw [ZofB_correct]
  cases f.is_finite <;> simp

/-! ## `Bexact_inverse` — IEEE754_extra.v:1010 -/

/-- `B2R` of a float with the mantissa `Bexact_inverse_mantissa prec`:
    it is `± 2^(prec - 1 + e)` (the inline `Bexact_inverse_mantissa_value`
    rewriting of Coq's `Bexact_inverse_correct`). -/
private theorem B2R_Bexact_inverse_mantissa [PrecGt0 prec] (s : Bool) (e : Int) (hb) :
    (BinaryFloat.B754_finite s (Bexact_inverse_mantissa prec) e hb : BinaryFloat prec emax).B2R
      = cond_Ropp s (bpow radix2 ((prec : Int) - 1 + e)) := by
  have hp := PrecGt0.out (prec := prec)
  rw [B2R_finite]
  show (cond_Zopp s (((Bexact_inverse_mantissa prec).toNat : Nat) : Int) : ℝ) * bpow radix2 e = _
  rw [IZR_cond_Zopp, ← cond_Ropp_mult_l, Bexact_inverse_mantissa_value]
  congr 1
  rw [bpow_plus, show ((prec : Int) - 1) = ((prec - 1 : Nat) : Int) by omega, bpow2_natCast]
  push_cast
  rfl

/-- `IEEE754_extra.Bexact_inverse_correct` (IEEE754_extra.v:1010), completing
    `IEEE754_extra.Bexact_inverse_correct_finite_sign` of
    `LCC/Lib/IEEE754_extra.lean` with the two real-valued conjuncts. -/
theorem Bexact_inverse_correct [PrecGt0 prec] (f f' : BinaryFloat prec emax)
    (h : Bexact_inverse f = some f') :
    f.is_finite_strict = true ∧ f'.is_finite_strict = true ∧
      f'.B2R = (f.B2R)⁻¹ ∧ f.B2R ≠ 0 ∧ f'.Bsign = f.Bsign := by
  obtain ⟨A, B, C⟩ := Bexact_inverse_correct_finite_sign f f' h
  refine ⟨A, B, ?_, ?_, C⟩ <;>
  · cases f with
    | B754_zero _ => simp [Bexact_inverse] at h
    | B754_infinity _ => simp [Bexact_inverse] at h
    | B754_nan _ _ _ => simp [Bexact_inverse] at h
    | B754_finite s m e hb =>
      simp only [Bexact_inverse] at h
      by_cases hm : m = Bexact_inverse_mantissa prec
      · rw [if_pos hm] at h
        subst hm
        by_cases hbd : bounded prec emax (Bexact_inverse_mantissa prec)
            (-e - ((prec : Int) - 1) * 2) = true
        · rw [dif_pos hbd] at h
          have hf := Option.some.inj h
          subst hf
          simp only [B2R_Bexact_inverse_mantissa]
          first
            | (rw [show (prec : Int) - 1 + (-e - ((prec : Int) - 1) * 2)
                    = -((prec : Int) - 1 + e) by ring, bpow_opp]
               cases s <;> simp [cond_Ropp])
            | (cases s <;> simp [cond_Ropp, (bpow_gt_0 radix2 _).ne'])
        · rw [dif_neg hbd] at h; simp at h
      · rw [if_neg hm] at h; simp at h

-- PORTED(IEEE754_extra_reals2.lean): `IEEE754_extra.Bdiv_mult_inverse` (IEEE754_extra.v:1037)
-- needs `Bdiv_correct` (wave 2, `BSN_DivSqrt.lean`) and `Bmult_correct`
-- (`BSN_Arith.lean`); `IEEE754_extra.Bmult2_Bplus` (:919) needs
-- `Bplus_correct` + `Bmult_correct`.  Both then close with `B2R_Bsign_inj`
-- and `Bexact_inverse_correct`/`BofZ_representable` from this file.

end BinaryFloat

/-! ## Section `Conversions` / `Compose_Conversions` — IEEE754_extra.v:1301–1492 -/

namespace BinaryFloat

/-- Lean-only: `B2SF` is injective on non-NaN floats (Coq's `B2FF_inj`,
    which is what CompCert uses to close the overflow branches; `B2SF`
    forgets the NaN payload, hence the hypothesis). -/
private theorem B2SF_inj_of_not_nan {prec emax : Nat} (x y : BinaryFloat prec emax)
    (hx : x.is_nan = false) (h : x.B2SF = y.B2SF) : x = y := by
  cases x <;> cases y <;> simp_all [B2SF, is_nan]

/-- `IEEE754_extra.Bconv_correct` (IEEE754_extra.v:1326).
    Overflow branch stated with `B2SF` (see the header). -/
theorem Bconv_correct {prec1 emax1 prec2 emax2 : Nat} [PrecGt0 prec2] [PrecLtEmax prec2 emax2]
    (conv_nan : BinaryFloat prec1 emax1 → { x : BinaryFloat prec2 emax2 // x.is_nan = true })
    (m : Mode) (f : BinaryFloat prec1 emax1) (hf : f.is_finite = true) :
    (if Rlt_bool |round radix2 (fexp prec2 emax2) (round_mode m) f.B2R|
          (bpow radix2 (emax2 : Int)) then
      (Bconv conv_nan m f).B2R = round radix2 (fexp prec2 emax2) (round_mode m) f.B2R ∧
        (Bconv conv_nan m f).is_finite = true ∧
        (Bconv conv_nan m f).Bsign = f.Bsign
    else (Bconv conv_nan m f).B2SF = binary_overflow prec2 emax2 m f.Bsign) := by
  cases f with
  | B754_infinity s => exact Bool.noConfusion hf
  | B754_nan s pl hp => exact Bool.noConfusion hf
  | B754_zero s =>
    simp only [Bconv, B2R_zero]
    rw [round_0, abs_zero, if_pos (Rlt_bool_true (bpow_gt_0 _ _))]
    exact ⟨rfl, rfl, rfl⟩
  | B754_finite s mf e hb =>
    have hm := Pos.toNat_pos mf
    have hc := binary_normalize_correct prec2 emax2 m (cond_Zopp s ((mf.toNat : Nat) : Int)) e s
    simp only [Bconv, B2R_finite]
    have hpos : (0 : Int) < ((mf.toNat : Nat) : Int) := by omega
    split at hc
    · rename_i hcond
      rw [if_pos hcond]
      refine ⟨hc.1, hc.2.1, ?_⟩
      rw [hc.2.2]
      cases s
      · rw [Rcompare_Gt (F2R_gt_0 radix2 _ (by simpa [cond_Zopp] using hpos))]; rfl
      · rw [Rcompare_Lt (F2R_lt_0 radix2 _ (by simp [cond_Zopp]; omega))]; rfl
    · rename_i hcond
      rw [if_neg hcond, hc]
      congr 1
      cases s
      · exact Rlt_bool_false (F2R_ge_0 radix2 _ (by simpa [cond_Zopp] using hpos.le))
      · exact Rlt_bool_true (F2R_lt_0 radix2 _ (by simp [cond_Zopp]; omega))

/-- `IEEE754_extra.Bconv_widen_exact` (IEEE754_extra.v:1350). -/
theorem Bconv_widen_exact {prec1 emax1 prec2 emax2 : Nat} [PrecGt0 prec1] [PrecGt0 prec2]
    [PrecLtEmax prec2 emax2] (hprec : prec1 ≤ prec2) (hemax : emax1 ≤ emax2)
    (conv_nan : BinaryFloat prec1 emax1 → { x : BinaryFloat prec2 emax2 // x.is_nan = true })
    (m : Mode) (f : BinaryFloat prec1 emax1) (hf : f.is_finite = true) :
    (Bconv conv_nan m f).B2R = f.B2R ∧
      (Bconv conv_nan m f).is_finite = true ∧
      (Bconv conv_nan m f).Bsign = f.Bsign := by
  have LT : |f.B2R| < bpow radix2 (emax2 : Int) :=
    lt_of_lt_of_le (abs_B2R_lt_emax f) (bpow_le radix2 (by omega))
  have EQ : round radix2 (fexp prec2 emax2) (round_mode m) f.B2R = f.B2R := by
    refine round_generic radix2 _ _ _ ?_
    refine generic_inclusion_le radix2 (fexp prec1 emax1) (fexp prec2 emax2) (emax2 : Int)
      (fun e _ => ?_) f.B2R LT.le (generic_format_B2R f)
    unfold fexp emin
    omega
  have hc := Bconv_correct conv_nan m f hf
  rw [EQ, if_pos (Rlt_bool_true LT)] at hc
  exact hc

/-- `IEEE754_extra.Bconv_BofZ` (IEEE754_extra.v:1378). -/
theorem Bconv_BofZ {prec1 emax1 prec2 emax2 : Nat}
    [PrecGt0 prec1] [PrecLtEmax prec1 emax1] [PrecGt0 prec2] [PrecLtEmax prec2 emax2]
    (conv_nan : BinaryFloat prec1 emax1 → { x : BinaryFloat prec2 emax2 // x.is_nan = true })
    (n : Int) (h : integer_representable prec1 emax1 n) :
    Bconv conv_nan .mode_NE (BofZ (prec := prec1) (emax := emax1) n)
      = BofZ (prec := prec2) (emax := emax2) n := by
  obtain ⟨A, B, C⟩ := BofZ_representable (prec := prec1) (emax := emax1) n h
  have hc := Bconv_correct conv_nan .mode_NE (BofZ (prec := prec1) (emax := emax1) n) B
  rw [A, C] at hc
  have hz := BofZ_correct prec2 emax2 n
  by_cases hcond : Rlt_bool |round radix2 (fexp prec2 emax2) (round_mode .mode_NE) (n : ℝ)|
      (bpow radix2 (emax2 : Int)) = true
  · rw [if_pos hcond] at hc hz
    exact B2R_Bsign_inj _ _ hc.2.1 hz.2.1 (hc.1.trans hz.1.symm) (hc.2.2.trans hz.2.2.symm)
  · rw [if_neg hcond] at hc hz
    refine B2SF_inj_of_not_nan _ _ ?_ (hc.trans hz.symm)
    rw [← is_nan_B2SF, hc]
    exact is_nan_binary_overflow prec2 emax2 _ _

/-- `IEEE754_extra.ZofB_Bconv` (IEEE754_extra.v:1405). -/
theorem ZofB_Bconv {prec1 emax1 prec2 emax2 : Nat} [PrecGt0 prec1] [PrecGt0 prec2]
    [PrecLtEmax prec2 emax2] (hprec : prec1 ≤ prec2) (hemax : emax1 ≤ emax2)
    (conv_nan : BinaryFloat prec1 emax1 → { x : BinaryFloat prec2 emax2 // x.is_nan = true })
    (m : Mode) (f : BinaryFloat prec1 emax1) (n : Int) (h : ZofB f = some n) :
    ZofB (Bconv conv_nan m f) = some n := by
  rw [ZofB_correct] at h
  split at h
  · rename_i hfin
    obtain ⟨A, B, C⟩ := Bconv_widen_exact hprec hemax conv_nan m f hfin
    rw [ZofB_correct, if_pos B, A]
    exact h
  · simp at h

/-- `IEEE754_extra.ZofB_range_Bconv` (IEEE754_extra.v:1415). -/
theorem ZofB_range_Bconv {prec1 emax1 prec2 emax2 : Nat} [PrecGt0 prec1] [PrecGt0 prec2]
    [PrecLtEmax prec2 emax2] (min1 max1 min2 max2 : Int)
    (hprec : prec1 ≤ prec2) (hemax : emax1 ≤ emax2) (hmin : min2 ≤ min1) (hmax : max1 ≤ max2)
    (conv_nan : BinaryFloat prec1 emax1 → { x : BinaryFloat prec2 emax2 // x.is_nan = true })
    (m : Mode) (f : BinaryFloat prec1 emax1) (n : Int)
    (h : ZofB_range f min1 max1 = some n) :
    ZofB_range (Bconv conv_nan m f) min2 max2 = some n := by
  obtain ⟨A, B, C⟩ := ZofB_range_inversion f min1 max1 n h
  exact ZofB_range_intro _ _ _ _ (ZofB_Bconv hprec hemax conv_nan m f n C) (by omega) (by omega)

-- PORTED(IEEE754_extra_reals2.lean): `IEEE754_extra.Bcompare_Bconv_widen` (IEEE754_extra.v:1430)
-- needs `Bcompare_correct` (wave 2, `BSN_Compare.lean`); its finite case is
-- `Bconv_widen_exact` (above) + `Bcompare_correct` twice, the rest is a
-- structural case analysis on the NaN handlers.

/-- `IEEE754_extra.Bconv_narrow_widen` (IEEE754_extra.v:1471). -/
theorem Bconv_narrow_widen {prec1 emax1 prec2 emax2 : Nat}
    [PrecGt0 prec1] [PrecLtEmax prec1 emax1] [PrecGt0 prec2] [PrecLtEmax prec2 emax2]
    (hprec : prec1 ≤ prec2) (hemax : emax1 ≤ emax2)
    (narrow_nan : BinaryFloat prec2 emax2 → { x : BinaryFloat prec1 emax1 // x.is_nan = true })
    (widen_nan : BinaryFloat prec1 emax1 → { x : BinaryFloat prec2 emax2 // x.is_nan = true })
    (m : Mode) (f : BinaryFloat prec1 emax1) (hnan : f.is_nan = false) :
    Bconv narrow_nan m (Bconv widen_nan m f) = f := by
  by_cases hfin : f.is_finite = true
  · have EQ : round radix2 (fexp prec1 emax1) (round_mode m) f.B2R = f.B2R :=
      round_generic radix2 _ _ _ (generic_format_B2R f)
    obtain ⟨A, B, C⟩ := Bconv_widen_exact hprec hemax widen_nan m f hfin
    have hc := Bconv_correct narrow_nan m (Bconv widen_nan m f) B
    rw [A, C, EQ, if_pos (Rlt_bool_true (abs_B2R_lt_emax f))] at hc
    exact B2R_Bsign_inj _ _ hc.2.1 hfin hc.1 hc.2.2
  · cases f with
    | B754_infinity s => rfl
    | B754_nan s pl hp => exact absurd hnan (by simp [is_nan])
    | B754_zero s => exact absurd rfl hfin
    | B754_finite s mf e hb => exact absurd rfl hfin

end BinaryFloat

/-! ## Conversion from scientific notation — IEEE754_extra.v:1083–1300 -/

/-- `Zpower radix2.val` of a nonnegative exponent as an `Int` power. -/
private theorem Zpower2_eq (e : Int) (he : 0 ≤ e) : Zpower radix2.val e = (2 : Int) ^ e.toNat := by
  rw [Zpower_of_nonneg _ he]
  rfl

/-- Coq stdlib `Z.log2_nonneg`. -/
private theorem Zlog2_nonneg (n : Int) : 0 ≤ Zlog2 n := by
  unfold Zlog2
  split <;> positivity

/-- Coq stdlib `Z.log2_spec`: `0 < n → 2^(log2 n) ≤ n < 2^(log2 n + 1)`. -/
private theorem Zlog2_spec (n : Int) (hn : 0 < n) :
    Zpower radix2.val (Zlog2 n) ≤ n ∧ n < Zpower radix2.val (Zlog2 n + 1) := by
  unfold Zlog2
  rw [if_neg (by omega)]
  have hk : ((n.toNat : Nat) : Int) = n := Int.toNat_of_nonneg hn.le
  have hk0 : n.toNat ≠ 0 := by omega
  rw [Zpower2_natCast, show ((Nat.log2 n.toNat : Nat) : Int) + 1
      = ((Nat.log2 n.toNat + 1 : Nat) : Int) by push_cast; ring, Zpower2_natCast, ← hk]
  exact ⟨by exact_mod_cast Nat.log2_self_le hk0, by exact_mod_cast Nat.lt_log2_self⟩

/-- Coq stdlib `Z.log2_up_nonneg`. -/
private theorem Zlog2_up_nonneg (n : Int) : 0 ≤ Zlog2_up n := by
  unfold Zlog2_up
  split
  · exact le_refl _
  · have := Zlog2_nonneg (n - 1); omega

/-- The upper half of Coq stdlib `Z.log2_up_spec`, extended to `n = 1`
    (the case split of Coq's `round_integer_underflow`): `0 < n → n ≤ 2^(log2_up n)`. -/
private theorem Zlog2_up_le (n : Int) (hn : 0 < n) : n ≤ Zpower radix2.val (Zlog2_up n) := by
  unfold Zlog2_up
  by_cases h1 : n ≤ 1
  · rw [if_pos h1, Zpower2_eq 0 (le_refl _)]
    simpa using h1
  · rw [if_neg h1]
    have := (Zlog2_spec (n - 1) (by omega)).2
    omega

/-- `IEEE754_extra.Zpower_log` (IEEE754_extra.v:1141). -/
theorem Zpower_log (base : Radix) (n : Int) (hn : 0 < n) :
    Zpower radix2.val (n * Zlog2 base.val) ≤ Zpower base.val n ∧
      Zpower base.val n ≤ Zpower radix2.val (n * Zlog2_up base.val) := by
  have hb := radix_gt_1 base
  obtain ⟨D, _⟩ := Zlog2_spec base.val (by omega)
  have F := Zlog2_up_le base.val (by omega)
  have hL := Zlog2_nonneg base.val
  have hU := Zlog2_up_nonneg base.val
  have hk : ((n.toNat : Nat) : Int) = n := Int.toNat_of_nonneg hn.le
  rw [Zpower2_eq _ hL] at D
  rw [Zpower2_eq _ hU] at F
  rw [Zpower2_eq _ (mul_nonneg hn.le hL), Zpower2_eq _ (mul_nonneg hn.le hU),
    Zpower_of_nonneg _ hn.le,
    show (n * Zlog2 base.val).toNat = (Zlog2 base.val).toNat * n.toNat by
      rw [mul_comm, Int.toNat_mul hL hn.le],
    show (n * Zlog2_up base.val).toNat = (Zlog2_up base.val).toNat * n.toNat by
      rw [mul_comm, Int.toNat_mul hU hn.le],
    pow_mul, pow_mul]
  exact ⟨pow_le_pow_left₀ (by positivity) D _, pow_le_pow_left₀ (by omega) F _⟩

/-- `IEEE754_extra.bpow_log_pos` (IEEE754_extra.v:1157). -/
theorem bpow_log_pos (base : Radix) (n : Int) (hn : 0 < n) :
    bpow radix2 (n * Zlog2 base.val) ≤ bpow base n := by
  rw [← IZR_Zpower radix2 (mul_nonneg hn.le (Zlog2_nonneg _)), ← IZR_Zpower base hn.le]
  exact_mod_cast (Zpower_log base n hn).1

/-- `IEEE754_extra.bpow_log_neg` (IEEE754_extra.v:1167). -/
theorem bpow_log_neg (base : Radix) (n : Int) (hn : n < 0) :
    bpow base n ≤ bpow radix2 (n * Zlog2 base.val) := by
  have h := bpow_log_pos base (-n) (by omega)
  have e1 : bpow base n = (bpow base (-n))⁻¹ := by rw [← bpow_opp, neg_neg]
  have e2 : bpow radix2 (n * Zlog2 base.val) = (bpow radix2 (-n * Zlog2 base.val))⁻¹ := by
    rw [← bpow_opp, neg_mul, neg_neg]
  rw [e1, e2]
  exact inv_anti₀ (bpow_gt_0 _ _) h

/-- `IEEE754_extra.round_integer_overflow` (IEEE754_extra.v:1179). -/
theorem round_integer_overflow (prec emax : Nat) [PrecGt0 prec] [PrecLtEmax prec emax]
    (base : Radix) (e : Int) (m : Pos) (he : 0 < e) (h : (emax : Int) ≤ e * Zlog2 base.val) :
    bpow radix2 (emax : Int) ≤
      round radix2 (fexp prec emax) (round_mode .mode_NE)
        ((((m.toNat : Nat) : Int) : ℝ) * bpow base e) := by
  have hp0 := PrecGt0.out (prec := prec)
  have hpe := PrecLtEmax.out (prec := prec) (emax := emax)
  have hgen : generic_format radix2 (fexp prec emax) (bpow radix2 (emax : Int)) :=
    generic_format_FLT_bpow radix2 (emin prec emax) ((prec : Nat) : Int) (emax : Int)
      (by unfold emin; omega)
  refine round_ge_generic radix2 _ _ _ _ hgen ?_
  have h1 : (1 : ℝ) ≤ (((m.toNat : Nat) : Int) : ℝ) := by
    have : (1 : Int) ≤ ((m.toNat : Nat) : Int) := by have := Pos.toNat_pos m; omega
    exact_mod_cast this
  have h2 : bpow radix2 (emax : Int) ≤ bpow base e :=
    le_trans (bpow_le radix2 h) (bpow_log_pos base e he)
  calc bpow radix2 (emax : Int) = 1 * bpow radix2 (emax : Int) := (one_mul _).symm
    _ ≤ (((m.toNat : Nat) : Int) : ℝ) * bpow base e :=
        mul_le_mul h1 h2 (bpow_ge_0 _ _) (by linarith)

/-- `IEEE754_extra.round_NE_underflows` (IEEE754_extra.v:1199). -/
theorem round_NE_underflows (prec emax : Nat) [PrecGt0 prec] [PrecLtEmax prec emax]
    (x : ℝ) (h : 0 ≤ x ∧ x ≤ bpow radix2 (emin prec emax - 1)) :
    round radix2 (fexp prec emax) (round_mode .mode_NE) x = 0 := by
  have hp0 := PrecGt0.out (prec := prec)
  have A : round radix2 (fexp prec emax) (round_mode .mode_NE)
      (bpow radix2 (emin prec emax - 1)) = 0 := by
    have E : cexp radix2 (fexp prec emax) (bpow radix2 (emin prec emax - 1)) = emin prec emax := by
      unfold cexp
      rw [mag_bpow]
      unfold fexp
      omega
    have P : bpow radix2 (emin prec emax - 1) * bpow radix2 (-(emin prec emax)) = 1 / 2 := by
      rw [← bpow_plus, show emin prec emax - 1 + -(emin prec emax) = -1 by ring, bpow_opp, bpow_1]
      norm_num [radix2]
    show F2R (⟨ZnearestE (scaled_mantissa radix2 (fexp prec emax) (bpow radix2 (emin prec emax - 1))),
      cexp radix2 (fexp prec emax) (bpow radix2 (emin prec emax - 1))⟩ : FlocqFloat radix2) = 0
    unfold scaled_mantissa
    rw [E, P]
    have F : ZnearestE (1 / 2 : ℝ) = 0 := by
      unfold ZnearestE Znearest
      have hf : Zfloor (1 / 2 : ℝ) = 0 := by
        unfold Zfloor
        rw [Int.floor_eq_iff]
        norm_num
      rw [hf, Rcompare_Eq (by norm_num)]
      simp
    rw [F, F2R_0]
  refine le_antisymm ?_ ?_
  · rw [← A]
    exact round_le radix2 (fexp prec emax) (round_mode .mode_NE) x _ h.2
  · rw [← round_0 radix2 (fexp prec emax) (round_mode .mode_NE)]
    exact round_le radix2 (fexp prec emax) (round_mode .mode_NE) 0 x h.1

/-- `IEEE754_extra.round_integer_underflow` (IEEE754_extra.v:1227). -/
theorem round_integer_underflow (prec emax : Nat) [PrecGt0 prec] [PrecLtEmax prec emax]
    (base : Radix) (e : Int) (m : Pos) (he : e < 0)
    (h : e * Zlog2 base.val + Zlog2_up ((m.toNat : Nat) : Int) < emin prec emax) :
    round radix2 (fexp prec emax) (round_mode .mode_NE)
        ((((m.toNat : Nat) : Int) : ℝ) * bpow base e) = 0 := by
  have hm := Pos.toNat_pos m
  refine round_NE_underflows prec emax _ ⟨mul_nonneg (by positivity) (bpow_ge_0 _ _), ?_⟩
  have hm' : (((m.toNat : Nat) : Int) : ℝ) ≤ bpow radix2 (Zlog2_up ((m.toNat : Nat) : Int)) := by
    rw [← IZR_Zpower radix2 (Zlog2_up_nonneg _)]
    exact_mod_cast Zlog2_up_le _ (by omega)
  have hb : bpow base e ≤ bpow radix2 (e * Zlog2 base.val) := bpow_log_neg base e he
  calc (((m.toNat : Nat) : Int) : ℝ) * bpow base e
      ≤ bpow radix2 (Zlog2_up ((m.toNat : Nat) : Int)) * bpow radix2 (e * Zlog2 base.val) :=
        mul_le_mul hm' hb (bpow_ge_0 _ _) (bpow_ge_0 _ _)
    _ = bpow radix2 (Zlog2_up ((m.toNat : Nat) : Int) + e * Zlog2 base.val) :=
        (bpow_plus radix2 _ _).symm
    _ ≤ bpow radix2 (emin prec emax - 1) := bpow_le radix2 (by omega)

/-! ### The division core, for `Bparse`

  Coq's `Bparse` calls `Bdiv_correct_aux` (Flocq `BinarySingleNaN.v:2209`),
  the correctness of `SFdiv_core_binary` + `binary_round_aux` on two finite
  operands.  That lemma belongs to wave 2 (`BSN_DivSqrt.lean`); the private
  copy below is proved independently from `CalcDiv.Fdiv_core_correct`,
  `mag_div_F2R` and `binary_round_aux_correct'`, exactly as Coq does. -/

/-- The kernel's `SFdiv_core_binary` is `Calc/Div.v`'s `Fdiv_core` at the
    exponent `e' = min (fexp (d1 + e1 - (d2 + e2))) (e1 - e2)` (the inline
    `unfold Fdiv_core; rewrite Zle_bool_true` step of Coq's `Bdiv_correct_aux`). -/
private theorem SFdiv_core_binary_Fdiv_core (prec emax : Nat) (m1 e1 m2 e2 : Int) :
    SFdiv_core_binary prec emax m1 e1 m2 e2 =
      ((Fdiv_core radix2 m1 e1 m2 e2
          (min (fexp prec emax (Zdigits radix2 m1 + e1 - (Zdigits radix2 m2 + e2))) (e1 - e2))).1,
        min (fexp prec emax (Zdigits radix2 m1 + e1 - (Zdigits radix2 m2 + e2))) (e1 - e2),
        (Fdiv_core radix2 m1 e1 m2 e2
          (min (fexp prec emax (Zdigits radix2 m1 + e1 - (Zdigits radix2 m2 + e2))) (e1 - e2))).2) := by
  have hle : min (fexp prec emax (Zdigits radix2 m1 + e1 - (Zdigits radix2 m2 + e2))) (e1 - e2)
      ≤ e1 - e2 := min_le_right _ _
  simp only [SFdiv_core_binary, Fdiv_core, Zdigits2_Zdigits, if_pos hle]
  have hm' : (if 0 < e1 - e2 - min (fexp prec emax (Zdigits radix2 m1 + e1 - (Zdigits radix2 m2 + e2))) (e1 - e2)
        then m1 * 2 ^ (e1 - e2 - min (fexp prec emax (Zdigits radix2 m1 + e1 - (Zdigits radix2 m2 + e2))) (e1 - e2)).toNat
        else if (e1 - e2 - min (fexp prec emax (Zdigits radix2 m1 + e1 - (Zdigits radix2 m2 + e2))) (e1 - e2) == 0)
        then m1 else 0)
      = m1 * Zpower radix2.val
          (e1 - e2 - min (fexp prec emax (Zdigits radix2 m1 + e1 - (Zdigits radix2 m2 + e2))) (e1 - e2)) := by
    rw [Zpower2_eq _ (by omega)]
    split_ifs with h1 h2
    · rfl
    · rw [show (e1 - e2 - min (fexp prec emax (Zdigits radix2 m1 + e1 - (Zdigits radix2 m2 + e2))) (e1 - e2)).toNat = 0 by
        have := beq_iff_eq.mp h2; omega]
      simp
    · have := (Bool.not_eq_true _).mp h2 -- unreachable: `s ≥ 0`, `¬ 0 < s`, `s ≠ 0`
      exfalso
      have hs : e1 - e2 - min (fexp prec emax (Zdigits radix2 m1 + e1 - (Zdigits radix2 m2 + e2))) (e1 - e2) = 0 := by omega
      exact absurd (beq_iff_eq.mpr hs) (by simpa using h2)
  rw [hm', new_location_of_loc_Exact]

/-- Flocq `BinarySingleNaN.Bdiv_correct_aux` (BinarySingleNaN.v:2209), on
    the kernel's `SFdiv` at two finite operands.  Private copy for
    `Bparse_correct` (see the section header); `BSN_DivSqrt.lean` is expected
    to provide the public version. -/
private theorem SFdiv_correct_aux (prec emax : Nat) [PrecGt0 prec] [PrecLtEmax prec emax]
    (md : Mode) (sx : Bool) (mx : Pos) (ex : Int) (sy : Bool) (my : Pos) (ey : Int) :
    SpecFloat.valid_binary prec emax
        (SFdiv prec emax md (.S754_finite sx mx ex) (.S754_finite sy my ey)) = true ∧
      (if Rlt_bool |round radix2 (fexp prec emax) (round_mode md)
            (F2R (⟨cond_Zopp sx ((mx.toNat : Nat) : Int), ex⟩ : FlocqFloat radix2) /
             F2R (⟨cond_Zopp sy ((my.toNat : Nat) : Int), ey⟩ : FlocqFloat radix2))|
          (bpow radix2 (emax : Int)) then
        SF2R (SFdiv prec emax md (.S754_finite sx mx ex) (.S754_finite sy my ey))
            = round radix2 (fexp prec emax) (round_mode md)
                (F2R (⟨cond_Zopp sx ((mx.toNat : Nat) : Int), ex⟩ : FlocqFloat radix2) /
                 F2R (⟨cond_Zopp sy ((my.toNat : Nat) : Int), ey⟩ : FlocqFloat radix2)) ∧
          (SFdiv prec emax md (.S754_finite sx mx ex) (.S754_finite sy my ey)).is_finite = true ∧
          (SFdiv prec emax md (.S754_finite sx mx ex) (.S754_finite sy my ey)).sign = xor sx sy
      else SFdiv prec emax md (.S754_finite sx mx ex) (.S754_finite sy my ey)
            = binary_overflow prec emax md (xor sx sy)) := by
  have hmx := Pos.toNat_pos mx
  have hmy := Pos.toNat_pos my
  set x := F2R (⟨cond_Zopp sx ((mx.toNat : Nat) : Int), ex⟩ : FlocqFloat radix2) with hx
  set y := F2R (⟨cond_Zopp sy ((my.toNat : Nat) : Int), ey⟩ : FlocqFloat radix2) with hy
  set x' := F2R (⟨((mx.toNat : Nat) : Int), ex⟩ : FlocqFloat radix2) with hx'
  set y' := F2R (⟨((my.toNat : Nat) : Int), ey⟩ : FlocqFloat radix2) with hy'
  have hx'pos : 0 < x' := F2R_gt_0 radix2 _ (by show (0 : Int) < ((mx.toNat : Nat) : Int); omega)
  have hy'pos : 0 < y' := F2R_gt_0 radix2 _ (by show (0 : Int) < ((my.toNat : Nat) : Int); omega)
  have hxc : x = cond_Ropp sx x' := by rw [hx, hx', F2R_cond_Zopp]
  have hyc : y = cond_Ropp sy y' := by rw [hy, hy', F2R_cond_Zopp]
  have hax : |x| = x' := by rw [hxc, abs_cond_Ropp, abs_of_pos hx'pos]
  have hay : |y| = y' := by rw [hyc, abs_cond_Ropp, abs_of_pos hy'pos]
  have habs : |x / y| = x' / y' := by rw [abs_div, hax, hay]
  have hxy0 : x / y ≠ 0 := by
    intro h0
    have : |x / y| = 0 := by rw [h0, abs_zero]
    rw [habs] at this
    exact (div_pos hx'pos hy'pos).ne' this
  have hsign : Rlt_bool (x / y) 0 = xor sx sy := by
    rw [hxc, hyc]
    cases sx <;> cases sy <;> simp only [cond_Ropp, ite_true, ite_false]
    · exact Rlt_bool_false (div_pos hx'pos hy'pos).le
    · exact Rlt_bool_true (div_neg_of_pos_of_neg hx'pos (neg_neg_of_pos hy'pos))
    · exact Rlt_bool_true (div_neg_of_neg_of_pos (neg_neg_of_pos hx'pos) hy'pos)
    · rw [neg_div_neg_eq]
      exact Rlt_bool_false (div_pos hx'pos hy'pos).le
  rcases hcore : SFdiv_core_binary prec emax ((mx.toNat : Nat) : Int) ex ((my.toNat : Nat) : Int) ey
    with ⟨mz, ez, lz⟩
  have hz : SFdiv prec emax md (.S754_finite sx mx ex) (.S754_finite sy my ey)
      = binary_round_aux prec emax md (xor sx sy) mz ez lz := by
    simp only [SFdiv]
    rw [hcore]
  rw [SFdiv_core_binary_Fdiv_core] at hcore
  simp only [Prod.mk.injEq] at hcore
  obtain ⟨h1, h2, h3⟩ := hcore
  have hfd : Fdiv_core radix2 ((mx.toNat : Nat) : Int) ex ((my.toNat : Nat) : Int) ey ez = (mz, lz) := by
    rw [← h2]
    exact Prod.ext h1 h3
  have Bz := Fdiv_core_correct radix2 _ ex _ ey ez (by omega) (by omega) mz lz hfd
  have Ex : ez ≤ cexp radix2 (fexp prec emax) (x / y) := by
    rw [← cexp_abs, habs]
    unfold cexp
    have hmag := (mag_div_F2R radix2 ((mx.toNat : Nat) : Int) ex ((my.toNat : Nat) : Int) ey
      (by omega) (by omega)).1
    have hmono := Monotone_exp.monotone_exp (fexp := fexp prec emax) _ _ hmag
    rw [← h2]
    exact le_trans (min_le_left _ _) hmono
  rw [hz, ← hsign]
  exact binary_round_aux_correct' prec emax md (x / y) mz ez lz hxy0 (by rw [habs]; exact Bz) Ex

namespace BinaryFloat

variable {prec emax : Nat}

/-- Flocq `Binary.B2SF_BSN2B'`-style bridge: `BSN2B'` really decodes a valid,
    non-NaN `SpecFloat` (Coq gets it from the transported proofs). -/
private theorem B2SF_BSN2B' (z : SpecFloat) (hv : SpecFloat.valid_binary prec emax z = true)
    (hn : z.is_nan = false) : (BSN2B' z : BinaryFloat prec emax).B2SF = z := by
  cases z with
  | S754_zero s => rfl
  | S754_infinity s => rfl
  | S754_nan => exact absurd hn (by simp [SpecFloat.is_nan])
  | S754_finite s mm ee =>
    simp only [SpecFloat.valid_binary] at hv
    simp only [BSN2B', dif_pos hv]
    rfl

/-- `IEEE754_extra.Bparse_correct` (IEEE754_extra.v:1244).
    Adaptations: Coq builds the radix from `BASE : 2 <= Zpos b`; here any
    `base : Radix` with `base.val = Zpos b` is accepted (they are equal by
    `radix_val_inj`).  The overflow branch `B2FF (Bparse b m e) = F754_infinity
    false` is stated with `B2SF` (header). -/
theorem Bparse_correct [PrecGt0 prec] [PrecLtEmax prec emax] (b m : Pos) (e : Int)
    (base : Radix) (hbase : base.val = ((b.toNat : Nat) : Int)) :
    (if Rlt_bool |round radix2 (fexp prec emax) (round_mode .mode_NE)
          ((((m.toNat : Nat) : Int) : ℝ) * bpow base e)| (bpow radix2 (emax : Int)) then
      (Bparse (prec := prec) (emax := emax) b m e).B2R
          = round radix2 (fexp prec emax) (round_mode .mode_NE)
              ((((m.toNat : Nat) : Int) : ℝ) * bpow base e) ∧
        (Bparse (prec := prec) (emax := emax) b m e).is_finite = true ∧
        (Bparse (prec := prec) (emax := emax) b m e).Bsign = false
    else (Bparse (prec := prec) (emax := emax) b m e).B2SF = .S754_infinity false) := by
  have hm := Pos.toNat_pos m
  have hb := Pos.toNat_pos b
  have hm0 : decide (((m.toNat : Nat) : Int) < 0) = false := decide_eq_false (by omega)
  unfold Bparse
  by_cases he0 : e = 0
  · -- e = 0
    subst he0
    rw [if_pos rfl, show bpow base 0 = 1 from zpow_zero _, mul_one]
    have hc := BofZ_correct prec emax ((m.toNat : Nat) : Int)
    rw [hm0] at hc
    split at hc
    · rename_i hcond
      rw [if_pos hcond]
      exact hc
    · rename_i hcond
      rw [if_neg hcond, hc]
      rfl
  rw [if_neg he0]
  by_cases hpos : 0 < e
  · -- e > 0
    rw [if_pos hpos]
    by_cases hov : e * Zlog2 ((b.toNat : Nat) : Int) < (emax : Int)
    · -- no overflow: an exact integer
      rw [if_pos hov]
      have hval : ((((m.toNat : Nat) : Int) * ((pos_pow b (Pos.ofNat2 e.toNat)).toNat : Int) : Int) : ℝ)
          = (((m.toNat : Nat) : Int) : ℝ) * bpow base e := by
        rw [pos_pow_spec, Pos.toNat_ofNat2 _ (by omega)]
        have hbp : bpow base e = (((b.toNat : Nat) : ℝ)) ^ e.toNat := by
          unfold bpow
          rw [hbase, show e = ((e.toNat : Nat) : Int) by omega, zpow_natCast, Int.toNat_natCast]
          push_cast
          rfl
        rw [hbp]
        push_cast
        ring
      have hc := BofZ_correct prec emax
        (((m.toNat : Nat) : Int) * ((pos_pow b (Pos.ofNat2 e.toNat)).toNat : Int))
      rw [hval, decide_eq_false (not_lt.mpr (by positivity))] at hc
      split at hc
      · rename_i hcond
        rw [if_pos hcond]
        exact hc
      · rename_i hcond
        rw [if_neg hcond, hc]
        rfl
    · -- overflow
      rw [if_neg hov]
      have hge := round_integer_overflow prec emax base e m hpos (by rw [hbase]; omega)
      rw [if_neg (by rw [Rlt_bool_false (le_trans hge (le_abs_self _))]; exact Bool.false_ne_true)]
      rfl
  · -- e < 0
    rw [if_neg hpos]
    have hneg : e < 0 := by omega
    by_cases hund : e * Zlog2 ((b.toNat : Nat) : Int) + Zlog2_up ((m.toNat : Nat) : Int) < emin prec emax
    · -- underflow
      rw [if_pos hund, round_integer_underflow prec emax base e m hneg (by rw [hbase]; exact hund),
        abs_zero, if_pos (Rlt_bool_true (bpow_gt_0 _ _))]
      exact ⟨rfl, rfl, rfl⟩
    · -- no underflow: the division core
      rw [if_neg hund]
      set my := pos_pow b (Pos.ofNat2 (-e).toNat) with hmy
      obtain ⟨V, Q⟩ := SFdiv_correct_aux prec emax .mode_NE false m 0 false my 0
      have hB : F2R (⟨cond_Zopp false ((m.toNat : Nat) : Int), 0⟩ : FlocqFloat radix2) /
            F2R (⟨cond_Zopp false ((my.toNat : Nat) : Int), 0⟩ : FlocqFloat radix2)
          = (((m.toNat : Nat) : Int) : ℝ) * bpow base e := by
        rw [F2R_exp0, F2R_exp0]
        simp only [cond_Zopp]
        rw [div_eq_mul_inv]
        congr 1
        have hbp : bpow base e = ((((b.toNat : Nat) : ℝ)) ^ (-e).toNat)⁻¹ := by
          rw [show bpow base e = (bpow base (-e))⁻¹ by rw [← bpow_opp, neg_neg]]
          congr 1
          unfold bpow
          rw [hbase, show -e = (((-e).toNat : Nat) : Int) by omega, zpow_natCast, Int.toNat_natCast]
          push_cast
          rfl
        rw [hbp, hmy, pos_pow_spec, Pos.toNat_ofNat2 _ (by omega)]
        push_cast
        rfl
      rw [hB] at Q
      set z := SFdiv prec emax .mode_NE (.S754_finite false m 0) (.S754_finite false my 0) with hz
      have hnan : z.is_nan = false := by
        split at Q
        · exact SpecFloat.not_nan_of_is_finite Q.2.1
        · rw [Q]
          exact is_nan_binary_overflow prec emax _ _
      have hB2SF := B2SF_BSN2B' (prec := prec) (emax := emax) z V hnan
      have hbn : (BSN2B' z : BinaryFloat prec emax).is_nan = false := by
        rw [← is_nan_B2SF, hB2SF]
        exact hnan
      split at Q
      · rename_i hcond
        rw [if_pos hcond]
        refine ⟨?_, ?_, ?_⟩
        · rw [← SF2R_B2SF, hB2SF]
          exact Q.1
        · rw [← is_finite_SF_B2SF, hB2SF]
          exact Q.2.1
        · rw [← sign_B2SF _ hbn, hB2SF]
          exact Q.2.2
      · rename_i hcond
        rw [if_neg hcond, hB2SF, Q]
        rfl

end BinaryFloat

end

end LCC.Flocq
