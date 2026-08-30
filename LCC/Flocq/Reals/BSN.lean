/-
  LCC — Lean C Compiler
  Port of Flocq's `IEEE754/BinarySingleNaN.v` (Flocq 4.2.2): the layer that
  connects the *computable* IEEE-754 kernel (LCC/Flocq/Binary.lean,
  LCC/Flocq/Round.lean) to the *reals* side of Flocq
  (LCC/Flocq/Reals/{Generic_fmt,FLT,CalcRound,…}.lean).

  Source of truth: /home/degen2/lcc/flocq/IEEE754/BinarySingleNaN.v
  (plus /home/degen2/lcc/flocq/IEEE754/Binary.v for the payload-carrying
  variants of the same statements).

  ## Global adaptation: the payload-carrying kernel

  Coq splits the kernel in two: `BinarySingleNaN.binary_float` (one NaN, no
  payload) carries the arithmetic and *all* the correctness proofs, and
  `Binary.binary_float` (payload-carrying) wraps it.  LCC has only the
  payload-carrying `BinaryFloat` (LCC/Flocq/Binary.lean), with the
  payload-free `SpecFloat` (LCC/Flocq/Round.lean) playing the role of
  `BinarySingleNaN.binary_float` *for the computation pipeline only*.
  Consequently:

  - Coq's `B2R : binary_float → R` becomes two functions here:
    `SF2R : SpecFloat → ℝ` (Coq's `SF2R radix2`, the pipeline-facing one) and
    `BinaryFloat.B2R` (Coq `Binary.B2R`, the user-facing one).  Every Coq
    theorem stated about `BinarySingleNaN.B2R` of a *result of the pipeline*
    is stated here about `SF2R`; every Coq theorem about `B2R` of an
    *argument* is stated about `BinaryFloat.B2R`.
  - `Zpos m` (Coq `positive` injected into `Z`) is `((m.toNat : Nat) : Int)`
    for `m : LCC.Pos`.
  - Coq's section `Context (prec_gt_0_ : Prec_gt_0 prec)
    (prec_lt_emax_ : Prec_lt_emax prec emax)` becomes the two classes
    `PrecGt0`/`PrecLtEmax` below, over the kernel's `Nat`-typed parameters.
  - `Zeq_bool`/`Zle_bool` in `canonical_mantissa`/`bounded` are `decide`;
    `Zpos (digits2_pos m)` is `((m.digits2.toNat : Nat) : Int)` and crosses to
    the reals side via `Zpos_digits2_pos`/`Zdigits2_Zdigits` (Digits.lean).

  ## Wave structure

  This file is wave 1 of the BinarySingleNaN port: `B2R`, the
  `bounded → generic_format` bridge, the `shr`/`truncate` correspondence,
  `binary_round_aux_correct`, `binary_round_correct`,
  `binary_normalize_correct`.  Wave 2 (`Bmult`/`Bplus`/`Bminus`/`Bdiv`/
  `Bsqrt`/`Bfma`/`Bconv`, and the CompCert `IEEE754_extra` layer) appends
  after §7.
-/

import LCC.Flocq.Reals.CalcRound

namespace LCC.Flocq

noncomputable section

open Bracket

/-! ## 1. Format parameters — Coq `BinarySingleNaN.v` section `Binary` header

    Coq: `Variable prec emax : Z` with `Context (prec_gt_0_ : Prec_gt_0 prec)`
    and `(prec_lt_emax_ : Prec_lt_emax prec emax)`.  The kernel types
    `prec`/`emax` as `Nat`, so we restate the two hypotheses as classes over
    `Nat` and bridge to `FLX.Prec_gt_0` (which lives at `Int`). -/

/-- Coq `FLX.Prec_gt_0 prec`, restated for the kernel's `Nat` parameter. -/
class PrecGt0 (prec : Nat) : Prop where
  out : 0 < prec

/-- Coq `BinarySingleNaN.Prec_lt_emax prec emax` (Flocq's `Prec_lt_emax` from
    `IEEE754/BinarySingleNaN.v`), restated for the kernel's `Nat` parameters. -/
class PrecLtEmax (prec emax : Nat) : Prop where
  out : prec < emax

instance Prec_gt_0_of_PrecGt0 (prec : Nat) [PrecGt0 prec] :
    Prec_gt_0 ((prec : Nat) : Int) :=
  ⟨by exact_mod_cast PrecGt0.out (prec := prec)⟩

/-- Coq `Bits.binary32` satisfies the two format hypotheses. -/
instance : PrecGt0 24 := ⟨by norm_num⟩
instance : PrecLtEmax 24 128 := ⟨by norm_num⟩

/-- Coq `Bits.binary64` satisfies the two format hypotheses. -/
instance : PrecGt0 53 := ⟨by norm_num⟩
instance : PrecLtEmax 53 1024 := ⟨by norm_num⟩

/-- The kernel's `fexp prec emax` *is* Flocq's `FLT_exp emin prec`
    (Coq: `Notation fexp := (fexp prec emax)` together with
    `Instance fexp_correct : Valid_exp fexp := FLT_exp_valid emin prec`). -/
theorem fexp_eq_FLT_exp (prec emax : Nat) :
    fexp prec emax = FLT_exp (emin prec emax) ((prec : Nat) : Int) := rfl

/-- Coq `BinarySingleNaN.fexp_correct`. -/
instance fexp_valid (prec emax : Nat) [PrecGt0 prec] : Valid_exp (fexp prec emax) :=
  FLT_exp_valid (emin prec emax) ((prec : Nat) : Int)

/-- Coq `BinarySingleNaN.fexp_monotone`. -/
instance fexp_monotone (prec emax : Nat) : Monotone_exp (fexp prec emax) :=
  FLT_exp_monotone (emin prec emax) ((prec : Nat) : Int)

/-- Coq `BinarySingleNaN.emin_lt_emax`. -/
theorem emin_lt_emax (prec emax : Nat) [PrecGt0 prec] [PrecLtEmax prec emax] :
    emin prec emax < (emax : Int) := by
  have h1 := PrecGt0.out (prec := prec)
  have h2 := PrecLtEmax.out (prec := prec) (emax := emax)
  unfold emin
  omega

/-- Coq `BinarySingleNaN.fexp_emax`. -/
theorem fexp_emax (prec emax : Nat) [PrecGt0 prec] [PrecLtEmax prec emax] :
    fexp prec emax (emax : Int) = (emax : Int) - (prec : Int) := by
  have h1 := PrecGt0.out (prec := prec)
  have h2 := PrecLtEmax.out (prec := prec) (emax := emax)
  unfold fexp emin
  omega

/-! ## 2. `SF2R` and `B2R` — Coq `BinarySingleNaN.SF2R` / `Binary.B2R` -/

/-- Coq `BinarySingleNaN.SF2R` at `radix2`: the real value of a proof-free
    `SpecFloat` (the pipeline's result type). -/
def SF2R : SpecFloat → ℝ
  | .S754_finite s m e => F2R (⟨cond_Zopp s ((m.toNat : Nat) : Int), e⟩ : FlocqFloat radix2)
  | _ => 0

@[simp] theorem SF2R_zero (s : Bool) : SF2R (.S754_zero s) = 0 := rfl
@[simp] theorem SF2R_infinity (s : Bool) : SF2R (.S754_infinity s) = 0 := rfl
@[simp] theorem SF2R_nan : SF2R .S754_nan = 0 := rfl
@[simp] theorem SF2R_finite (s : Bool) (m : Pos) (e : Int) :
    SF2R (.S754_finite s m e) =
      F2R (⟨cond_Zopp s ((m.toNat : Nat) : Int), e⟩ : FlocqFloat radix2) := rfl

namespace BinaryFloat

variable {prec emax : Nat}

/-- Coq `Binary.B2R` (= `BinarySingleNaN.B2R` composed with the payload
    erasure `B2BSN`): the real value of a payload-carrying float. -/
def B2R (x : BinaryFloat prec emax) : ℝ :=
  match x with
  | .B754_finite s m e _ =>
      F2R (⟨cond_Zopp s ((m.toNat : Nat) : Int), e⟩ : FlocqFloat radix2)
  | _ => 0

@[simp] theorem B2R_zero (s : Bool) : (BinaryFloat.B754_zero s : BinaryFloat prec emax).B2R = 0 :=
  rfl
@[simp] theorem B2R_infinity (s : Bool) :
    (BinaryFloat.B754_infinity s : BinaryFloat prec emax).B2R = 0 := rfl
@[simp] theorem B2R_nan (s : Bool) (pl : Pos) (h) :
    (BinaryFloat.B754_nan s pl h : BinaryFloat prec emax).B2R = 0 := rfl
@[simp] theorem B2R_finite (s : Bool) (m : Pos) (e : Int) (h) :
    (BinaryFloat.B754_finite s m e h : BinaryFloat prec emax).B2R =
      F2R (⟨cond_Zopp s ((m.toNat : Nat) : Int), e⟩ : FlocqFloat radix2) := rfl

/-- Coq `BinarySingleNaN.SF2R_B2SF`: erasing the payloads does not change the
    value. -/
theorem SF2R_B2SF (x : BinaryFloat prec emax) : SF2R x.B2SF = x.B2R := by
  cases x <;> rfl

/-- Coq `BinarySingleNaN.B2R_SF2B`, adapted: LCC's `SF2B` re-checks the
    decidable `bounded` predicate instead of transporting a proof, so the
    hypothesis is that check succeeding (it is exactly Coq's `valid_binary`
    for the finite case; the `S754_nan` case is genuinely different — Coq
    has one NaN, we materialize the handler's payload, and both have value
    `0`). -/
theorem B2R_SF2B (nan : { x : BinaryFloat prec emax // x.is_nan = true })
    (x : SpecFloat) (h : SpecFloat.valid_binary prec emax x = true) :
    (SF2B nan x).B2R = SF2R x := by
  cases x with
  | S754_zero s => rfl
  | S754_infinity s => rfl
  | S754_nan =>
      obtain ⟨v, hv⟩ := nan
      cases v with
      | B754_nan s pl hp => rfl
      | B754_zero _ => exact Bool.noConfusion hv
      | B754_infinity _ => exact Bool.noConfusion hv
      | B754_finite _ _ _ _ => exact Bool.noConfusion hv
  | S754_finite s m e =>
      simp only [SpecFloat.valid_binary] at h
      simp only [SF2B, h, dite_true, B2R_finite, SF2R_finite]

/-! ## 3. Canonicity: from the kernel's `bounded` to `generic_format`
    Coq `BinarySingleNaN.canonical_canonical_mantissa` … `FLT_format_B2R`. -/

/-- Coq `BinarySingleNaN.canonical_canonical_mantissa`.
    Adaptation: `Zpos (digits2_pos mx)` is `mx.digits2.toNat`, and the bridge
    to `Zdigits radix2` is `Zpos_digits2_pos` (Digits.lean). -/
theorem canonical_canonical_mantissa (prec emax : Nat) (sx : Bool) (mx : Pos) (ex : Int)
    (h : canonical_mantissa prec emax mx ex = true) :
    canonical radix2 (fexp prec emax)
      (⟨cond_Zopp sx ((mx.toNat : Nat) : Int), ex⟩ : FlocqFloat radix2) := by
  have hx : fexp prec emax (((mx.digits2.toNat : Nat) : Int) + ex) = ex := by
    simpa [canonical_mantissa] using h
  have hpos : ((mx.toNat : Nat) : Int) ≠ 0 := by
    have := Pos.toNat_pos mx; omega
  have hne : cond_Zopp sx ((mx.toNat : Nat) : Int) ≠ 0 := by
    cases sx <;> simp [cond_Zopp] <;> omega
  unfold canonical cexp
  show ex = fexp prec emax (mag radix2 _)
  rw [mag_F2R_Zdigits radix2 _ ex hne]
  rw [show Zdigits radix2 (cond_Zopp sx ((mx.toNat : Nat) : Int))
        = ((mx.digits2.toNat : Nat) : Int) by
      rw [← Zdigits_abs, abs_cond_Zopp, abs_of_nonneg (by omega : (0:Int) ≤ ((mx.toNat : Nat) : Int)),
        Zdigits_digits2]]
  exact hx.symm

/-- Coq `BinarySingleNaN.canonical_bounded`. -/
theorem canonical_bounded (prec emax : Nat) (sx : Bool) (mx : Pos) (ex : Int)
    (h : bounded prec emax mx ex = true) :
    canonical radix2 (fexp prec emax)
      (⟨cond_Zopp sx ((mx.toNat : Nat) : Int), ex⟩ : FlocqFloat radix2) :=
  canonical_canonical_mantissa prec emax sx mx ex (by
    simpa [bounded] using (Bool.and_eq_true _ _ ▸ h : _ ∧ _).1)

/-- Coq `BinarySingleNaN.generic_format_B2R`. -/
theorem generic_format_B2R (x : BinaryFloat prec emax) :
    generic_format radix2 (fexp prec emax) x.B2R := by
  cases x with
  | B754_zero s => exact generic_format_0 radix2 _
  | B754_infinity s => exact generic_format_0 radix2 _
  | B754_nan s pl h => exact generic_format_0 radix2 _
  | B754_finite s m e hb =>
      exact generic_format_canonical radix2 _ _ (canonical_bounded prec emax s m e hb)

/-- Coq `BinarySingleNaN.FLT_format_B2R`. -/
theorem FLT_format_B2R [PrecGt0 prec] (x : BinaryFloat prec emax) :
    FLT_format radix2 (emin prec emax) ((prec : Nat) : Int) x.B2R :=
  FLT_format_generic radix2 (emin prec emax) ((prec : Nat) : Int) _
    (generic_format_B2R x)

/-! ## 4. Injectivity — Coq `BinarySingleNaN.B2R_inj` / `B2R_Bsign_inj` -/

/-- Coq `BinarySingleNaN.is_finite_strict_B2R`. -/
theorem is_finite_strict_B2R (x : BinaryFloat prec emax) (h : x.B2R ≠ 0) :
    x.is_finite_strict = true := by
  cases x <;> first | rfl | exact absurd rfl h

/-- Lean-only helper: `bounded` unpacked (Coq uses `andb_prop` +
    `Zeq_bool_eq` + `Zle_bool_imp_le` inline everywhere). -/
theorem bounded_iff (prec emax : Nat) (m : Pos) (e : Int) :
    bounded prec emax m e = true ↔
      (fexp prec emax (((m.digits2.toNat : Nat) : Int) + e) = e ∧
        e ≤ (emax : Int) - (prec : Int)) := by
  simp [bounded, canonical_mantissa]

/-- Lean-only helper: `mag` of a positive-mantissa float in terms of the
    kernel's `digits2` (Coq inlines `mag_F2R_Zdigits` + `Zpos_digits2_pos`). -/
theorem mag_F2R_digits2 (m : Pos) (e : Int) :
    mag radix2 (F2R (⟨((m.toNat : Nat) : Int), e⟩ : FlocqFloat radix2)) =
      ((m.digits2.toNat : Nat) : Int) + e := by
  have hm := Pos.toNat_pos m
  rw [mag_F2R_Zdigits radix2 _ e (by omega), Zdigits_digits2]

/-- Coq `BinarySingleNaN.B2R_inj`. -/
theorem B2R_inj (x y : BinaryFloat prec emax)
    (hx : x.is_finite_strict = true) (hy : y.is_finite_strict = true)
    (h : x.B2R = y.B2R) : x = y := by
  cases x with
  | B754_zero s => exact absurd hx (by simp [is_finite_strict])
  | B754_infinity s => exact absurd hx (by simp [is_finite_strict])
  | B754_nan s pl hp => exact absurd hx (by simp [is_finite_strict])
  | B754_finite sx mx ex hbx =>
    cases y with
    | B754_zero s => exact absurd hy (by simp [is_finite_strict])
    | B754_infinity s => exact absurd hy (by simp [is_finite_strict])
    | B754_nan s pl hp => exact absurd hy (by simp [is_finite_strict])
    | B754_finite sy my ey hby =>
      have hmx := Pos.toNat_pos mx
      have hmy := Pos.toNat_pos my
      have hc : (⟨cond_Zopp sx ((mx.toNat : Nat) : Int), ex⟩ : FlocqFloat radix2)
          = ⟨cond_Zopp sy ((my.toNat : Nat) : Int), ey⟩ :=
        canonical_unique radix2 (fexp prec emax) _ _
          (canonical_bounded prec emax sx mx ex hbx)
          (canonical_bounded prec emax sy my ey hby) h
      have h1 : cond_Zopp sx ((mx.toNat : Nat) : Int)
          = cond_Zopp sy ((my.toNat : Nat) : Int) := congrArg FlocqFloat.Fnum hc
      have h2 : ex = ey := congrArg FlocqFloat.Fexp hc
      subst h2
      have hs : sx = sy := by
        revert h1; cases sx <;> cases sy <;> simp [cond_Zopp] <;> omega
      subst hs
      have hm : mx = my := by
        apply Pos.toNat_injective
        revert h1; cases sx <;> simp [cond_Zopp] <;> omega
      subst hm
      rfl

/-- Coq `BinarySingleNaN.B2R_Bsign_inj`. -/
theorem B2R_Bsign_inj (x y : BinaryFloat prec emax)
    (hx : x.is_finite = true) (hy : y.is_finite = true)
    (h : x.B2R = y.B2R) (hs : x.Bsign = y.Bsign) : x = y := by
  cases x with
  | B754_infinity s => exact absurd hx (by simp [is_finite])
  | B754_nan s pl hp => exact absurd hx (by simp [is_finite])
  | B754_zero sx =>
    cases y with
    | B754_infinity s => exact absurd hy (by simp [is_finite])
    | B754_nan s pl hp => exact absurd hy (by simp [is_finite])
    | B754_zero sy => rw [show sx = sy from hs]
    | B754_finite sy my ey hby =>
      exfalso
      have hmy := Pos.toNat_pos my
      have : cond_Zopp sy ((my.toNat : Nat) : Int) ≠ 0 := by
        cases sy <;> simp [cond_Zopp] <;> omega
      exact F2R_neq_0 radix2 _ this h.symm
  | B754_finite sx mx ex hbx =>
    cases y with
    | B754_infinity s => exact absurd hy (by simp [is_finite])
    | B754_nan s pl hp => exact absurd hy (by simp [is_finite])
    | B754_zero sy =>
      exfalso
      have hmx := Pos.toNat_pos mx
      have : cond_Zopp sx ((mx.toNat : Nat) : Int) ≠ 0 := by
        cases sx <;> simp [cond_Zopp] <;> omega
      exact F2R_neq_0 radix2 _ this h
    | B754_finite sy my ey hby => exact B2R_inj _ _ rfl rfl h

/-! ## 5. Range of bounded floats — Coq `BinarySingleNaN.bounded_lt_emax` … -/

/-- Coq `BinarySingleNaN.bounded_lt_emax`. -/
theorem bounded_lt_emax (prec emax : Nat) (mx : Pos) (ex : Int)
    (h : bounded prec emax mx ex = true) :
    F2R (⟨((mx.toNat : Nat) : Int), ex⟩ : FlocqFloat radix2) < bpow radix2 (emax : Int) := by
  obtain ⟨h1, h2⟩ := (bounded_iff prec emax mx ex).mp h
  have hmx := Pos.toNat_pos mx
  have hpos : (0 : ℝ) < F2R (⟨((mx.toNat : Nat) : Int), ex⟩ : FlocqFloat radix2) :=
    F2R_gt_0 radix2 _ (by simpa using (by omega : (0:Int) < ((mx.toNat : Nat) : Int)))
  have hgt := bpow_mag_gt radix2 (F2R (⟨((mx.toNat : Nat) : Int), ex⟩ : FlocqFloat radix2))
  rw [abs_of_pos hpos, mag_F2R_digits2 mx ex] at hgt
  refine lt_of_lt_of_le hgt (bpow_le radix2 ?_)
  unfold fexp emin at h1
  omega

/-- Coq `BinarySingleNaN.bounded_ge_emin`. -/
theorem bounded_ge_emin (prec emax : Nat) (mx : Pos) (ex : Int)
    (h : bounded prec emax mx ex = true) :
    bpow radix2 (emin prec emax) ≤
      F2R (⟨((mx.toNat : Nat) : Int), ex⟩ : FlocqFloat radix2) := by
  obtain ⟨h1, h2⟩ := (bounded_iff prec emax mx ex).mp h
  have hmx := Pos.toNat_pos mx
  have hdx := Pos.toNat_pos mx.digits2
  have hpos : (0 : ℝ) < F2R (⟨((mx.toNat : Nat) : Int), ex⟩ : FlocqFloat radix2) :=
    F2R_gt_0 radix2 _ (by simpa using (by omega : (0:Int) < ((mx.toNat : Nat) : Int)))
  have hle := bpow_mag_le radix2 (F2R (⟨((mx.toNat : Nat) : Int), ex⟩ : FlocqFloat radix2))
    (ne_of_gt hpos)
  rw [abs_of_pos hpos, mag_F2R_digits2 mx ex] at hle
  refine le_trans (bpow_le radix2 ?_) hle
  unfold fexp emin at h1
  unfold emin
  omega

/-- Coq `BinarySingleNaN.bounded_le_emax_minus_prec` (the version proved
    without `prec_lt_emax_`). -/
theorem bounded_le_emax_minus_prec (prec emax : Nat) (mx : Pos) (ex : Int)
    (h : bounded prec emax mx ex = true) :
    F2R (⟨((mx.toNat : Nat) : Int), ex⟩ : FlocqFloat radix2) ≤
      bpow radix2 (emax : Int) - bpow radix2 ((emax : Int) - (prec : Int)) := by
  obtain ⟨h1, h2⟩ := (bounded_iff prec emax mx ex).mp h
  have hmx := Pos.toNat_pos mx
  -- the digit count is at most `prec`
  have hd : Zdigits radix2 ((mx.toNat : Nat) : Int) ≤ (prec : Int) := by
    rw [Zdigits_digits2]
    unfold fexp emin at h1
    omega
  -- hence the mantissa is at most `2^prec - 1`
  have hm : ((mx.toNat : Nat) : Int) ≤ Zpower radix2.val (prec : Int) - 1 := by
    have hc := (Zdigits_correct radix2 ((mx.toNat : Nat) : Int)).2
    have hmono := Zpower_le radix2 _ _ hd
    rw [abs_of_nonneg (by omega : (0:Int) ≤ ((mx.toNat : Nat) : Int))] at hc
    omega
  have hprec0 : (0 : Int) ≤ (prec : Int) := by positivity
  have hbp : ((Zpower radix2.val (prec : Int) : Int) : ℝ) = bpow radix2 (prec : Int) :=
    IZR_Zpower radix2 hprec0
  have hb1 : (1 : ℝ) ≤ bpow radix2 (prec : Int) := by
    have h0 : bpow radix2 (0 : Int) ≤ bpow radix2 (prec : Int) := bpow_le radix2 hprec0
    rwa [show bpow radix2 (0 : Int) = 1 from zpow_zero _] at h0
  have hbex : bpow radix2 ex ≤ bpow radix2 ((emax : Int) - (prec : Int)) :=
    bpow_le radix2 h2
  have hsplit : bpow radix2 (emax : Int)
      = bpow radix2 (prec : Int) * bpow radix2 ((emax : Int) - (prec : Int)) := by
    rw [← bpow_plus]
    congr 1
    ring
  have hstep : F2R (⟨((mx.toNat : Nat) : Int), ex⟩ : FlocqFloat radix2)
      ≤ (bpow radix2 (prec : Int) - 1) * bpow radix2 ex := by
    show (((mx.toNat : Nat) : Int) : ℝ) * bpow radix2 ex ≤ _
    refine mul_le_mul_of_nonneg_right ?_ (bpow_ge_0 radix2 ex)
    have : (((mx.toNat : Nat) : Int) : ℝ)
        ≤ ((Zpower radix2.val (prec : Int) - 1 : Int) : ℝ) := by exact_mod_cast hm
    rwa [Int.cast_sub, hbp, Int.cast_one] at this
  refine hstep.trans ?_
  have : (bpow radix2 (prec : Int) - 1) * bpow radix2 ex
      ≤ (bpow radix2 (prec : Int) - 1) * bpow radix2 ((emax : Int) - (prec : Int)) :=
    mul_le_mul_of_nonneg_left hbex (by linarith)
  refine this.trans ?_
  rw [hsplit]
  ring_nf
  linarith

/-- Coq `BinarySingleNaN.abs_B2R_lt_emax`. -/
theorem abs_B2R_lt_emax (x : BinaryFloat prec emax) :
    |x.B2R| < bpow radix2 (emax : Int) := by
  cases x with
  | B754_zero s => rw [B2R_zero, abs_zero]; exact bpow_gt_0 radix2 _
  | B754_infinity s => rw [B2R_infinity, abs_zero]; exact bpow_gt_0 radix2 _
  | B754_nan s pl hp => rw [B2R_nan, abs_zero]; exact bpow_gt_0 radix2 _
  | B754_finite s m e hb =>
    rw [B2R_finite, ← F2R_Zabs, abs_cond_Zopp,
      abs_of_nonneg (by have := Pos.toNat_pos m; omega : (0:Int) ≤ ((m.toNat : Nat) : Int))]
    exact bounded_lt_emax prec emax m e hb

/-- Coq `BinarySingleNaN.abs_B2R_le_emax_minus_prec`. -/
theorem abs_B2R_le_emax_minus_prec (x : BinaryFloat prec emax) :
    |x.B2R| ≤ bpow radix2 (emax : Int) - bpow radix2 ((emax : Int) - (prec : Int)) := by
  have hz : (0 : ℝ) ≤ bpow radix2 (emax : Int) - bpow radix2 ((emax : Int) - (prec : Int)) := by
    have : bpow radix2 ((emax : Int) - (prec : Int)) ≤ bpow radix2 (emax : Int) :=
      bpow_le radix2 (by omega)
    linarith
  cases x with
  | B754_zero s => rw [B2R_zero, abs_zero]; exact hz
  | B754_infinity s => rw [B2R_infinity, abs_zero]; exact hz
  | B754_nan s pl hp => rw [B2R_nan, abs_zero]; exact hz
  | B754_finite s m e hb =>
    rw [B2R_finite, ← F2R_Zabs, abs_cond_Zopp,
      abs_of_nonneg (by have := Pos.toNat_pos m; omega : (0:Int) ≤ ((m.toNat : Nat) : Int))]
    exact bounded_le_emax_minus_prec prec emax m e hb

/-- Coq `BinarySingleNaN.abs_B2R_ge_emin`. -/
theorem abs_B2R_ge_emin (x : BinaryFloat prec emax) (hx : x.is_finite_strict = true) :
    bpow radix2 (emin prec emax) ≤ |x.B2R| := by
  cases x with
  | B754_zero s => exact absurd hx (by simp [is_finite_strict])
  | B754_infinity s => exact absurd hx (by simp [is_finite_strict])
  | B754_nan s pl hp => exact absurd hx (by simp [is_finite_strict])
  | B754_finite s m e hb =>
    rw [B2R_finite, ← F2R_Zabs, abs_cond_Zopp,
      abs_of_nonneg (by have := Pos.toNat_pos m; omega : (0:Int) ≤ ((m.toNat : Nat) : Int))]
    exact bounded_ge_emin prec emax m e hb

/-- Coq `BinarySingleNaN.bounded_canonical_lt_emax`: the converse of
    `bounded_lt_emax` for canonical mantissas. -/
theorem bounded_canonical_lt_emax (prec emax : Nat) [PrecGt0 prec] [PrecLtEmax prec emax]
    (mx : Pos) (ex : Int)
    (Cx : canonical radix2 (fexp prec emax)
      (⟨((mx.toNat : Nat) : Int), ex⟩ : FlocqFloat radix2))
    (Bx : F2R (⟨((mx.toNat : Nat) : Int), ex⟩ : FlocqFloat radix2)
      < bpow radix2 (emax : Int)) :
    bounded prec emax mx ex = true := by
  have hp := PrecGt0.out (prec := prec)
  have hpe := PrecLtEmax.out (prec := prec) (emax := emax)
  have hmx := Pos.toNat_pos mx
  have hCx : ex = fexp prec emax
      (mag radix2 (F2R (⟨((mx.toNat : Nat) : Int), ex⟩ : FlocqFloat radix2))) := Cx
  rw [mag_F2R_digits2 mx ex] at hCx
  refine (bounded_iff prec emax mx ex).mpr ⟨hCx.symm, ?_⟩
  -- the magnitude of the value is at most `emax`
  have hpos : (0 : ℝ) < F2R (⟨((mx.toNat : Nat) : Int), ex⟩ : FlocqFloat radix2) :=
    F2R_gt_0 radix2 _ (by simpa using (by omega : (0:Int) < ((mx.toNat : Nat) : Int)))
  have hle := bpow_mag_le radix2 (F2R (⟨((mx.toNat : Nat) : Int), ex⟩ : FlocqFloat radix2))
    (ne_of_gt hpos)
  rw [abs_of_pos hpos, mag_F2R_digits2 mx ex] at hle
  have hmagle : ((mx.digits2.toNat : Nat) : Int) + ex ≤ (emax : Int) := by
    have : bpow radix2 (((mx.digits2.toNat : Nat) : Int) + ex - 1)
        < bpow radix2 (emax : Int) := lt_of_le_of_lt hle Bx
    have := lt_bpow radix2 this
    omega
  rw [hCx]
  unfold fexp emin
  omega
end BinaryFloat

/-! ## 6. Shifting right with round/sticky bits — Coq `BinarySingleNaN.v`,
    section "Truncation" (`shr_m_shr_record_of_loc` … `shr_fexp_truncate`).

    These are statements about the *proof-free* pipeline of
    LCC/Flocq/Round.lean, so they live outside `namespace BinaryFloat`
    (Coq states them inside `Section Binary` only because `shr_fexp` mentions
    `prec`/`emax`). -/

/-- Coq `BinarySingleNaN.shr_m_shr_record_of_loc`. -/
theorem shr_m_shr_record_of_loc (m : Int) (l : Location) :
    (shr_record_of_loc m l).shr_m = m := by
  cases l with
  | loc_Exact => rfl
  | loc_Inexact o => cases o <;> rfl

/-- Coq `BinarySingleNaN.loc_of_shr_record_of_loc`. -/
theorem loc_of_shr_record_of_loc (m : Int) (l : Location) :
    loc_of_shr_record (shr_record_of_loc m l) = l := by
  cases l with
  | loc_Exact => rfl
  | loc_Inexact o => cases o <;> rfl

/-- Lean-only helper (Coq closes `shr_truncate` with
    `case mrs. now intros m0 [|] [|]`): `shr_record_of_loc` and
    `loc_of_shr_record` are mutually inverse. -/
theorem shr_record_of_loc_loc_of_shr_record (mrs : ShrRecord) :
    shr_record_of_loc mrs.shr_m (loc_of_shr_record mrs) = mrs := by
  obtain ⟨m, r, s⟩ := mrs
  cases r <;> cases s <;> rfl

/-- Lean-only helper: `shr_1` on a nonnegative mantissa, in `ediv`/`emod`
    form.  Adaptation: the kernel writes `shr_1` with `Int.tdiv`/`Int.tmod`
    (Coq matches on the binary representation of `Z`); on nonnegative
    mantissas — the only ones the pipeline produces — these agree with
    `/` and `%`, which `omega` understands. -/
theorem shr_1_eq (m : Int) (r s : Bool) (hm : 0 ≤ m) :
    shr_1 ⟨m, r, s⟩ = ⟨m / 2, (m % 2 != 0), r || s⟩ := by
  have hd : m.tdiv 2 = m / 2 := Int.tdiv_eq_ediv_of_nonneg hm
  have hr : m.tmod 2 = m % 2 := Int.tmod_eq_emod_of_nonneg hm
  simp only [shr_1, hd, hr]

/-- Coq `BinarySingleNaN.le_shr1_le`. -/
theorem le_shr1_le (mrs : ShrRecord) (hm : 0 ≤ mrs.shr_m) :
    0 ≤ (shr_1 mrs).shr_m ∧
      2 * (shr_1 mrs).shr_m ≤ mrs.shr_m ∧
      mrs.shr_m < 2 * ((shr_1 mrs).shr_m + 1) := by
  obtain ⟨m, r, s⟩ := mrs
  simp only at hm
  rw [shr_1_eq m r s hm]
  simp only
  omega

/-- Lean-only helper (the `replace … with loc_of_shr_record (shr_1 mrs)` step
    inside Coq's `inbetween_shr_1`): one right shift relocates exactly as
    `Bracket.new_location_even` with two steps. -/
theorem loc_of_shr_1 (m : Int) (r s : Bool) (hm : 0 ≤ m) :
    loc_of_shr_record (shr_1 ⟨m, r, s⟩) =
      Bracket.new_location_even 2 (m % 2) (loc_of_shr_record ⟨m, r, s⟩) := by
  rw [shr_1_eq m r s hm]
  have h2 : m % 2 = 0 ∨ m % 2 = 1 := by omega
  rcases h2 with h | h <;> rw [h] <;> cases r <;> cases s <;>
    simp [loc_of_shr_record, Bracket.new_location_even, Zcompare]

/-- Coq `BinarySingleNaN.inbetween_shr_1`. -/
theorem inbetween_shr_1 (x : ℝ) (mrs : ShrRecord) (e : Int) (Hm : 0 ≤ mrs.shr_m)
    (Hl : Bracket.inbetween_float radix2 mrs.shr_m e x (loc_of_shr_record mrs)) :
    Bracket.inbetween_float radix2 (shr_1 mrs).shr_m (e + 1) x
      (loc_of_shr_record (shr_1 mrs)) := by
  obtain ⟨m, r, s⟩ := mrs
  simp only at Hm Hl
  rw [loc_of_shr_1 m r s Hm, shr_1_eq m r s Hm]
  simp only
  have hbp : bpow radix2 (e + 1) = 2 * bpow radix2 e := by
    rw [bpow_plus_1]; norm_num [radix2]
  have hstart : ∀ a : Int, F2R (⟨a, e + 1⟩ : FlocqFloat radix2)
      = (a : ℝ) * (2 * bpow radix2 e) := by
    intro a
    show (a : ℝ) * bpow radix2 (e + 1) = _
    rw [hbp]
  have hdm : ((m / 2 : Int) : ℝ) * 2 + ((m % 2 : Int) : ℝ) = (m : ℝ) := by
    have h : (m / 2) * 2 + m % 2 = m := by omega
    exact_mod_cast congrArg (fun z : Int => (z : ℝ)) h
  have hA : F2R (⟨m / 2, e + 1⟩ : FlocqFloat radix2)
        + ((m % 2 : Int) : ℝ) * bpow radix2 e
      = F2R (⟨m, e⟩ : FlocqFloat radix2) := by
    show _ = (m : ℝ) * bpow radix2 e
    rw [hstart, ← hdm]
    ring
  have hB : F2R (⟨m / 2, e + 1⟩ : FlocqFloat radix2)
        + ((m % 2 + 1 : Int) : ℝ) * bpow radix2 e
      = F2R (⟨m + 1, e⟩ : FlocqFloat radix2) := by
    show _ = ((m + 1 : Int) : ℝ) * bpow radix2 e
    rw [hstart]
    push_cast
    rw [← hdm]
    ring
  have hC : F2R (⟨m / 2, e + 1⟩ : FlocqFloat radix2)
        + ((2 : Int) : ℝ) * bpow radix2 e
      = F2R (⟨m / 2 + 1, e + 1⟩ : FlocqFloat radix2) := by
    rw [hstart, hstart]
    push_cast
    ring
  unfold Bracket.inbetween_float
  rw [← hC]
  refine Bracket.new_location_even_correct
    (F2R (⟨m / 2, e + 1⟩ : FlocqFloat radix2)) (bpow radix2 e) 2
    (bpow_gt_0 radix2 e) (by norm_num) (by norm_num) x (m % 2)
    (loc_of_shr_record ⟨m, r, s⟩) ⟨by omega, by omega⟩ ?_
  rw [hA, hB]
  exact Hl

/-- Lean-only helper: the induction underlying Coq's `inbetween_shr`
    (Coq inducts on `Z.to_nat n` after `shr_nat`; the kernel's `shr` is
    already defined by `Nat.repeat`, so the induction is direct). -/
theorem inbetween_repeat_shr_1 (x : ℝ) (e : Int) :
    ∀ (j : Nat) (mrs : ShrRecord), 0 ≤ mrs.shr_m →
      Bracket.inbetween_float radix2 mrs.shr_m e x (loc_of_shr_record mrs) →
      0 ≤ (Nat.repeat shr_1 j mrs).shr_m ∧
        Bracket.inbetween_float radix2 (Nat.repeat shr_1 j mrs).shr_m (e + (j : Int)) x
          (loc_of_shr_record (Nat.repeat shr_1 j mrs)) := by
  intro j
  induction j with
  | zero => intro mrs hm hl; simpa using ⟨hm, hl⟩
  | succ j ih =>
    intro mrs hm hl
    obtain ⟨hm', hl'⟩ := ih mrs hm hl
    have hstep := inbetween_shr_1 x (Nat.repeat shr_1 j mrs) (e + (j : Int)) hm' hl'
    refine ⟨(le_shr1_le _ hm').1, ?_⟩
    have : e + ((j : Nat) + 1 : Nat) = e + (j : Int) + 1 := by push_cast; ring
    rw [show (Nat.repeat shr_1 (j + 1) mrs) = shr_1 (Nat.repeat shr_1 j mrs) from rfl]
    rw [show ((j + 1 : Nat) : Int) = (j : Int) + 1 by push_cast; ring,
      show e + ((j : Int) + 1) = e + (j : Int) + 1 by ring]
    exact hstep

/-- Coq `BinarySingleNaN.inbetween_shr` (equation-passing style for Coq's
    `let '(mrs, e') := shr …`). -/
theorem inbetween_shr (x : ℝ) (m e : Int) (l : Location) (n : Int) (Hm : 0 ≤ m)
    (Hl : Bracket.inbetween_float radix2 m e x l) (mrs : ShrRecord) (e' : Int)
    (hs : shr (shr_record_of_loc m l) e n = (mrs, e')) :
    Bracket.inbetween_float radix2 mrs.shr_m e' x (loc_of_shr_record mrs) := by
  unfold shr at hs
  by_cases hn : 0 < n
  · rw [if_pos hn] at hs
    obtain ⟨h1, h2⟩ := Prod.mk.injEq .. ▸ hs
    have hbase : 0 ≤ (shr_record_of_loc m l).shr_m := by
      rw [shr_m_shr_record_of_loc]; exact Hm
    have hbase' : Bracket.inbetween_float radix2 (shr_record_of_loc m l).shr_m e x
        (loc_of_shr_record (shr_record_of_loc m l)) := by
      rw [shr_m_shr_record_of_loc, loc_of_shr_record_of_loc]; exact Hl
    have key := (inbetween_repeat_shr_1 x e n.toNat (shr_record_of_loc m l) hbase hbase').2
    rw [show ((n.toNat : Nat) : Int) = n from Int.toNat_of_nonneg (by omega)] at key
    rw [← h1, ← h2]
    exact key
  · rw [if_neg hn] at hs
    obtain ⟨h1, h2⟩ := Prod.mk.injEq .. ▸ hs
    rw [← h1, ← h2, shr_m_shr_record_of_loc, loc_of_shr_record_of_loc]
    exact Hl

/-- Lean-only helper: the induction underlying Coq's `le_shr_le`. -/
theorem le_repeat_shr_1 : ∀ (j : Nat) (mrs : ShrRecord), 0 ≤ mrs.shr_m →
    0 ≤ (Nat.repeat shr_1 j mrs).shr_m ∧
      2 ^ j * (Nat.repeat shr_1 j mrs).shr_m ≤ mrs.shr_m ∧
      mrs.shr_m < 2 ^ j * ((Nat.repeat shr_1 j mrs).shr_m + 1) := by
  intro j
  induction j with
  | zero =>
    intro mrs hm
    rw [show Nat.repeat shr_1 0 mrs = mrs from rfl]
    simp only [pow_zero, one_mul]
    exact ⟨hm, le_refl _, by omega⟩
  | succ j ih =>
    intro mrs hm
    obtain ⟨h0, h1, h2⟩ := ih mrs hm
    obtain ⟨k0, k1, k2⟩ := le_shr1_le (Nat.repeat shr_1 j mrs) h0
    refine ⟨k0, ?_, ?_⟩ <;>
      rw [show (Nat.repeat shr_1 (j + 1) mrs) = shr_1 (Nat.repeat shr_1 j mrs) from rfl,
        pow_succ] <;>
      nlinarith [pow_pos (by norm_num : (0:Int) < 2) j]

/-- Coq `BinarySingleNaN.le_shr_le` (equation-passing style).  Not used by
    wave 1; it is a prerequisite of wave 2's `Bplus_correct`. -/
theorem le_shr_le (mrs : ShrRecord) (e n : Int) (Hmrs : 0 ≤ mrs.shr_m) (Hn : 0 ≤ n)
    (mrs' : ShrRecord) (e' : Int) (hs : shr mrs e n = (mrs', e')) :
    0 ≤ mrs'.shr_m ∧
      2 ^ n.toNat * mrs'.shr_m ≤ mrs.shr_m ∧
      mrs.shr_m < 2 ^ n.toNat * (mrs'.shr_m + 1) := by
  unfold shr at hs
  by_cases hn : 0 < n
  · rw [if_pos hn] at hs
    simp only [Prod.mk.injEq] at hs
    rw [← hs.1]
    exact le_repeat_shr_1 n.toNat mrs Hmrs
  · rw [if_neg hn] at hs
    simp only [Prod.mk.injEq] at hs
    rw [← hs.1, show n.toNat = 0 by omega]
    simp only [pow_zero, one_mul]
    exact ⟨Hmrs, le_refl _, by omega⟩

/-- Coq `BinarySingleNaN.shr_truncate`: the computable `shr` pipeline agrees
    with `Calc/Round.v`'s `truncate` (equation-passing style). -/
theorem shr_truncate (f : Int → Int) [Valid_exp f] (m e : Int) (l : Location)
    (Hm : 0 ≤ m) (m' e' : Int) (l' : Location)
    (ht : truncate radix2 f (m, e, l) = (m', e', l')) :
    shr (shr_record_of_loc m l) e (f (Zdigits2 m + e) - e)
      = (shr_record_of_loc m' l', e') := by
  rw [Zdigits2_Zdigits]
  simp only [truncate] at ht
  by_cases hk : 0 < f (Zdigits radix2 m + e) - e
  · rw [if_pos hk] at ht
    simp only [truncate_aux, Prod.mk.injEq] at ht
    obtain ⟨hm', he', hl'⟩ := ht
    -- the exponent matches by construction
    have hshr : (shr (shr_record_of_loc m l) e (f (Zdigits radix2 m + e) - e)).2
        = e + (f (Zdigits radix2 m + e) - e) := by
      unfold shr; rw [if_pos hk]
    obtain ⟨x, Hx⟩ := Bracket.inbetween_float_ex radix2 m e l
    have Hx0 : (0 : ℝ) ≤ x :=
      le_trans (F2R_ge_0 radix2 (⟨m, e⟩ : FlocqFloat radix2) Hm)
        (Bracket.inbetween_float_bounds radix2 x m e l Hx).1
    rcases hres : shr (shr_record_of_loc m l) e (f (Zdigits radix2 m + e) - e) with ⟨mrs, e''⟩
    have He'' : e'' = e' := by
      have := hshr
      rw [hres] at this
      simp only at this
      omega
    have H4 := inbetween_shr x m e l (f (Zdigits radix2 m + e) - e) Hm Hx mrs e'' hres
    have H2 := (truncate_correct radix2 f x m e l Hx0 Hx (Or.inl (by omega)) m' e' l'
      (by simp only [truncate]; rw [if_pos hk]; simp only [truncate_aux, Prod.mk.injEq]
          exact ⟨hm'.symm ▸ rfl, he'.symm ▸ rfl, hl'.symm ▸ rfl⟩)).1
    rw [He''] at H4
    obtain ⟨hme, hle⟩ := Bracket.inbetween_float_unique radix2 x e' m' l' mrs.shr_m
      (loc_of_shr_record mrs) H2 H4
    rw [Prod.mk.injEq]
    refine ⟨?_, He''⟩
    rw [hme, hle, shr_record_of_loc_loc_of_shr_record]
  · rw [if_neg hk] at ht
    simp only [Prod.mk.injEq] at ht
    obtain ⟨hm', he', hl'⟩ := ht
    unfold shr
    rw [if_neg (by omega), ← hm', ← he', ← hl']

/-- Coq `BinarySingleNaN.shr_fexp_truncate`. -/
theorem shr_fexp_truncate (prec emax : Nat) [PrecGt0 prec] (m e : Int) (l : Location)
    (Hm : 0 ≤ m) (m' e' : Int) (l' : Location)
    (ht : truncate radix2 (fexp prec emax) (m, e, l) = (m', e', l')) :
    shr_fexp prec emax m e l = (shr_record_of_loc m' l', e') :=
  shr_truncate (fexp prec emax) m e l Hm m' e' l' ht


/-! ## 7. Rounding modes — Coq `BinarySingleNaN.v`, section "Rounding modes" -/

namespace SpecFloat

/-- Coq `BinarySingleNaN.is_finite_SF` (the kernel only defines `is_nan`/`sign`
    on `SpecFloat`, so this one is introduced here, exactly where Coq
    introduces it). -/
def is_finite : SpecFloat → Bool
  | .S754_finite _ _ _ => true
  | .S754_zero _ => true
  | _ => false

end SpecFloat

/-- Coq `BinarySingleNaN.round_mode`: the real-valued rounding function of a
    kernel `Mode`. -/
def round_mode : Mode → (ℝ → Int)
  | .mode_NE => ZnearestE
  | .mode_ZR => Ztrunc
  | .mode_DN => Zfloor
  | .mode_UP => Zceil
  | .mode_NA => ZnearestA

/-- Coq `BinarySingleNaN.valid_rnd_round_mode`. -/
instance valid_rnd_round_mode (m : Mode) : Valid_rnd (round_mode m) := by
  cases m
  · show Valid_rnd ZnearestE; exact valid_rnd_N _
  · show Valid_rnd Ztrunc; exact valid_rnd_ZR
  · show Valid_rnd Zfloor; exact valid_rnd_DN
  · show Valid_rnd Zceil; exact valid_rnd_UP
  · show Valid_rnd ZnearestA; exact valid_rnd_NA

/-- Coq `BinarySingleNaN.le_choice_mode_le`. -/
theorem le_choice_mode_le (m : Mode) (sx : Bool) (mx : Int) (lx : Location) :
    mx ≤ choice_mode m sx mx lx ∧ choice_mode m sx mx lx ≤ mx + 1 := by
  cases m <;> simp only [choice_mode] <;>
    first
      | exact ⟨le_refl _, by omega⟩
      | exact le_cond_incr_le _ mx

/-- Coq `BinarySingleNaN.round_mode_choice_mode`: `round_mode` and
    `choice_mode` agree on a bracketed real — this is the bridge from
    CalcRound.lean's five `inbetween_int_*_sign` lemmas to the kernel's
    mode dispatch. -/
theorem round_mode_choice_mode (md : Mode) (x : ℝ) (m : Int) (l : Location)
    (H : Bracket.inbetween_int m |x| l) :
    round_mode md x = cond_Zopp (Rlt_bool x 0) (choice_mode md (Rlt_bool x 0) m l) := by
  cases md
  · exact inbetween_int_NE_sign x m l H
  · exact inbetween_int_ZR_sign x m l H
  · exact inbetween_int_DN_sign x m l H
  · exact inbetween_int_UP_sign x m l H
  · exact inbetween_int_NA_sign x m l H

/-- Coq `BinarySingleNaN.is_nan_binary_overflow`. -/
theorem is_nan_binary_overflow (prec emax : Nat) (m : Mode) (s : Bool) :
    (binary_overflow prec emax m s).is_nan = false := by
  unfold binary_overflow
  cases h : overflow_to_inf m s <;> simp [h, SpecFloat.is_nan]

/-- Coq `BinarySingleNaN.binary_overflow_correct`. -/
theorem binary_overflow_correct (prec emax : Nat) [PrecGt0 prec] [PrecLtEmax prec emax]
    (m : Mode) (s : Bool) :
    SpecFloat.valid_binary prec emax (binary_overflow prec emax m s) = true := by
  have hp := PrecGt0.out (prec := prec)
  have hpe := PrecLtEmax.out (prec := prec) (emax := emax)
  unfold binary_overflow
  cases ho : overflow_to_inf m s
  · rw [if_neg (by simp [ho])]
    show bounded prec emax (Pos.ofNat2 (2 ^ prec - 1)) ((emax : Int) - (prec : Int)) = true
    have hle2 : (2 : Nat) ≤ 2 ^ prec := by
      calc (2 : Nat) = 2 ^ 1 := rfl
        _ ≤ 2 ^ prec := Nat.pow_le_pow_right (by norm_num) hp
    have hn : 0 < 2 ^ prec - 1 := by omega
    have htn : (Pos.ofNat2 (2 ^ prec - 1)).toNat = 2 ^ prec - 1 := Pos.toNat_ofNat2 _ hn
    have hcast : (((2 ^ prec - 1 : Nat) : Nat) : Int) = (2 : Int) ^ prec - 1 := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    -- the maximal mantissa has exactly `prec` binary digits
    have hpowp : Zpower radix2.val ((prec : Nat) : Int) = (2 : Int) ^ prec := by
      rw [Zpower_of_nonneg _ (by positivity)]
      show radix2.val ^ prec = (2 : Int) ^ prec
      rfl
    have hpowm : Zpower radix2.val (((prec : Nat) : Int) - 1) = (2 : Int) ^ (prec - 1) := by
      rw [Zpower_of_nonneg _ (by omega)]
      congr 1
      omega
    have hsplit : (2 : Int) ^ prec = 2 * 2 ^ (prec - 1) := by
      conv_lhs => rw [show prec = (prec - 1) + 1 by omega]
      ring
    have hgt0 : (0 : Int) < 2 ^ (prec - 1) := by positivity
    have habs : |(2 : Int) ^ prec - 1| = (2 : Int) ^ prec - 1 := by
      have : (1 : Int) ≤ (2 : Int) ^ prec := by omega
      rw [abs_of_nonneg (by omega)]
    have hd1 : Zdigits radix2 ((2 : Int) ^ prec - 1) ≤ ((prec : Nat) : Int) := by
      refine Zdigits_le_Zpower radix2 _ _ ?_
      rw [habs, hpowp]
      omega
    have hd2 : ((prec : Nat) : Int) - 1 < Zdigits radix2 ((2 : Int) ^ prec - 1) := by
      refine Zdigits_gt_Zpower radix2 _ _ ?_
      rw [habs, hpowm]
      omega
    have hd : ((Pos.ofNat2 (2 ^ prec - 1)).digits2.toNat : Int) = ((prec : Nat) : Int) := by
      rw [Zpos_digits2_pos, htn, hcast]
      omega
    refine (BinaryFloat.bounded_iff prec emax _ _).mpr ⟨?_, le_refl _⟩
    rw [hd, show ((prec : Nat) : Int) + ((emax : Int) - (prec : Int)) = (emax : Int) by ring]
    exact fexp_emax prec emax
  · rw [if_pos (by simp [ho])]
    rfl

/-- Coq `BinarySingleNaN.binary_fit_aux_correct`. -/
theorem binary_fit_aux_correct (prec emax : Nat) [PrecGt0 prec] [PrecLtEmax prec emax]
    (mode : Mode) (sx : Bool) (mx : Pos) (ex : Int)
    (Cx : canonical_mantissa prec emax mx ex = true) :
    SpecFloat.valid_binary prec emax (binary_fit_aux prec emax mode sx mx ex) = true ∧
      (if Rlt_bool |SF2R (.S754_finite sx mx ex)| (bpow radix2 (emax : Int)) then
        SF2R (binary_fit_aux prec emax mode sx mx ex) = SF2R (.S754_finite sx mx ex) ∧
          (binary_fit_aux prec emax mode sx mx ex).is_finite = true ∧
          (binary_fit_aux prec emax mode sx mx ex).sign = sx
      else binary_fit_aux prec emax mode sx mx ex = binary_overflow prec emax mode sx) := by
  have hmx := Pos.toNat_pos mx
  have habs : |SF2R (SpecFloat.S754_finite sx mx ex)|
      = F2R (⟨((mx.toNat : Nat) : Int), ex⟩ : FlocqFloat radix2) := by
    show |F2R (⟨cond_Zopp sx ((mx.toNat : Nat) : Int), ex⟩ : FlocqFloat radix2)| = _
    rw [← F2R_Zabs, abs_cond_Zopp,
      abs_of_nonneg (by omega : (0 : Int) ≤ ((mx.toNat : Nat) : Int))]
  unfold binary_fit_aux
  by_cases he : ex ≤ (emax : Int) - (prec : Int)
  · rw [if_pos he]
    have hb : bounded prec emax mx ex = true := by
      unfold bounded
      rw [Cx, Bool.true_and, decide_eq_true_eq]
      exact he
    refine ⟨hb, ?_⟩
    rw [if_pos (by
      rw [Rlt_bool, decide_eq_true_eq, habs]
      exact BinaryFloat.bounded_lt_emax prec emax mx ex hb)]
    exact ⟨rfl, rfl, rfl⟩
  · rw [if_neg he]
    refine ⟨binary_overflow_correct prec emax mode sx, ?_⟩
    rw [if_neg ?_]
    rw [Rlt_bool, decide_eq_true_eq, habs]
    intro hlt
    exact he ((BinaryFloat.bounded_iff prec emax mx ex).mp
      (BinaryFloat.bounded_canonical_lt_emax prec emax mx ex
        (BinaryFloat.canonical_canonical_mantissa prec emax false mx ex Cx) hlt)).2

/-! ## 8. `binary_round_aux` — the centerpiece
    Coq `BinarySingleNaN.binary_round_aux_correct'` / `_correct`. -/

/-- Lean-only helper: `binary_round_aux` in equation-passing form (Coq's two
    `let '(mrs, e) := shr_fexp …` are `rewrite`n in place). -/
theorem binary_round_aux_eq (prec emax : Nat) (m : Mode) (sx : Bool) (mx ex : Int)
    (lx : Location) (mrs' : ShrRecord) (e' : Int)
    (h1 : shr_fexp prec emax mx ex lx = (mrs', e'))
    (mrs'' : ShrRecord) (e'' : Int)
    (h2 : shr_fexp prec emax
            (choice_mode m sx mrs'.shr_m (loc_of_shr_record mrs')) e' .loc_Exact
          = (mrs'', e'')) :
    binary_round_aux prec emax m sx mx ex lx =
      (if mrs''.shr_m = 0 then .S754_zero sx
       else if 0 < mrs''.shr_m then
         binary_fit_aux prec emax m sx (Pos.ofNat2 mrs''.shr_m.toNat) e''
       else .S754_nan) := by
  unfold binary_round_aux
  simp only [h1, h2]

/-- Coq `BinarySingleNaN.binary_round_aux_correct'`. -/
theorem binary_round_aux_correct' (prec emax : Nat) [PrecGt0 prec] [PrecLtEmax prec emax]
    (m : Mode) (x : ℝ) (mx ex : Int) (lx : Location) (Px : x ≠ 0)
    (Bx : Bracket.inbetween_float radix2 mx ex |x| lx)
    (Ex : ex ≤ cexp radix2 (fexp prec emax) x) :
    SpecFloat.valid_binary prec emax
        (binary_round_aux prec emax m (Rlt_bool x 0) mx ex lx) = true ∧
      (if Rlt_bool |round radix2 (fexp prec emax) (round_mode m) x|
            (bpow radix2 (emax : Int)) then
        SF2R (binary_round_aux prec emax m (Rlt_bool x 0) mx ex lx)
            = round radix2 (fexp prec emax) (round_mode m) x ∧
          (binary_round_aux prec emax m (Rlt_bool x 0) mx ex lx).is_finite = true ∧
          (binary_round_aux prec emax m (Rlt_bool x 0) mx ex lx).sign = Rlt_bool x 0
      else
        binary_round_aux prec emax m (Rlt_bool x 0) mx ex lx
            = binary_overflow prec emax m (Rlt_bool x 0)) := by
  have hax : 0 < |x| := abs_pos.mpr Px
  have hbnd := Bracket.inbetween_float_bounds radix2 |x| mx ex lx Bx
  have hmx0 : 0 ≤ mx := by
    have h := gt_0_F2R radix2 (mx + 1) ex (lt_trans hax hbnd.2)
    omega
  rcases htr : truncate radix2 (fexp prec emax) (mx, ex, lx) with ⟨m1, e1, l1⟩
  have hshr1 := shr_fexp_truncate prec emax mx ex lx hmx0 m1 e1 l1 htr
  have hExabs : ex ≤ cexp radix2 (fexp prec emax) |x| := by rwa [cexp_abs]
  obtain ⟨H1a, H1b⟩ :=
    truncate_correct_partial' radix2 (fexp prec emax) |x| mx ex lx hax Bx hExabs m1 e1 l1 htr
  have H1c := round_trunc_sign_any_correct' radix2 (fexp prec emax) (round_mode m)
      (choice_mode m) (fun y m' l' h => round_mode_choice_mode m y m' l' h)
      x mx ex lx Bx (Or.inl Ex) m1 e1 l1 htr
  obtain ⟨m1', hm1'⟩ : ∃ z, z = choice_mode m (Rlt_bool x 0) m1 l1 := ⟨_, rfl⟩
  rw [← hm1'] at H1c
  have hm1_0 : 0 ≤ m1 := by
    have hb1 := Bracket.inbetween_float_bounds radix2 |x| m1 e1 l1 H1a
    have h := gt_0_F2R radix2 (m1 + 1) e1 (lt_trans hax hb1.2)
    omega
  have hle := le_choice_mode_le m (Rlt_bool x 0) m1 l1
  rw [← hm1'] at hle
  have hm1'0 : 0 ≤ m1' := le_trans hm1_0 hle.1
  have Hr : |round radix2 (fexp prec emax) (round_mode m) x|
      = F2R (⟨m1', e1⟩ : FlocqFloat radix2) := by
    rw [H1c, ← F2R_Zabs, abs_cond_Zopp, abs_of_nonneg hm1'0]
  rcases htr2 : truncate radix2 (fexp prec emax) (m1', e1, .loc_Exact) with ⟨m2, e2, l2⟩
  have hshr2 := shr_fexp_truncate prec emax m1' e1 .loc_Exact hm1'0 m2 e2 l2 htr2
  have hres : binary_round_aux prec emax m (Rlt_bool x 0) mx ex lx =
      (if m2 = 0 then .S754_zero (Rlt_bool x 0)
       else if 0 < m2 then
         binary_fit_aux prec emax m (Rlt_bool x 0) (Pos.ofNat2 m2.toNat) e2
       else .S754_nan) := by
    have h := binary_round_aux_eq prec emax m (Rlt_bool x 0) mx ex lx
      (shr_record_of_loc m1 l1) e1 hshr1 (shr_record_of_loc m2 l2) e2
      (by rw [shr_m_shr_record_of_loc, loc_of_shr_record_of_loc, ← hm1']; exact hshr2)
    rwa [shr_m_shr_record_of_loc] at h
  rw [hres]
  by_cases hz : m1' = 0
  · -- the rounded value is zero
    have hm2 : m2 = 0 := by
      rw [hz] at htr2
      exact truncate_0 radix2 (fexp prec emax) e1 .loc_Exact m2 e2 l2 htr2
    have hrx : round radix2 (fexp prec emax) (round_mode m) x = 0 := by
      rw [H1c, hz, cond_Zopp_0, F2R_0]
    rw [if_pos hm2, hrx, abs_zero]
    refine ⟨rfl, ?_⟩
    rw [if_pos (by rw [Rlt_bool, decide_eq_true_eq]; exact bpow_gt_0 radix2 _)]
    exact ⟨rfl, rfl, rfl⟩
  · -- the rounded value is nonzero
    have hm1'pos : 0 < m1' := by omega
    have hrpos : (0 : ℝ) < F2R (⟨m1', e1⟩ : FlocqFloat radix2) :=
      F2R_gt_0 radix2 _ hm1'pos
    have hrne : round radix2 (fexp prec emax) (round_mode m) x ≠ 0 := by
      intro h0
      rw [h0, abs_zero] at Hr
      exact absurd Hr.symm (ne_of_gt hrpos)
    -- `e1` is below the canonical exponent of the rounded value
    have hmagr : mag radix2 (F2R (⟨m1', e1⟩ : FlocqFloat radix2))
        = Zdigits radix2 m1' + e1 := mag_F2R_Zdigits radix2 m1' e1 (by omega)
    have He : e1 ≤ fexp prec emax (Zdigits radix2 m1' + e1) := by
      have hcx : e1 = cexp radix2 (fexp prec emax) x := by rw [H1b, cexp_abs]
      have hcr := cexp_round_ge radix2 (fexp prec emax) (round_mode m) x hrne
      have hcexp : fexp prec emax (Zdigits radix2 m1' + e1)
          = cexp radix2 (fexp prec emax) (round radix2 (fexp prec emax) (round_mode m) x) := by
        unfold cexp
        rw [← hmagr, ← Hr, mag_abs]
      rw [hcexp, hcx]
      exact hcr
    have Hfmt : generic_format radix2 (fexp prec emax) (F2R (⟨m1', e1⟩ : FlocqFloat radix2)) := by
      rw [← Hr]
      exact generic_format_abs radix2 (fexp prec emax) _
        (generic_format_round radix2 (fexp prec emax) (round_mode m) x)
    obtain ⟨H3, H4⟩ := truncate_correct_format radix2 (fexp prec emax) m1' e1
      (by omega) Hfmt He m2 e2 l2 htr2
    have hm2pos : 0 < m2 := gt_0_F2R radix2 m2 e2 (by rw [← H3]; exact hrpos)
    rw [if_neg (by omega), if_pos hm2pos]
    -- the truncated pair is canonical, so `binary_fit_aux_correct` applies
    have htn : (Pos.ofNat2 m2.toNat).toNat = m2.toNat := Pos.toNat_ofNat2 _ (by omega)
    have hdig : (((Pos.ofNat2 m2.toNat).digits2.toNat : Nat) : Int) = Zdigits radix2 m2 := by
      rw [Zpos_digits2_pos, htn, Int.toNat_of_nonneg (by omega)]
    have hcan : canonical_mantissa prec emax (Pos.ofNat2 m2.toNat) e2 = true := by
      unfold canonical_mantissa
      rw [decide_eq_true_eq, hdig]
      have : cexp radix2 (fexp prec emax) (F2R (⟨m2, e2⟩ : FlocqFloat radix2))
          = fexp prec emax (Zdigits radix2 m2 + e2) := by
        unfold cexp
        rw [mag_F2R_Zdigits radix2 m2 e2 (by omega)]
      rw [← this, ← H3]
      exact H4.symm
    have hval : SF2R (SpecFloat.S754_finite (Rlt_bool x 0) (Pos.ofNat2 m2.toNat) e2)
        = round radix2 (fexp prec emax) (round_mode m) x := by
      show F2R (⟨cond_Zopp (Rlt_bool x 0)
        (((Pos.ofNat2 m2.toNat).toNat : Nat) : Int), e2⟩ : FlocqFloat radix2) = _
      rw [htn, Int.toNat_of_nonneg (by omega), H1c, F2R_cond_Zopp, F2R_cond_Zopp, ← H3]
    have hfit := binary_fit_aux_correct prec emax m (Rlt_bool x 0) (Pos.ofNat2 m2.toNat) e2 hcan
    rw [hval] at hfit
    exact hfit


/-- Coq `BinarySingleNaN.binary_round_aux_correct`.
    Adaptation: Coq's mantissa is a `positive` (`Zpos mx`); here it is an
    `Int` with an explicit `0 < mx`. -/
theorem binary_round_aux_correct (prec emax : Nat) [PrecGt0 prec] [PrecLtEmax prec emax]
    (m : Mode) (x : ℝ) (mx ex : Int) (lx : Location) (Hmx : 0 < mx)
    (Bx : Bracket.inbetween_float radix2 mx ex |x| lx)
    (Ex : ex ≤ fexp prec emax (Zdigits radix2 mx + ex)) :
    SpecFloat.valid_binary prec emax
        (binary_round_aux prec emax m (Rlt_bool x 0) mx ex lx) = true ∧
      (if Rlt_bool |round radix2 (fexp prec emax) (round_mode m) x|
            (bpow radix2 (emax : Int)) then
        SF2R (binary_round_aux prec emax m (Rlt_bool x 0) mx ex lx)
            = round radix2 (fexp prec emax) (round_mode m) x ∧
          (binary_round_aux prec emax m (Rlt_bool x 0) mx ex lx).is_finite = true ∧
          (binary_round_aux prec emax m (Rlt_bool x 0) mx ex lx).sign = Rlt_bool x 0
      else
        binary_round_aux prec emax m (Rlt_bool x 0) mx ex lx
            = binary_overflow prec emax m (Rlt_bool x 0)) := by
  have hb := Bracket.inbetween_float_bounds radix2 |x| mx ex lx Bx
  have hax : 0 < |x| := lt_of_lt_of_le (F2R_gt_0 radix2 _ Hmx) hb.1
  have Px : x ≠ 0 := by
    intro h
    rw [h, abs_zero] at hax
    exact lt_irrefl 0 hax
  have hcx : cexp radix2 (fexp prec emax) |x| = fexp prec emax (Zdigits radix2 mx + ex) :=
    cexp_inbetween_float radix2 (fexp prec emax) |x| mx ex lx hax Bx (Or.inr Ex)
  refine binary_round_aux_correct' prec emax m x mx ex lx Px Bx ?_
  rw [← cexp_abs, hcx]
  exact Ex

/-! ## 9. `shl_align` and `binary_round` — Coq `BinarySingleNaN.v`,
    section "Normalization and rounding". -/

/-- Coq `BinarySingleNaN.shl_align_correct'` (equation-passing style). -/
theorem shl_align_correct' (mx : Pos) (ex e : Int) (He : e ≤ ex) (mx' : Pos) (ex' : Int)
    (h : shl_align mx ex e = (mx', ex')) :
    F2R (⟨((mx'.toNat : Nat) : Int), e⟩ : FlocqFloat radix2)
      = F2R (⟨((mx.toNat : Nat) : Int), ex⟩ : FlocqFloat radix2) ∧ ex' = e := by
  unfold shl_align at h
  by_cases hlt : e < ex
  · rw [if_pos hlt] at h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    subst h1
    subst h2
    refine ⟨?_, rfl⟩
    rw [F2R_change_exp radix2 e ((mx.toNat : Nat) : Int) ex He]
    have hsh : (((Pos.shiftl_nat mx (ex - e).toNat).toNat : Nat) : Int)
        = ((mx.toNat : Nat) : Int) * Zpower radix2.val (ex - e) := by
      rw [toNat_shiftl_nat, Zpower_of_nonneg _ (by omega)]
      push_cast
      rfl
    rw [hsh]
  · rw [if_neg hlt] at h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    subst h1
    subst h2
    have hee : ex = e := by omega
    subst hee
    exact ⟨rfl, rfl⟩

/-- Coq `BinarySingleNaN.shl_align_correct` (equation-passing style). -/
theorem shl_align_correct (mx : Pos) (ex ex' : Int) (mx'' : Pos) (ex'' : Int)
    (h : shl_align mx ex ex' = (mx'', ex'')) :
    F2R (⟨((mx.toNat : Nat) : Int), ex⟩ : FlocqFloat radix2)
      = F2R (⟨((mx''.toNat : Nat) : Int), ex''⟩ : FlocqFloat radix2) ∧ ex'' ≤ ex' := by
  by_cases hle : ex' ≤ ex
  · obtain ⟨h1, h2⟩ := shl_align_correct' mx ex ex' hle mx'' ex'' h
    rw [h2]
    exact ⟨h1.symm, le_refl _⟩
  · unfold shl_align at h
    rw [if_neg (by omega)] at h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    subst h1
    subst h2
    exact ⟨rfl, by omega⟩

/-- Coq `BinarySingleNaN.snd_shl_align`. -/
theorem snd_shl_align (mx : Pos) (ex ex' : Int) (He : ex' ≤ ex) :
    (shl_align mx ex ex').2 = ex' := by
  rcases hsa : shl_align mx ex ex' with ⟨mx'', ex''⟩
  exact (shl_align_correct' mx ex ex' He mx'' ex'' hsa).2

/-- Coq `BinarySingleNaN.shl_align_fexp_correct` (equation-passing style). -/
theorem shl_align_fexp_correct (prec emax : Nat) (mx : Pos) (ex : Int)
    (mx' : Pos) (ex' : Int) (h : shl_align_fexp prec emax mx ex = (mx', ex')) :
    F2R (⟨((mx.toNat : Nat) : Int), ex⟩ : FlocqFloat radix2)
        = F2R (⟨((mx'.toNat : Nat) : Int), ex'⟩ : FlocqFloat radix2) ∧
      ex' ≤ fexp prec emax (Zdigits radix2 ((mx'.toNat : Nat) : Int) + ex') := by
  unfold shl_align_fexp at h
  obtain ⟨H1, H2⟩ := shl_align_correct mx ex _ mx' ex' h
  refine ⟨H1, ?_⟩
  have hmx := Pos.toNat_pos mx
  have hmx' := Pos.toNat_pos mx'
  have hmag : Zdigits radix2 ((mx'.toNat : Nat) : Int) + ex'
      = Zdigits radix2 ((mx.toNat : Nat) : Int) + ex := by
    rw [← mag_F2R_Zdigits radix2 _ ex' (by omega), ← H1,
      mag_F2R_Zdigits radix2 _ ex (by omega)]
  rw [hmag, Zdigits_digits2 mx]
  exact H2

/-- Coq `BinarySingleNaN.binary_round_correct`. -/
theorem binary_round_correct (prec emax : Nat) [PrecGt0 prec] [PrecLtEmax prec emax]
    (m : Mode) (sx : Bool) (mx : Pos) (ex : Int) :
    SpecFloat.valid_binary prec emax (binary_round prec emax m sx mx ex) = true ∧
      (if Rlt_bool |round radix2 (fexp prec emax) (round_mode m)
              (F2R (⟨cond_Zopp sx ((mx.toNat : Nat) : Int), ex⟩ : FlocqFloat radix2))|
            (bpow radix2 (emax : Int)) then
        SF2R (binary_round prec emax m sx mx ex)
            = round radix2 (fexp prec emax) (round_mode m)
                (F2R (⟨cond_Zopp sx ((mx.toNat : Nat) : Int), ex⟩ : FlocqFloat radix2)) ∧
          (binary_round prec emax m sx mx ex).is_finite = true ∧
          (binary_round prec emax m sx mx ex).sign = sx
      else binary_round prec emax m sx mx ex = binary_overflow prec emax m sx) := by
  have hmx := Pos.toNat_pos mx
  rcases hsa : shl_align_fexp prec emax mx ex with ⟨mz, ez⟩
  obtain ⟨H1, H2⟩ := shl_align_fexp_correct prec emax mx ex mz ez hsa
  have hmz := Pos.toNat_pos mz
  have hb : binary_round prec emax m sx mx ex
      = binary_round_aux prec emax m sx ((mz.toNat : Nat) : Int) ez .loc_Exact := by
    unfold binary_round
    rw [hsa]
  obtain ⟨x, hxdef⟩ : ∃ y : ℝ,
      y = F2R (⟨cond_Zopp sx ((mx.toNat : Nat) : Int), ex⟩ : FlocqFloat radix2) := ⟨_, rfl⟩
  have hsx : Rlt_bool x 0 = sx := by
    rw [hxdef]
    cases sx
    · refine Rlt_bool_false (F2R_ge_0 radix2 _ ?_)
      rw [show ((⟨cond_Zopp false ((mx.toNat : Nat) : Int), ex⟩ : FlocqFloat radix2)).Fnum
            = ((mx.toNat : Nat) : Int) from rfl]
      omega
    · refine Rlt_bool_true (F2R_lt_0 radix2 _ ?_)
      rw [show ((⟨cond_Zopp true ((mx.toNat : Nat) : Int), ex⟩ : FlocqFloat radix2)).Fnum
            = -((mx.toNat : Nat) : Int) from rfl]
      omega
  have hax : |x| = F2R (⟨((mz.toNat : Nat) : Int), ez⟩ : FlocqFloat radix2) := by
    rw [hxdef, ← F2R_Zabs, abs_cond_Zopp,
      abs_of_nonneg (by omega : (0 : Int) ≤ ((mx.toNat : Nat) : Int))]
    exact H1
  have hbx : Bracket.inbetween_float radix2 ((mz.toNat : Nat) : Int) ez |x| .loc_Exact :=
    Bracket.inbetween.inbetween_Exact hax
  rw [hb, ← hxdef, ← hsx]
  exact binary_round_aux_correct prec emax m x ((mz.toNat : Nat) : Int) ez .loc_Exact
    (by omega) hbx H2

/-- Lean-only helper: a finite `SpecFloat` is not a NaN. -/
theorem SpecFloat.not_nan_of_is_finite {v : SpecFloat} (h : v.is_finite = true) :
    v.is_nan = false := by
  cases v <;> first | rfl | exact absurd h (by simp [SpecFloat.is_finite])

/-- Coq `BinarySingleNaN.is_nan_binary_round`. -/
theorem is_nan_binary_round (prec emax : Nat) [PrecGt0 prec] [PrecLtEmax prec emax]
    (m : Mode) (sx : Bool) (mx : Pos) (ex : Int) :
    (binary_round prec emax m sx mx ex).is_nan = false := by
  obtain ⟨_, h⟩ := binary_round_correct prec emax m sx mx ex
  split at h
  · exact SpecFloat.not_nan_of_is_finite h.2.1
  · rw [h]
    exact is_nan_binary_overflow prec emax m sx

/-! ## 10. `binary_normalize` — Coq `BinarySingleNaN.binary_normalize_correct`.

    Coq's `binary_normalize` returns a `binary_float` (built with `SF2B` and the
    proof from `binary_round_correct`).  LCC's kernel splits this into the
    SF-level `LCC.Flocq.binary_normalize` (= Coq stdlib
    `SpecFloat.binary_normalize` at `mode_NE`, mode-parameterized) and the
    payload-level `BinaryFloat.binary_normalize`, which re-checks `bounded`
    and falls back to `+0` on the (unreachable) failures.  We prove the
    SF-level statement first and then discharge the fallbacks. -/

/-- Coq `BinarySingleNaN.binary_normalize_correct`, at the SF level.
    (Coq's `B2R`/`is_finite`/`Bsign` are `SF2R`/`is_finite`/`sign` here;
    the `valid_binary` conjunct is Coq's `proj1 (binary_round_correct …)`,
    which Coq consumes silently inside `SF2B`.) -/
theorem binary_normalize_correct (prec emax : Nat) [PrecGt0 prec] [PrecLtEmax prec emax]
    (m : Mode) (mz e : Int) (szero : Bool) :
    SpecFloat.valid_binary prec emax (Flocq.binary_normalize prec emax m mz e szero) = true ∧
      (if Rlt_bool |round radix2 (fexp prec emax) (round_mode m)
              (F2R (⟨mz, e⟩ : FlocqFloat radix2))| (bpow radix2 (emax : Int)) then
        SF2R (Flocq.binary_normalize prec emax m mz e szero)
            = round radix2 (fexp prec emax) (round_mode m)
                (F2R (⟨mz, e⟩ : FlocqFloat radix2)) ∧
          (Flocq.binary_normalize prec emax m mz e szero).is_finite = true ∧
          (Flocq.binary_normalize prec emax m mz e szero).sign =
            (match Rcompare (F2R (⟨mz, e⟩ : FlocqFloat radix2)) 0 with
             | .eq => szero | .lt => true | .gt => false)
      else Flocq.binary_normalize prec emax m mz e szero
            = binary_overflow prec emax m
                (Rlt_bool (F2R (⟨mz, e⟩ : FlocqFloat radix2)) 0)) := by
  unfold Flocq.binary_normalize
  by_cases hz : mz = 0
  · subst hz
    rw [if_pos rfl, F2R_0, round_0, abs_zero,
      if_pos (by rw [Rlt_bool, decide_eq_true_eq]; exact bpow_gt_0 radix2 _),
      Rcompare_Eq rfl]
    exact ⟨rfl, rfl, rfl, rfl⟩
  · rw [if_neg hz]
    by_cases hp : 0 < mz
    · rw [if_pos hp]
      have htn : (Pos.ofNat2 mz.toNat).toNat = mz.toNat := Pos.toNat_ofNat2 _ (by omega)
      have hval : F2R (⟨cond_Zopp false (((Pos.ofNat2 mz.toNat).toNat : Nat) : Int), e⟩ :
          FlocqFloat radix2) = F2R (⟨mz, e⟩ : FlocqFloat radix2) := by
        rw [htn, Int.toNat_of_nonneg (by omega)]
        rfl
      have hc := binary_round_correct prec emax m false (Pos.ofNat2 mz.toNat) e
      rw [hval] at hc
      refine ⟨hc.1, ?_⟩
      have hgt : Rcompare (F2R (⟨mz, e⟩ : FlocqFloat radix2)) 0 = .gt :=
        Rcompare_Gt (F2R_gt_0 radix2 _ hp)
      have hlt : Rlt_bool (F2R (⟨mz, e⟩ : FlocqFloat radix2)) 0 = false :=
        Rlt_bool_false (F2R_ge_0 radix2 _ hp.le)
      rw [hgt, hlt]
      exact hc.2
    · rw [if_neg hp]
      have hneg : mz < 0 := by omega
      have htn : (Pos.ofNat2 (-mz).toNat).toNat = (-mz).toNat := Pos.toNat_ofNat2 _ (by omega)
      have hval : F2R (⟨cond_Zopp true (((Pos.ofNat2 (-mz).toNat).toNat : Nat) : Int), e⟩ :
          FlocqFloat radix2) = F2R (⟨mz, e⟩ : FlocqFloat radix2) := by
        have hcz : cond_Zopp true (-mz) = mz := by
          show -(-mz) = mz
          ring
        rw [htn, Int.toNat_of_nonneg (by omega), hcz]
      have hc := binary_round_correct prec emax m true (Pos.ofNat2 (-mz).toNat) e
      rw [hval] at hc
      refine ⟨hc.1, ?_⟩
      have hlt0 : Rcompare (F2R (⟨mz, e⟩ : FlocqFloat radix2)) 0 = .lt :=
        Rcompare_Lt (F2R_lt_0 radix2 _ hneg)
      have hlt : Rlt_bool (F2R (⟨mz, e⟩ : FlocqFloat radix2)) 0 = true :=
        Rlt_bool_true (F2R_lt_0 radix2 _ hneg)
      rw [hlt0, hlt]
      exact hc.2

/-- Coq `BinarySingleNaN.is_nan_binary_normalize`, at the SF level. -/
theorem is_nan_binary_normalize (prec emax : Nat) [PrecGt0 prec] [PrecLtEmax prec emax]
    (m : Mode) (mz e : Int) (szero : Bool) :
    (Flocq.binary_normalize prec emax m mz e szero).is_nan = false := by
  obtain ⟨_, h⟩ := binary_normalize_correct prec emax m mz e szero
  split at h
  · exact SpecFloat.not_nan_of_is_finite h.2.1
  · rw [h]
    exact is_nan_binary_overflow prec emax m _

namespace BinaryFloat

variable {prec emax : Nat}

/-- Coq `BinarySingleNaN.is_nan_SF_B2SF`. -/
theorem is_nan_B2SF (x : BinaryFloat prec emax) : x.B2SF.is_nan = x.is_nan := by
  cases x <;> rfl

/-- Coq `BinarySingleNaN.is_finite_SF_B2SF`. -/
theorem is_finite_SF_B2SF (x : BinaryFloat prec emax) :
    x.B2SF.is_finite = x.is_finite := by
  cases x <;> rfl

/-- Coq `BinarySingleNaN.Bsign_SF2B`, in `B2SF` direction (the payload-carrying
    `B754_nan` has a sign, `S754_nan` does not — hence the hypothesis). -/
theorem sign_B2SF (x : BinaryFloat prec emax) (h : x.is_nan = false) :
    x.B2SF.sign = x.Bsign := by
  cases x with
  | B754_nan s pl hp => exact absurd h (by simp [is_nan])
  | B754_zero s => rfl
  | B754_infinity s => rfl
  | B754_finite s mm ee hb => rfl

/-- The payload-carrying `BinaryFloat.binary_normalize` really decodes the
    SF-level `binary_normalize`: neither of the kernel's two "unreachable"
    fallback branches (`S754_nan`, failed `bounded` re-check) is ever taken.
    This is what Coq gets for free from `SF2B` + `proj1
    (binary_round_correct …)`. -/
theorem B2SF_binary_normalize (prec emax : Nat) [PrecGt0 prec] [PrecLtEmax prec emax]
    (m : Mode) (mz e : Int) (szero : Bool) :
    (BinaryFloat.binary_normalize (prec := prec) (emax := emax) m mz e szero).B2SF
      = Flocq.binary_normalize prec emax m mz e szero := by
  have hv := (binary_normalize_correct prec emax m mz e szero).1
  have hn := is_nan_binary_normalize prec emax m mz e szero
  unfold BinaryFloat.binary_normalize
  revert hv hn
  generalize Flocq.binary_normalize prec emax m mz e szero = v
  intro hv hn
  cases v with
  | S754_zero s => rfl
  | S754_infinity s => rfl
  | S754_nan => exact absurd hn (by simp [SpecFloat.is_nan])
  | S754_finite s mm ee =>
      simp only [SpecFloat.valid_binary] at hv
      simp only [dif_pos hv]
      rfl

/-- Coq `BinarySingleNaN.binary_normalize_correct` at the payload-carrying
    level (Coq `Binary.binary_normalize` has the same statement). -/
theorem binary_normalize_correct (prec emax : Nat) [PrecGt0 prec] [PrecLtEmax prec emax]
    (m : Mode) (mz e : Int) (szero : Bool) :
    (if Rlt_bool |round radix2 (fexp prec emax) (round_mode m)
            (F2R (⟨mz, e⟩ : FlocqFloat radix2))| (bpow radix2 (emax : Int)) then
      (BinaryFloat.binary_normalize (prec := prec) (emax := emax) m mz e szero).B2R
          = round radix2 (fexp prec emax) (round_mode m)
              (F2R (⟨mz, e⟩ : FlocqFloat radix2)) ∧
        (BinaryFloat.binary_normalize (prec := prec) (emax := emax) m mz e szero).is_finite
          = true ∧
        (BinaryFloat.binary_normalize (prec := prec) (emax := emax) m mz e szero).Bsign =
          (match Rcompare (F2R (⟨mz, e⟩ : FlocqFloat radix2)) 0 with
           | .eq => szero | .lt => true | .gt => false)
    else
      (BinaryFloat.binary_normalize (prec := prec) (emax := emax) m mz e szero).B2SF
          = binary_overflow prec emax m
              (Rlt_bool (F2R (⟨mz, e⟩ : FlocqFloat radix2)) 0)) := by
  have hbr := B2SF_binary_normalize prec emax m mz e szero
  have hn : (BinaryFloat.binary_normalize (prec := prec) (emax := emax) m mz e szero).is_nan
      = false := by
    rw [← is_nan_B2SF, hbr]
    exact is_nan_binary_normalize prec emax m mz e szero
  obtain ⟨_, h⟩ := _root_.LCC.Flocq.binary_normalize_correct prec emax m mz e szero
  split at h
  · rename_i hcond
    rw [if_pos hcond]
    refine ⟨?_, ?_, ?_⟩
    · rw [← SF2R_B2SF, hbr]; exact h.1
    · rw [← is_finite_SF_B2SF, hbr]; exact h.2.1
    · rw [← sign_B2SF _ hn, hbr]; exact h.2.2
  · rename_i hcond
    rw [if_neg hcond, hbr]
    exact h

/-! ## 11. The CompCert `IEEE754_extra` entry point -/

/-- CompCert `IEEE754_extra.BofZ_correct` (`/home/degen2/lcc/lib/IEEE754_extra.v`).
    Adaptation: CompCert states the overflow branch with `B2FF` (Flocq
    `Binary.v`'s payload-carrying `full_float`); the kernel's
    `binary_overflow` produces a `SpecFloat`, so we state it with `B2SF`.
    `Z.ltb n 0` is `decide (n < 0)`. -/
theorem BofZ_correct (prec emax : Nat) [PrecGt0 prec] [PrecLtEmax prec emax] (n : Int) :
    (if Rlt_bool |round radix2 (fexp prec emax) (round_mode .mode_NE) ((n : Int) : ℝ)|
          (bpow radix2 (emax : Int)) then
      (BofZ (prec := prec) (emax := emax) n).B2R
          = round radix2 (fexp prec emax) (round_mode .mode_NE) ((n : Int) : ℝ) ∧
        (BofZ (prec := prec) (emax := emax) n).is_finite = true ∧
        (BofZ (prec := prec) (emax := emax) n).Bsign = decide (n < 0)
    else
      (BofZ (prec := prec) (emax := emax) n).B2SF
          = binary_overflow prec emax .mode_NE (decide (n < 0))) := by
  have hF2R : F2R (⟨n, 0⟩ : FlocqFloat radix2) = ((n : Int) : ℝ) := by
    show ((n : Int) : ℝ) * bpow radix2 0 = _
    rw [show bpow radix2 (0 : Int) = 1 from zpow_zero _, mul_one]
  have hlt : Rlt_bool ((n : Int) : ℝ) 0 = decide (n < 0) := by
    unfold Rlt_bool
    refine decide_eq_decide.mpr ⟨fun hh => ?_, fun hh => ?_⟩
    · exact_mod_cast hh
    · exact_mod_cast hh
  have hsign : (match Rcompare ((n : Int) : ℝ) 0 with
      | .eq => false | .lt => true | .gt => false) = decide (n < 0) := by
    rw [show (0 : ℝ) = ((0 : Int) : ℝ) by norm_num, Rcompare_IZR]
    unfold Zcompare
    by_cases h0 : n < 0
    · rw [if_pos h0, decide_eq_true h0]
    · rw [if_neg h0, decide_eq_false h0]
      by_cases h1 : n = 0 <;> simp [h1]
  have h := binary_normalize_correct prec emax (.mode_NE) n 0 false
  rw [hF2R] at h
  unfold BofZ
  split at h
  · rename_i hc
    rw [if_pos hc]
    exact ⟨h.1, h.2.1, by rw [h.2.2, hsign]⟩
  · rename_i hc
    rw [if_neg hc, h, hlt]

end BinaryFloat

end

end LCC.Flocq
