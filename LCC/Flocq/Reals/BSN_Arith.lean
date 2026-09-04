/-
  LCC — Lean C Compiler
  Port of Flocq's `IEEE754/BinarySingleNaN.v` (Flocq 4.2.2), wave 2a:
  `shr_limit`, multiplication (`Bmult_correct_aux`, `Bmult_correct`),
  addition (`Fplus_naive_correct`, `sign_plus_overflow`, `Bplus_correct`) and
  subtraction (`Bminus_correct`), plus CompCert's `Bplus_commut` /
  `Bmult_commut` (`lib/IEEE754_extra.v`).

  Source of truth: /home/degen2/lcc/flocq/IEEE754/BinarySingleNaN.v
  (+ /home/degen2/lcc/flocq/IEEE754/Binary.v for the payload-carrying
  statements, /home/degen2/lcc/lib/IEEE754_extra.v for the commutativity laws).

  ## Adaptations (continuing LCC/Flocq/Reals/BSN.lean's conventions)

  - Each Coq `BinarySingleNaN.Bop_correct` is stated twice: once at the
    `SpecFloat` level (`SFmul_correct`, `SFadd_correct`, `SFsub_correct` —
    Coq's payload-free `binary_float` is LCC's `SpecFloat`, so `B2R` is
    `SF2R`, `is_finite` is `SpecFloat.is_finite`, `Bsign` is
    `SpecFloat.sign`, and Coq's implicit `valid_binary` proof is an explicit
    conjunct/hypothesis), and once at the payload-carrying level
    (`BinaryFloat.Bmult_correct`, …, Coq `Binary.v`'s statements), obtained by
    transporting through `SF2B`/`B2SF` with the `*_SF2B` lemmas of §2.
  - Coq `Binary.v` states the overflow branch with `B2FF`; the kernel's
    `binary_overflow` produces a `SpecFloat`, so it is stated with `B2SF`
    (as `BSN.lean`'s `BofZ_correct` already does).
  - The kernel's `SFmul` passes `(mx.toNat : Int) * (my.toNat : Int)` where
    Coq passes `Zpos (mx * my)`; the statements follow the kernel.
  - The kernel's `Bplus` writes `szero` as `(m == .mode_DN)`; Coq's
    `match m with mode_DN => true | _ => false end` is the same Bool.
  - Coq's `Bminus_correct` goes through `Bopp`; the kernel has no
    `SpecFloat`-level opposite, so `SpecFloat.opp` (Coq
    `BinarySingleNaN.Bopp`) is introduced here and `SFsub_eq_SFadd_opp`
    reduces `SFsub` to `SFadd`, exactly as Coq's proof does.
-/

import LCC.Flocq.Reals.BSN
import LCC.Flocq.Reals.Operations
import LCC.Flocq.Reals.BSN_DivSqrt  -- shared SF2B-transport lemmas (is_nan/is_finite/Bsign/B2SF_SF2B, B2SF_of_is_nan)

namespace LCC.Flocq

noncomputable section

open Bracket

/-! ## 1. `shr_limit` — Coq `BinarySingleNaN.v`, section "Truncation"
    (the one §6 lemma of BSN.lean not ported by wave 1). -/

/-- Lean-only helper: `Nat.repeat` can also be peeled from the inside
    (Coq's `shr_limit` induction steps `iter_nat f (S n) x = iter_nat n (f x)`). -/
theorem Nat_repeat_succ_inner {α : Type} (f : α → α) :
    ∀ (n : Nat) (a : α), Nat.repeat f (n + 1) a = Nat.repeat f n (f a) := by
  intro n
  induction n with
  | zero => intro a; rfl
  | succ n ih =>
    intro a
    show f (Nat.repeat f (n + 1) a) = f (Nat.repeat f n (f a))
    rw [ih]

/-- Lean-only helper: the inner induction of Coq's `shr_limit`
    (`induction (nat_of_P p)`), on the kernel's `Nat.repeat shr_1`. -/
theorem shr_limit_aux : ∀ (k : Nat) (mrs : ShrRecord),
    (0 < mrs.shr_m ∨ (mrs.shr_m = 0 ∧ (mrs.shr_r || mrs.shr_s) = true)) →
    mrs.shr_m < 2 ^ k →
    Nat.repeat shr_1 (k + 1) mrs = ⟨0, false, true⟩ := by
  intro k
  induction k with
  | zero =>
    intro mrs H0 H1
    obtain ⟨m, r, s⟩ := mrs
    simp only [pow_zero] at H0 H1
    have hm : m = 0 := by rcases H0 with h | ⟨h, _⟩ <;> omega
    subst hm
    have hrs : (r || s) = true := by
      rcases H0 with h | ⟨_, h⟩
      · omega
      · exact h
    show shr_1 ⟨0, r, s⟩ = _
    rw [shr_1_eq 0 r s le_rfl, hrs]
    simp
  | succ k ih =>
    intro mrs H0 H1
    rw [Nat_repeat_succ_inner]
    have hm0 : 0 ≤ mrs.shr_m := by rcases H0 with h | ⟨h, _⟩ <;> omega
    obtain ⟨m, r, s⟩ := mrs
    simp only at H0 H1 hm0
    rw [pow_succ] at H1
    apply ih
    · rw [shr_1_eq m r s hm0]
      simp only
      by_cases hp : 0 < m / 2
      · exact Or.inl hp
      · refine Or.inr ⟨by omega, ?_⟩
        rcases H0 with h | ⟨h, hrs⟩
        · have h1 : m = 1 := by omega
          subst h1
          simp
        · subst h
          simpa using hrs
    · rw [shr_1_eq m r s hm0]
      simp only
      omega

/-- Coq `BinarySingleNaN.shr_limit` (BinarySingleNaN.v:1000): shifting a nonzero-or-sticky record right
    by more places than it has digits leaves only the sticky bit.
    Adaptation: Coq's `radix2 ^ (n - 1)` (`Z.pow`) is `Zpower radix2.val (n - 1)`;
    the nested `Pos.iter`/`nat` induction is `shr_limit_aux` on `n.toNat`. -/
theorem shr_limit (mrs : ShrRecord) (e n : Int)
    (H0 : 0 < mrs.shr_m ∨ (mrs.shr_m = 0 ∧ (mrs.shr_r || mrs.shr_s) = true))
    (H1 : mrs.shr_m < Zpower radix2.val (n - 1)) :
    (shr mrs e n).1 = ⟨0, false, true⟩ := by
  have hm0 : 0 ≤ mrs.shr_m := by rcases H0 with h | ⟨h, _⟩ <;> omega
  have hn : 0 < n := by
    by_contra hn
    have hz : Zpower radix2.val (n - 1) = 0 := by
      unfold Zpower
      rw [if_neg (by omega)]
    rw [hz] at H1
    omega
  unfold shr
  rw [if_pos hn]
  simp only
  rw [show n.toNat = (n.toNat - 1) + 1 by omega]
  apply shr_limit_aux (n.toNat - 1) mrs H0
  rw [Zpower_of_nonneg _ (by omega), show (n - 1).toNat = n.toNat - 1 by omega] at H1
  exact H1

/-! ## 2. `SF2B` transport lemmas — Coq `BinarySingleNaN.is_finite_SF2B`,
    `Bsign_SF2B`, `B2SF_SF2B`, `is_nan_SF2B` (BSN.lean has `B2R_SF2B`).
    As there, the hypothesis is the decidable `valid_binary` check. -/

namespace BinaryFloat

variable {prec emax : Nat}

/-- Coq `BinarySingleNaN.valid_binary_B2SF` (BinarySingleNaN.v:113, through `B2BSN`). -/
theorem valid_binary_B2SF (x : BinaryFloat prec emax) :
    SpecFloat.valid_binary prec emax x.B2SF = true := by
  cases x with
  | B754_zero s => rfl
  | B754_infinity s => rfl
  | B754_nan s pl hp => rfl
  | B754_finite s m e hb => exact hb

/-- Lean-only helper: a finite float is not a NaN. -/
theorem is_nan_eq_false_of_is_finite (x : BinaryFloat prec emax) (h : x.is_finite = true) :
    x.is_nan = false := by
  cases x with
  | B754_nan s pl hp => exact absurd h (by simp [is_finite])
  | B754_zero _ => rfl
  | B754_infinity _ => rfl
  | B754_finite _ _ _ _ => rfl

end BinaryFloat

/-! ## 3. Multiplication — Coq `BinarySingleNaN.v`, section "Multiplication" -/

/-- Lean-only helper: `cond_Zopp true` is negation (Coq: `simpl`). -/
theorem cond_Zopp_true (m : Int) : cond_Zopp true m = -m := rfl

/-- Lean-only helper: `cond_Zopp false` is the identity (Coq: `simpl`). -/
theorem cond_Zopp_false (m : Int) : cond_Zopp false m = m := rfl

/-- Lean-only helper: `F2R` of a positive mantissa with a `true` sign. -/
theorem F2R_cond_Zopp_true (m e : Int) :
    F2R (⟨cond_Zopp true m, e⟩ : FlocqFloat radix2) = -F2R (⟨m, e⟩ : FlocqFloat radix2) := by
  rw [F2R_cond_Zopp]; rfl

/-- Lean-only helper: `F2R` of a positive mantissa with a `false` sign. -/
theorem F2R_cond_Zopp_false (m e : Int) :
    F2R (⟨cond_Zopp false m, e⟩ : FlocqFloat radix2) = F2R (⟨m, e⟩ : FlocqFloat radix2) := by
  rw [F2R_cond_Zopp]; rfl

/-- Lean-only helper: the absolute value of a signed kernel float. -/
theorem abs_F2R_cond_Zopp (s : Bool) (m : Pos) (e : Int) :
    |F2R (⟨cond_Zopp s ((m.toNat : Nat) : Int), e⟩ : FlocqFloat radix2)|
      = F2R (⟨((m.toNat : Nat) : Int), e⟩ : FlocqFloat radix2) := by
  rw [← F2R_Zabs, abs_cond_Zopp,
    abs_of_nonneg (by have := Pos.toNat_pos m; omega : (0 : Int) ≤ ((m.toNat : Nat) : Int))]

/-- Lean-only helper: `Rlt_bool` of a signed kernel float is its sign. -/
theorem Rlt_bool_F2R_cond_Zopp (s : Bool) (m : Pos) (e : Int) :
    Rlt_bool (F2R (⟨cond_Zopp s ((m.toNat : Nat) : Int), e⟩ : FlocqFloat radix2)) 0 = s := by
  have hm := Pos.toNat_pos m
  cases s
  · rw [F2R_cond_Zopp_false]
    exact Rlt_bool_false (F2R_ge_0 radix2 _ (by show (0 : Int) ≤ ((m.toNat : Nat) : Int); omega))
  · rw [F2R_cond_Zopp_true]
    refine Rlt_bool_true ?_
    have := F2R_gt_0 radix2 (⟨((m.toNat : Nat) : Int), e⟩ : FlocqFloat radix2)
      (by show (0 : Int) < ((m.toNat : Nat) : Int); omega)
    linarith

/-- Coq `BinarySingleNaN.Bmult_correct_aux` (BinarySingleNaN.v:1526).
    Adaptation: Coq's `Zpos (mx * my)` is the kernel's
    `(mx.toNat : Int) * (my.toNat : Int)`; Coq's `let x := … in` are inlined. -/
theorem Bmult_correct_aux (prec emax : Nat) [PrecGt0 prec] [PrecLtEmax prec emax]
    (m : Mode) (sx : Bool) (mx : Pos) (ex : Int) (Hx : bounded prec emax mx ex = true)
    (sy : Bool) (my : Pos) (ey : Int) (Hy : bounded prec emax my ey = true) :
    SpecFloat.valid_binary prec emax
        (binary_round_aux prec emax m (Bool.xor sx sy)
          (((mx.toNat : Nat) : Int) * ((my.toNat : Nat) : Int)) (ex + ey) .loc_Exact) = true ∧
      (if Rlt_bool |round radix2 (fexp prec emax) (round_mode m)
            (F2R (⟨cond_Zopp sx ((mx.toNat : Nat) : Int), ex⟩ : FlocqFloat radix2) *
              F2R (⟨cond_Zopp sy ((my.toNat : Nat) : Int), ey⟩ : FlocqFloat radix2))|
            (bpow radix2 (emax : Int)) then
        SF2R (binary_round_aux prec emax m (Bool.xor sx sy)
            (((mx.toNat : Nat) : Int) * ((my.toNat : Nat) : Int)) (ex + ey) .loc_Exact)
          = round radix2 (fexp prec emax) (round_mode m)
            (F2R (⟨cond_Zopp sx ((mx.toNat : Nat) : Int), ex⟩ : FlocqFloat radix2) *
              F2R (⟨cond_Zopp sy ((my.toNat : Nat) : Int), ey⟩ : FlocqFloat radix2)) ∧
        (binary_round_aux prec emax m (Bool.xor sx sy)
            (((mx.toNat : Nat) : Int) * ((my.toNat : Nat) : Int)) (ex + ey) .loc_Exact).is_finite
          = true ∧
        (binary_round_aux prec emax m (Bool.xor sx sy)
            (((mx.toNat : Nat) : Int) * ((my.toNat : Nat) : Int)) (ex + ey) .loc_Exact).sign
          = Bool.xor sx sy
      else
        binary_round_aux prec emax m (Bool.xor sx sy)
            (((mx.toNat : Nat) : Int) * ((my.toNat : Nat) : Int)) (ex + ey) .loc_Exact
          = binary_overflow prec emax m (Bool.xor sx sy)) := by
  have hmx := Pos.toNat_pos mx
  have hmy := Pos.toNat_pos my
  have hp := PrecGt0.out (prec := prec)
  have hpe := PrecLtEmax.out (prec := prec) (emax := emax)
  -- the exact product
  have hprod : F2R (⟨cond_Zopp sx ((mx.toNat : Nat) : Int), ex⟩ : FlocqFloat radix2) *
      F2R (⟨cond_Zopp sy ((my.toNat : Nat) : Int), ey⟩ : FlocqFloat radix2)
      = F2R (⟨cond_Zopp sx ((mx.toNat : Nat) : Int) * cond_Zopp sy ((my.toNat : Nat) : Int),
          ex + ey⟩ : FlocqFloat radix2) := by
    rw [← Operations.F2R_mult]; rfl
  -- its sign
  have hab : (0 : Int) < ((mx.toNat : Nat) : Int) * ((my.toNat : Nat) : Int) := by positivity
  have hsign : Rlt_bool (F2R (⟨cond_Zopp sx ((mx.toNat : Nat) : Int) *
      cond_Zopp sy ((my.toNat : Nat) : Int), ex + ey⟩ : FlocqFloat radix2)) 0 = Bool.xor sx sy := by
    cases sx <;> cases sy
    · exact Rlt_bool_false (F2R_ge_0 radix2 _ (by
        show (0 : Int) ≤ cond_Zopp false _ * cond_Zopp false _
        rw [cond_Zopp_false, cond_Zopp_false]; exact hab.le))
    · refine Rlt_bool_true (F2R_lt_0 radix2 _ ?_)
      show cond_Zopp false _ * cond_Zopp true _ < 0
      rw [cond_Zopp_false, cond_Zopp_true, mul_neg]
      linarith
    · refine Rlt_bool_true (F2R_lt_0 radix2 _ ?_)
      show cond_Zopp true _ * cond_Zopp false _ < 0
      rw [cond_Zopp_false, cond_Zopp_true, neg_mul]
      linarith
    · exact Rlt_bool_false (F2R_ge_0 radix2 _ (by
        show (0 : Int) ≤ cond_Zopp true _ * cond_Zopp true _
        rw [cond_Zopp_true, cond_Zopp_true, neg_mul, mul_neg, neg_neg]; exact hab.le))
  -- its absolute value is bracketed exactly
  have habs : |F2R (⟨cond_Zopp sx ((mx.toNat : Nat) : Int) *
      cond_Zopp sy ((my.toNat : Nat) : Int), ex + ey⟩ : FlocqFloat radix2)|
      = F2R (⟨((mx.toNat : Nat) : Int) * ((my.toNat : Nat) : Int), ex + ey⟩ : FlocqFloat radix2) := by
    rw [← F2R_Zabs, abs_mul, abs_cond_Zopp, abs_cond_Zopp,
      abs_of_nonneg (by omega : (0 : Int) ≤ ((mx.toNat : Nat) : Int)),
      abs_of_nonneg (by omega : (0 : Int) ≤ ((my.toNat : Nat) : Int))]
  have Bx : Bracket.inbetween_float radix2 (((mx.toNat : Nat) : Int) * ((my.toNat : Nat) : Int))
      (ex + ey) |F2R (⟨cond_Zopp sx ((mx.toNat : Nat) : Int) *
        cond_Zopp sy ((my.toNat : Nat) : Int), ex + ey⟩ : FlocqFloat radix2)| .loc_Exact :=
    Bracket.inbetween.inbetween_Exact habs
  -- the exponent is below the canonical one (Coq: `Zdigits_mult_ge` + `lia`)
  have Ex : ex + ey ≤ fexp prec emax
      (Zdigits radix2 (((mx.toNat : Nat) : Int) * ((my.toNat : Nat) : Int)) + (ex + ey)) := by
    obtain ⟨h1, _⟩ := BinaryFloat.bounded_iff prec emax mx ex |>.mp Hx
    obtain ⟨h2, _⟩ := BinaryFloat.bounded_iff prec emax my ey |>.mp Hy
    rw [← Zdigits_digits2] at h1 h2
    have hxy := Zdigits_mult_ge radix2 ((mx.toNat : Nat) : Int) ((my.toNat : Nat) : Int)
      (by omega) (by omega)
    have hdx := Zdigits_gt_0 radix2 ((mx.toNat : Nat) : Int) (by omega)
    have hdy := Zdigits_gt_0 radix2 ((my.toNat : Nat) : Int) (by omega)
    unfold fexp emin at h1 h2 ⊢
    omega
  rw [hprod, ← hsign]
  exact binary_round_aux_correct prec emax m _ _ (ex + ey) .loc_Exact hab Bx Ex

/-- Coq `BinarySingleNaN.Bmult_correct` (BinarySingleNaN.v:1595), at the `SpecFloat` level
    (`B2R`/`is_finite`/`Bsign` are `SF2R`/`is_finite`/`sign`; the implicit
    validity of Coq's `binary_float` arguments/result are explicit). -/
theorem SFmul_correct (prec emax : Nat) [PrecGt0 prec] [PrecLtEmax prec emax]
    (m : Mode) (x y : SpecFloat)
    (hx : SpecFloat.valid_binary prec emax x = true)
    (hy : SpecFloat.valid_binary prec emax y = true) :
    SpecFloat.valid_binary prec emax (SFmul prec emax m x y) = true ∧
      (if Rlt_bool |round radix2 (fexp prec emax) (round_mode m) (SF2R x * SF2R y)|
            (bpow radix2 (emax : Int)) then
        SF2R (SFmul prec emax m x y)
            = round radix2 (fexp prec emax) (round_mode m) (SF2R x * SF2R y) ∧
          (SFmul prec emax m x y).is_finite = (x.is_finite && y.is_finite) ∧
          ((SFmul prec emax m x y).is_nan = false →
            (SFmul prec emax m x y).sign = Bool.xor x.sign y.sign)
      else SFmul prec emax m x y = binary_overflow prec emax m (Bool.xor x.sign y.sign)) := by
  cases x with
  | S754_finite sx mx ex =>
    cases y with
    | S754_finite sy my ey =>
      simp only [SpecFloat.valid_binary] at hx hy
      have h := Bmult_correct_aux prec emax m sx mx ex hx sy my ey hy
      simp only [SFmul, SF2R_finite, SpecFloat.is_finite, SpecFloat.sign, Bool.true_and]
      refine ⟨h.1, ?_⟩
      split at h
      · rename_i hc
        rw [if_pos hc]
        exact ⟨h.2.1, h.2.2.1, fun _ => h.2.2.2⟩
      · rename_i hc
        rw [if_neg hc]
        exact h.2
    | S754_zero sy =>
      simp only [SF2R_zero, mul_zero, round_0, abs_zero]
      rw [if_pos (Rlt_bool_true (bpow_gt_0 radix2 _))]
      simp [SFmul, SpecFloat.valid_binary, SpecFloat.is_finite, SpecFloat.is_nan, SpecFloat.sign]
    | S754_infinity sy =>
      simp only [SF2R_infinity, mul_zero, round_0, abs_zero]
      rw [if_pos (Rlt_bool_true (bpow_gt_0 radix2 _))]
      simp [SFmul, SpecFloat.valid_binary, SpecFloat.is_finite, SpecFloat.is_nan, SpecFloat.sign]
    | S754_nan =>
      simp only [SF2R_nan, mul_zero, round_0, abs_zero]
      rw [if_pos (Rlt_bool_true (bpow_gt_0 radix2 _))]
      simp [SFmul, SpecFloat.valid_binary, SpecFloat.is_finite, SpecFloat.is_nan, SpecFloat.sign]
  | S754_zero sx =>
    simp only [SF2R_zero, zero_mul, round_0, abs_zero]
    rw [if_pos (Rlt_bool_true (bpow_gt_0 radix2 _))]
    cases y <;>
      simp [SFmul, SpecFloat.valid_binary, SpecFloat.is_finite, SpecFloat.is_nan, SpecFloat.sign]
  | S754_infinity sx =>
    simp only [SF2R_infinity, zero_mul, round_0, abs_zero]
    rw [if_pos (Rlt_bool_true (bpow_gt_0 radix2 _))]
    cases y <;>
      simp [SFmul, SpecFloat.valid_binary, SpecFloat.is_finite, SpecFloat.is_nan, SpecFloat.sign]
  | S754_nan =>
    simp only [SF2R_nan, zero_mul, round_0, abs_zero]
    rw [if_pos (Rlt_bool_true (bpow_gt_0 radix2 _))]
    cases y <;>
      simp [SFmul, SpecFloat.valid_binary, SpecFloat.is_finite, SpecFloat.is_nan, SpecFloat.sign]

namespace BinaryFloat

variable {prec emax : Nat}

/-- Coq `Binary.Bmult_correct` (Binary.v:950, payload-carrying level).
    Adaptation: the overflow branch is stated with `B2SF` instead of `B2FF`. -/
theorem Bmult_correct [PrecGt0 prec] [PrecLtEmax prec emax]
    (mult_nan : BinaryFloat prec emax → BinaryFloat prec emax →
      { x : BinaryFloat prec emax // x.is_nan = true })
    (m : Mode) (x y : BinaryFloat prec emax) :
    (if Rlt_bool |round radix2 (fexp prec emax) (round_mode m) (x.B2R * y.B2R)|
          (bpow radix2 (emax : Int)) then
      (Bmult mult_nan m x y).B2R = round radix2 (fexp prec emax) (round_mode m) (x.B2R * y.B2R) ∧
        (Bmult mult_nan m x y).is_finite = (x.is_finite && y.is_finite) ∧
        ((Bmult mult_nan m x y).is_nan = false →
          (Bmult mult_nan m x y).Bsign = Bool.xor x.Bsign y.Bsign)
    else
      (Bmult mult_nan m x y).B2SF = binary_overflow prec emax m (Bool.xor x.Bsign y.Bsign)) := by
  obtain ⟨hv, h⟩ := SFmul_correct prec emax m x.B2SF y.B2SF (valid_binary_B2SF x)
    (valid_binary_B2SF y)
  rw [SF2R_B2SF, SF2R_B2SF] at h
  unfold Bmult
  split at h
  · rename_i hc
    rw [if_pos hc]
    refine ⟨?_, ?_, ?_⟩
    · rw [B2R_SF2B _ _ hv]; exact h.1
    · rw [is_finite_SF2B _ _ hv, h.2.1, is_finite_SF_B2SF, is_finite_SF_B2SF]
    · intro hn
      rw [is_nan_SF2B _ _ hv] at hn
      -- neither argument is a NaN (otherwise the product would be)
      have hxn : x.is_nan = false := by
        cases hx : x.is_nan
        · rfl
        · rw [B2SF_of_is_nan x hx, SFmul_nan_l] at hn
          exact absurd hn (by simp [SpecFloat.is_nan])
      have hyn : y.is_nan = false := by
        cases hy : y.is_nan
        · rfl
        · rw [B2SF_of_is_nan y hy, SFmul_nan_r] at hn
          exact absurd hn (by simp [SpecFloat.is_nan])
      rw [Bsign_SF2B _ _ hv hn, h.2.2 hn, sign_B2SF x hxn, sign_B2SF y hyn]
  · rename_i hc
    rw [if_neg hc, B2SF_SF2B _ _ hv, h]
    -- neither argument is a NaN (otherwise the product would be `0`, no overflow)
    have hxn : x.is_nan = false := by
      cases hx : x.is_nan
      · rfl
      · exfalso; apply hc
        rw [B2R_of_is_nan x hx, zero_mul, round_0, abs_zero]
        exact Rlt_bool_true (bpow_gt_0 radix2 _)
    have hyn : y.is_nan = false := by
      cases hy : y.is_nan
      · rfl
      · exfalso; apply hc
        rw [B2R_of_is_nan y hy, mul_zero, round_0, abs_zero]
        exact Rlt_bool_true (bpow_gt_0 radix2 _)
    rw [sign_B2SF x hxn, sign_B2SF y hyn]

end BinaryFloat

/-! ## 4. Addition — Coq `BinarySingleNaN.v`, section "Addition" -/

/-- Coq `BinarySingleNaN.Fplus_naive_correct` (BinarySingleNaN.v:1840; Coq's `let x := … in` inlined). -/
theorem Fplus_naive_correct (sx : Bool) (mx : Pos) (ex : Int) (sy : Bool) (my : Pos)
    (ey ez : Int) (Ex : ez ≤ ex) (Ey : ez ≤ ey) :
    F2R (⟨Fplus_naive sx mx ex sy my ey ez, ez⟩ : FlocqFloat radix2) =
      F2R (⟨cond_Zopp sx ((mx.toNat : Nat) : Int), ex⟩ : FlocqFloat radix2) +
        F2R (⟨cond_Zopp sy ((my.toNat : Nat) : Int), ey⟩ : FlocqFloat radix2) := by
  rcases hx : shl_align mx ex ez with ⟨mx', ex'⟩
  rcases hy : shl_align my ey ez with ⟨my', ey'⟩
  obtain ⟨Hx, _⟩ := shl_align_correct' mx ex ez Ex mx' ex' hx
  obtain ⟨Hy, _⟩ := shl_align_correct' my ey ez Ey my' ey' hy
  unfold Fplus_naive
  rw [hx, hy]
  simp only
  rw [F2R_cond_Zopp, F2R_cond_Zopp, ← Hx, ← Hy]
  cases sx <;> cases sy <;> simp only [cond_Zopp, cond_Ropp, F2R, if_true] <;>
    push_cast <;> ring

/-- Coq `BinarySingleNaN.sign_plus_overflow` (BinarySingleNaN.v:1864). -/
theorem sign_plus_overflow (prec emax : Nat) [PrecGt0 prec] [PrecLtEmax prec emax]
    (m : Mode) (sx : Bool) (mx : Pos) (ex : Int) (sy : Bool) (my : Pos) (ey : Int)
    (Hx : bounded prec emax mx ex = true) (Hy : bounded prec emax my ey = true)
    (Bz : bpow radix2 (emax : Int) ≤
      |round radix2 (fexp prec emax) (round_mode m)
        (F2R (⟨cond_Zopp sx ((mx.toNat : Nat) : Int), ex⟩ : FlocqFloat radix2) +
          F2R (⟨cond_Zopp sy ((my.toNat : Nat) : Int), ey⟩ : FlocqFloat radix2))|) :
    sx = Rlt_bool (F2R (⟨cond_Zopp sx ((mx.toNat : Nat) : Int), ex⟩ : FlocqFloat radix2) +
          F2R (⟨cond_Zopp sy ((my.toNat : Nat) : Int), ey⟩ : FlocqFloat radix2)) 0 ∧
      sx = sy := by
  have hmx := Pos.toNat_pos mx
  have hmy := Pos.toNat_pos my
  have hxpos : (0 : ℝ) < F2R (⟨((mx.toNat : Nat) : Int), ex⟩ : FlocqFloat radix2) :=
    F2R_gt_0 radix2 _ (by show (0 : Int) < ((mx.toNat : Nat) : Int); omega)
  have hypos : (0 : ℝ) < F2R (⟨((my.toNat : Nat) : Int), ey⟩ : FlocqFloat radix2) :=
    F2R_gt_0 radix2 _ (by show (0 : Int) < ((my.toNat : Nat) : Int); omega)
  by_cases Hs : sx = sy
  · refine ⟨?_, Hs⟩
    subst Hs
    cases sx
    · rw [F2R_cond_Zopp_false, F2R_cond_Zopp_false]
      symm
      exact Rlt_bool_false (by linarith)
    · rw [F2R_cond_Zopp_true, F2R_cond_Zopp_true]
      symm
      exact Rlt_bool_true (by linarith)
  · exfalso
    apply not_lt.mpr Bz
    have Bx := BinaryFloat.bounded_lt_emax prec emax mx ex Hx
    have By := BinaryFloat.bounded_lt_emax prec emax my ey Hy
    have Gx := generic_format_canonical radix2 (fexp prec emax) _
      (BinaryFloat.canonical_bounded prec emax sx mx ex Hx)
    have Gy := generic_format_canonical radix2 (fexp prec emax) _
      (BinaryFloat.canonical_bounded prec emax sy my ey Hy)
    cases sx <;> cases sy
    · exact absurd rfl Hs
    · -- x ≥ 0 ≥ y: -y ≤ x + y ≤ x
      rw [F2R_cond_Zopp_false] at Gx ⊢
      rw [F2R_cond_Zopp_true] at Gy ⊢
      generalize F2R (⟨((mx.toNat : Nat) : Int), ex⟩ : FlocqFloat radix2) = X at *
      generalize F2R (⟨((my.toNat : Nat) : Int), ey⟩ : FlocqFloat radix2) = Y at *
      refine Rabs_lt ⟨?_, ?_⟩
      · have := round_ge_generic radix2 (fexp prec emax) (round_mode m) (-Y) (X + -Y) Gy
          (by linarith)
        linarith
      · have := round_le_generic radix2 (fexp prec emax) (round_mode m) (X + -Y) X Gx
          (by linarith)
        linarith
    · -- x ≤ 0 ≤ y: -x ≤ x + y ≤ y
      rw [F2R_cond_Zopp_true] at Gx ⊢
      rw [F2R_cond_Zopp_false] at Gy ⊢
      generalize F2R (⟨((mx.toNat : Nat) : Int), ex⟩ : FlocqFloat radix2) = X at *
      generalize F2R (⟨((my.toNat : Nat) : Int), ey⟩ : FlocqFloat radix2) = Y at *
      refine Rabs_lt ⟨?_, ?_⟩
      · have := round_ge_generic radix2 (fexp prec emax) (round_mode m) (-X) (-X + Y) Gx
          (by linarith)
        linarith
      · have := round_le_generic radix2 (fexp prec emax) (round_mode m) (-X + Y) Y Gy
          (by linarith)
        linarith
    · exact absurd rfl Hs

/-- Lean-only helper: a bounded finite `SpecFloat` value is in the format
    (Coq `generic_format_B2R`, SF-level). -/
theorem generic_format_SF2R_finite (prec emax : Nat) (s : Bool) (m : Pos) (e : Int)
    (h : bounded prec emax m e = true) :
    generic_format radix2 (fexp prec emax) (SF2R (.S754_finite s m e)) :=
  generic_format_canonical radix2 (fexp prec emax) _
    (BinaryFloat.canonical_bounded prec emax s m e h)

/-- Lean-only helper: a bounded finite `SpecFloat` value is below `2^emax`
    (Coq `abs_B2R_lt_emax`, SF-level). -/
theorem abs_SF2R_finite_lt_emax (prec emax : Nat) (s : Bool) (m : Pos) (e : Int)
    (h : bounded prec emax m e = true) :
    |SF2R (.S754_finite s m e)| < bpow radix2 (emax : Int) := by
  rw [SF2R_finite, abs_F2R_cond_Zopp]
  exact BinaryFloat.bounded_lt_emax prec emax m e h

/-- Lean-only helper: `Rcompare` of a positive kernel float against `0`
    (the `Rcompare_IZR`/`destruct sy` steps of Coq's `Bplus_correct`). -/
theorem Rcompare_F2R_cond_Zopp_false (m : Pos) (e : Int) :
    Rcompare (F2R (⟨cond_Zopp false ((m.toNat : Nat) : Int), e⟩ : FlocqFloat radix2)) 0 = .gt := by
  have hm := Pos.toNat_pos m
  rw [F2R_cond_Zopp_false]
  exact Rcompare_Gt (F2R_gt_0 radix2 _ (by show (0 : Int) < ((m.toNat : Nat) : Int); omega))

/-- Lean-only helper: `Rcompare` of a negative kernel float against `0`. -/
theorem Rcompare_F2R_cond_Zopp_true (m : Pos) (e : Int) :
    Rcompare (F2R (⟨cond_Zopp true ((m.toNat : Nat) : Int), e⟩ : FlocqFloat radix2)) 0 = .lt := by
  have hm := Pos.toNat_pos m
  rw [F2R_cond_Zopp_true]
  have := F2R_gt_0 radix2 (⟨((m.toNat : Nat) : Int), e⟩ : FlocqFloat radix2)
    (by show (0 : Int) < ((m.toNat : Nat) : Int); omega)
  exact Rcompare_Lt (by linarith)

namespace SpecFloat

@[simp] theorem sign_zero (s : Bool) : (SpecFloat.S754_zero s).sign = s := rfl
@[simp] theorem sign_infinity (s : Bool) : (SpecFloat.S754_infinity s).sign = s := rfl
@[simp] theorem sign_finite (s : Bool) (m : Pos) (e : Int) :
    (SpecFloat.S754_finite s m e).sign = s := rfl

end SpecFloat

/-- Coq `BinarySingleNaN.Bplus_correct` (BinarySingleNaN.v:1957), at the `SpecFloat` level.
    Adaptation: Coq's `match m with mode_DN => orb … | _ => andb … end` is
    kept as a `match`; the kernel's `szero` is `(m == .mode_DN)`. -/
theorem SFadd_correct (prec emax : Nat) [PrecGt0 prec] [PrecLtEmax prec emax]
    (m : Mode) (x y : SpecFloat)
    (hx : SpecFloat.valid_binary prec emax x = true)
    (hy : SpecFloat.valid_binary prec emax y = true)
    (Fx : x.is_finite = true) (Fy : y.is_finite = true) :
    SpecFloat.valid_binary prec emax (SFadd prec emax m x y) = true ∧
      (if Rlt_bool |round radix2 (fexp prec emax) (round_mode m) (SF2R x + SF2R y)|
            (bpow radix2 (emax : Int)) then
        SF2R (SFadd prec emax m x y)
            = round radix2 (fexp prec emax) (round_mode m) (SF2R x + SF2R y) ∧
          (SFadd prec emax m x y).is_finite = true ∧
          (SFadd prec emax m x y).sign =
            (match Rcompare (SF2R x + SF2R y) 0 with
              | .eq => (match m with | .mode_DN => x.sign || y.sign | _ => x.sign && y.sign)
              | .lt => true
              | .gt => false)
      else
        SFadd prec emax m x y = binary_overflow prec emax m x.sign ∧ x.sign = y.sign) := by
  cases x with
  | S754_nan => exact absurd Fx (by simp [SpecFloat.is_finite])
  | S754_infinity sx => exact absurd Fx (by simp [SpecFloat.is_finite])
  | S754_zero sx =>
    cases y with
    | S754_nan => exact absurd Fy (by simp [SpecFloat.is_finite])
    | S754_infinity sy => exact absurd Fy (by simp [SpecFloat.is_finite])
    | S754_zero sy =>
      simp only [SF2R_zero, add_zero, round_0, abs_zero]
      rw [if_pos (Rlt_bool_true (bpow_gt_0 radix2 _)), Rcompare_Eq rfl]
      simp only [SFadd, SpecFloat.sign_zero]
      refine ⟨?_, ?_, ?_, ?_⟩
      · split <;> rfl
      · split <;> rfl
      · split <;> rfl
      · cases sx <;> cases sy <;> cases m <;> rfl
    | S754_finite sy my ey =>
      simp only [SpecFloat.valid_binary] at hy
      simp only [SF2R_zero, zero_add]
      rw [round_generic radix2 (fexp prec emax) (round_mode m) _
        (generic_format_SF2R_finite prec emax sy my ey hy)]
      rw [if_pos (Rlt_bool_true (abs_SF2R_finite_lt_emax prec emax sy my ey hy))]
      refine ⟨hy, rfl, rfl, ?_⟩
      rw [SF2R_finite]
      cases sy
      · rw [Rcompare_F2R_cond_Zopp_false]; rfl
      · rw [Rcompare_F2R_cond_Zopp_true]; rfl
  | S754_finite sx mx ex =>
    cases y with
    | S754_nan => exact absurd Fy (by simp [SpecFloat.is_finite])
    | S754_infinity sy => exact absurd Fy (by simp [SpecFloat.is_finite])
    | S754_zero sy =>
      simp only [SpecFloat.valid_binary] at hx
      simp only [SF2R_zero, add_zero]
      rw [round_generic radix2 (fexp prec emax) (round_mode m) _
        (generic_format_SF2R_finite prec emax sx mx ex hx)]
      rw [if_pos (Rlt_bool_true (abs_SF2R_finite_lt_emax prec emax sx mx ex hx))]
      refine ⟨hx, rfl, rfl, ?_⟩
      rw [SF2R_finite]
      cases sx
      · rw [Rcompare_F2R_cond_Zopp_false]; rfl
      · rw [Rcompare_F2R_cond_Zopp_true]; rfl
    | S754_finite sy my ey =>
      simp only [SpecFloat.valid_binary] at hx hy
      have hmx := Pos.toNat_pos mx
      have hmy := Pos.toNat_pos my
      simp only [SFadd, SpecFloat.sign_finite, SF2R_finite]
      have Hp := Fplus_naive_correct sx mx ex sy my ey (min ex ey) (min_le_left _ _)
        (min_le_right _ _)
      obtain ⟨hv, h⟩ := binary_normalize_correct prec emax m (Fplus_naive sx mx ex sy my ey (min ex ey))
        (min ex ey) (m == .mode_DN)
      rw [Hp] at h
      refine ⟨hv, ?_⟩
      split at h
      · rename_i hc
        rw [if_pos hc]
        refine ⟨h.1, h.2.1, ?_⟩
        rw [h.2.2]
        cases hcmp : Rcompare (F2R (⟨cond_Zopp sx ((mx.toNat : Nat) : Int), ex⟩ : FlocqFloat radix2) +
            F2R (⟨cond_Zopp sy ((my.toNat : Nat) : Int), ey⟩ : FlocqFloat radix2)) 0
        · rfl
        · -- the sum is `0`: the operands are opposite, so `sx = !sy`
          have hz := Rcompare_Eq_inv hcmp
          have heq : (⟨cond_Zopp sx ((mx.toNat : Nat) : Int), ex⟩ : FlocqFloat radix2)
              = ⟨cond_Zopp (!sy) ((my.toNat : Nat) : Int), ey⟩ :=
            canonical_unique radix2 (fexp prec emax) _ _
              (BinaryFloat.canonical_bounded prec emax sx mx ex hx)
              (BinaryFloat.canonical_bounded prec emax (!sy) my ey hy)
              (by rw [cond_Zopp_negb, F2R_Zopp]; linarith)
          have hs : cond_Zopp sx ((mx.toNat : Nat) : Int)
              = cond_Zopp (!sy) ((my.toNat : Nat) : Int) := congrArg FlocqFloat.Fnum heq
          have hsx : sx = !sy := by
            revert hs; cases sx <;> cases sy <;> simp [cond_Zopp] <;> omega
          subst hsx
          cases sy <;> cases m <;> rfl
        · rfl
      · rename_i hc
        rw [if_neg hc]
        have Bz : bpow radix2 (emax : Int) ≤
            |round radix2 (fexp prec emax) (round_mode m)
              (F2R (⟨cond_Zopp sx ((mx.toNat : Nat) : Int), ex⟩ : FlocqFloat radix2) +
                F2R (⟨cond_Zopp sy ((my.toNat : Nat) : Int), ey⟩ : FlocqFloat radix2))| :=
          not_lt.mp (fun hlt => hc (Rlt_bool_true hlt))
        obtain ⟨S1, S2⟩ := sign_plus_overflow prec emax m sx mx ex sy my ey hx hy Bz
        refine ⟨?_, S2⟩
        rw [h, ← S1]

namespace BinaryFloat

variable {prec emax : Nat}

/-- Coq `Binary.Bplus_correct` (Binary.v:1052, payload-carrying level).
    Adaptation: the overflow branch is stated with `B2SF` instead of `B2FF`. -/
theorem Bplus_correct [PrecGt0 prec] [PrecLtEmax prec emax]
    (plus_nan : BinaryFloat prec emax → BinaryFloat prec emax →
      { x : BinaryFloat prec emax // x.is_nan = true })
    (m : Mode) (x y : BinaryFloat prec emax)
    (Fx : x.is_finite = true) (Fy : y.is_finite = true) :
    (if Rlt_bool |round radix2 (fexp prec emax) (round_mode m) (x.B2R + y.B2R)|
          (bpow radix2 (emax : Int)) then
      (Bplus plus_nan m x y).B2R = round radix2 (fexp prec emax) (round_mode m) (x.B2R + y.B2R) ∧
        (Bplus plus_nan m x y).is_finite = true ∧
        (Bplus plus_nan m x y).Bsign =
          (match Rcompare (x.B2R + y.B2R) 0 with
            | .eq => (match m with | .mode_DN => x.Bsign || y.Bsign | _ => x.Bsign && y.Bsign)
            | .lt => true
            | .gt => false)
    else
      (Bplus plus_nan m x y).B2SF = binary_overflow prec emax m x.Bsign ∧ x.Bsign = y.Bsign) := by
  have hxn := is_nan_eq_false_of_is_finite x Fx
  have hyn := is_nan_eq_false_of_is_finite y Fy
  obtain ⟨hv, h⟩ := SFadd_correct prec emax m x.B2SF y.B2SF (valid_binary_B2SF x)
    (valid_binary_B2SF y) (by rw [is_finite_SF_B2SF]; exact Fx)
    (by rw [is_finite_SF_B2SF]; exact Fy)
  rw [SF2R_B2SF, SF2R_B2SF, sign_B2SF x hxn, sign_B2SF y hyn] at h
  unfold Bplus
  split at h
  · rename_i hc
    rw [if_pos hc]
    refine ⟨?_, ?_, ?_⟩
    · rw [B2R_SF2B _ _ hv]; exact h.1
    · rw [is_finite_SF2B _ _ hv]; exact h.2.1
    · rw [Bsign_SF2B _ _ hv (SpecFloat.not_nan_of_is_finite h.2.1)]; exact h.2.2
  · rename_i hc
    rw [if_neg hc, B2SF_SF2B _ _ hv]
    exact h

end BinaryFloat

/-! ## 5. Subtraction — Coq `BinarySingleNaN.v`, section "Subtraction" -/

namespace SpecFloat

/-- Coq `BinarySingleNaN.Bopp` (BinarySingleNaN.v:445) on the proof-free `SpecFloat` (the kernel only
    has the payload-carrying `BinaryFloat.Bopp`; this is its erasure). -/
def opp : SpecFloat → SpecFloat
  | .S754_nan => .S754_nan
  | .S754_infinity s => .S754_infinity (!s)
  | .S754_zero s => .S754_zero (!s)
  | .S754_finite s m e => .S754_finite (!s) m e

/-- Coq `BinarySingleNaN.B2R_Bopp` (BinarySingleNaN.v:460), SF-level. -/
theorem SF2R_opp (x : SpecFloat) : SF2R x.opp = -SF2R x := by
  cases x with
  | S754_nan => simp [opp]
  | S754_infinity s => simp [opp]
  | S754_zero s => simp [opp]
  | S754_finite s m e =>
    simp only [opp, SF2R_finite]
    rw [cond_Zopp_negb, F2R_Zopp]

/-- Coq `BinarySingleNaN.is_finite_Bopp` (BinarySingleNaN.v:477), SF-level. -/
theorem is_finite_opp (x : SpecFloat) : x.opp.is_finite = x.is_finite := by
  cases x <;> rfl

/-- Coq `BinarySingleNaN.Bsign_Bopp`, SF-level. -/
theorem sign_opp (x : SpecFloat) (h : x.is_nan = false) : x.opp.sign = !x.sign := by
  cases x with
  | S754_nan => exact absurd h (by simp [is_nan])
  | S754_infinity s => rfl
  | S754_zero s => rfl
  | S754_finite s m e => rfl

/-- `valid_binary` is invariant under `opp` (Coq: `Bopp` is proof-transporting). -/
theorem valid_binary_opp (prec emax : Nat) (x : SpecFloat) :
    valid_binary prec emax x.opp = valid_binary prec emax x := by
  cases x <;> rfl

end SpecFloat

/-- Coq's `Bminus_correct` proof reduces `Bminus m x y` to `Bplus m x (Bopp y)`;
    on `SpecFloat` this is a definitional identity. -/
theorem SFsub_eq_SFadd_opp (prec emax : Nat) (m : Mode) (x y : SpecFloat) :
    SFsub prec emax m x y = SFadd prec emax m x y.opp := by
  cases x <;> cases y <;> rfl

/-- Coq `BinarySingleNaN.Bminus_correct` (BinarySingleNaN.v:2060), at the `SpecFloat` level. -/
theorem SFsub_correct (prec emax : Nat) [PrecGt0 prec] [PrecLtEmax prec emax]
    (m : Mode) (x y : SpecFloat)
    (hx : SpecFloat.valid_binary prec emax x = true)
    (hy : SpecFloat.valid_binary prec emax y = true)
    (Fx : x.is_finite = true) (Fy : y.is_finite = true) :
    SpecFloat.valid_binary prec emax (SFsub prec emax m x y) = true ∧
      (if Rlt_bool |round radix2 (fexp prec emax) (round_mode m) (SF2R x - SF2R y)|
            (bpow radix2 (emax : Int)) then
        SF2R (SFsub prec emax m x y)
            = round radix2 (fexp prec emax) (round_mode m) (SF2R x - SF2R y) ∧
          (SFsub prec emax m x y).is_finite = true ∧
          (SFsub prec emax m x y).sign =
            (match Rcompare (SF2R x - SF2R y) 0 with
              | .eq => (match m with
                        | .mode_DN => x.sign || !y.sign
                        | _ => x.sign && !y.sign)
              | .lt => true
              | .gt => false)
      else
        SFsub prec emax m x y = binary_overflow prec emax m x.sign ∧ x.sign = !y.sign) := by
  rw [SFsub_eq_SFadd_opp]
  have h := SFadd_correct prec emax m x y.opp hx
    (by rw [SpecFloat.valid_binary_opp]; exact hy) Fx
    (by rw [SpecFloat.is_finite_opp]; exact Fy)
  rw [SpecFloat.SF2R_opp, SpecFloat.sign_opp y (SpecFloat.not_nan_of_is_finite Fy),
    ← sub_eq_add_neg] at h
  exact h

namespace BinaryFloat

variable {prec emax : Nat}

/-- Coq `Binary.Bminus_correct` (Binary.v:1089, payload-carrying level).
    Adaptation: the overflow branch is stated with `B2SF` instead of `B2FF`. -/
theorem Bminus_correct [PrecGt0 prec] [PrecLtEmax prec emax]
    (minus_nan : BinaryFloat prec emax → BinaryFloat prec emax →
      { x : BinaryFloat prec emax // x.is_nan = true })
    (m : Mode) (x y : BinaryFloat prec emax)
    (Fx : x.is_finite = true) (Fy : y.is_finite = true) :
    (if Rlt_bool |round radix2 (fexp prec emax) (round_mode m) (x.B2R - y.B2R)|
          (bpow radix2 (emax : Int)) then
      (Bminus minus_nan m x y).B2R
          = round radix2 (fexp prec emax) (round_mode m) (x.B2R - y.B2R) ∧
        (Bminus minus_nan m x y).is_finite = true ∧
        (Bminus minus_nan m x y).Bsign =
          (match Rcompare (x.B2R - y.B2R) 0 with
            | .eq => (match m with
                      | .mode_DN => x.Bsign || !y.Bsign
                      | _ => x.Bsign && !y.Bsign)
            | .lt => true
            | .gt => false)
    else
      (Bminus minus_nan m x y).B2SF = binary_overflow prec emax m x.Bsign ∧
        x.Bsign = !y.Bsign) := by
  have hxn := is_nan_eq_false_of_is_finite x Fx
  have hyn := is_nan_eq_false_of_is_finite y Fy
  obtain ⟨hv, h⟩ := SFsub_correct prec emax m x.B2SF y.B2SF (valid_binary_B2SF x)
    (valid_binary_B2SF y) (by rw [is_finite_SF_B2SF]; exact Fx)
    (by rw [is_finite_SF_B2SF]; exact Fy)
  rw [SF2R_B2SF, SF2R_B2SF, sign_B2SF x hxn, sign_B2SF y hyn] at h
  unfold Bminus
  split at h
  · rename_i hc
    rw [if_pos hc]
    refine ⟨?_, ?_, ?_⟩
    · rw [B2R_SF2B _ _ hv]; exact h.1
    · rw [is_finite_SF2B _ _ hv]; exact h.2.1
    · rw [Bsign_SF2B _ _ hv (SpecFloat.not_nan_of_is_finite h.2.1)]; exact h.2.2
  · rename_i hc
    rw [if_neg hc, B2SF_SF2B _ _ hv]
    exact h

end BinaryFloat

/-! ## 6. Commutativity — CompCert `lib/IEEE754_extra.v`
    (`Bplus_commut`, `Bmult_commut`; used by `lib/Floats.v`). -/

/-- `SFadd` is commutative (the body of CompCert's `Bplus_commut`). -/
theorem SFadd_comm (prec emax : Nat) (m : Mode) (x y : SpecFloat) :
    SFadd prec emax m x y = SFadd prec emax m y x := by
  cases x with
  | S754_nan => cases y <;> rfl
  | S754_infinity sx =>
    cases y with
    | S754_infinity sy => cases sx <;> cases sy <;> rfl
    | _ => rfl
  | S754_zero sx =>
    cases y with
    | S754_zero sy => cases sx <;> cases sy <;> rfl
    | _ => rfl
  | S754_finite sx mx ex =>
    cases y with
    | S754_finite sy my ey =>
      simp only [SFadd]
      rw [min_comm]
      unfold Fplus_naive
      rw [add_comm]
    | _ => rfl

/-- `SFmul` is commutative (the body of CompCert's `Bmult_commut`). -/
theorem SFmul_comm (prec emax : Nat) (m : Mode) (x y : SpecFloat) :
    SFmul prec emax m x y = SFmul prec emax m y x := by
  cases x with
  | S754_nan => cases y <;> rfl
  | S754_infinity sx =>
    cases y with
    | S754_infinity sy => cases sx <;> cases sy <;> rfl
    | S754_finite sy my ey => cases sx <;> cases sy <;> rfl
    | _ => rfl
  | S754_zero sx =>
    cases y with
    | S754_zero sy => cases sx <;> cases sy <;> rfl
    | S754_finite sy my ey => cases sx <;> cases sy <;> rfl
    | _ => rfl
  | S754_finite sx mx ex =>
    cases y with
    | S754_finite sy my ey =>
      simp only [SFmul]
      rw [Bool.xor_comm, mul_comm, add_comm]
    | S754_infinity sy => cases sx <;> cases sy <;> rfl
    | S754_zero sy => cases sx <;> cases sy <;> rfl
    | S754_nan => rfl

namespace BinaryFloat

variable {prec emax : Nat}

/-- CompCert `IEEE754_extra.Bplus_commut` (lib/IEEE754_extra.v:888). -/
theorem Bplus_commut
    (plus_nan : BinaryFloat prec emax → BinaryFloat prec emax →
      { x : BinaryFloat prec emax // x.is_nan = true })
    (m : Mode) (x y : BinaryFloat prec emax) (NAN : plus_nan x y = plus_nan y x) :
    Bplus plus_nan m x y = Bplus plus_nan m y x := by
  unfold Bplus
  rw [NAN, SFadd_comm]

/-- CompCert `IEEE754_extra.Bmult_commut` (lib/IEEE754_extra.v:904). -/
theorem Bmult_commut
    (mult_nan : BinaryFloat prec emax → BinaryFloat prec emax →
      { x : BinaryFloat prec emax // x.is_nan = true })
    (m : Mode) (x y : BinaryFloat prec emax) (NAN : mult_nan x y = mult_nan y x) :
    Bmult mult_nan m x y = Bmult mult_nan m y x := by
  unfold Bmult
  rw [NAN, SFmul_comm]

end BinaryFloat

end

end LCC.Flocq
