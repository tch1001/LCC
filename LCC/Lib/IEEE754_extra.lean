/-
  LCC — Lean C Compiler
  Port of CompCert `lib/IEEE754_extra.v`: "additional operations and proofs
  about IEEE-754 binary floating-point numbers, on top of the Flocq library".

  Source of truth: /home/degen2/lcc/lib/IEEE754_extra.v (CompCert a354849),
  with Flocq 4.2.2 in /home/degen2/lcc/flocq as the underlying library.

  ## Scope and honest limits (read this before adding anything here)

  CompCert's `IEEE754_extra.v` is stated almost entirely in terms of Flocq's
  `B2R : binary_float → R` and the real-valued `round`/`generic_format`
  predicates.  This project has no reals and no Mathlib (see
  docs/flocq-strategy.md), so this module ports exactly the **real-free**
  fragment of the file:

  * the pure boolean/structural remarks (`is_finite_not_is_nan`, …);
  * the pure-integer theory of `int_round_odd` (the round-to-odd integer
    operation behind `Float32.of_longu`);
  * the algebraic identities whose Coq proofs are structural
    (`Bplus_commut`, `Bmult_commut`);
  * the `Bexact_inverse` cluster (power-of-two reciprocals) — everything but
    the `B2R f' = / B2R f` conjunct of `Bexact_inverse_correct`;
  * `pos_pow`/`Bparse` (decimal/hex literal parsing) as computable functions.

  Everything that mentions `B2R`, `round`, `generic_format` or `Ztrunc` is
  listed as an explicit `-- PORTED(...)` note below (they were TODO markers until
  `LCC/Lib/IEEE754_extra_reals.lean`, `_reals2.lean` and `_odd.lean` proved
  every one of them) rather than being stated
  and left unproved.  Nothing in this module uses a proof escape: every
  declaration below is fully proved by the kernel.

  The *definitions* `BofZ`, `ZofB`, `ZofB_range` and `Bconv` of
  `IEEE754_extra.v` were already ported (they are needed by the computable
  kernel) and live in `LCC/Flocq/Round.lean`, in the same
  `LCC.Flocq.BinaryFloat` namespace this file extends; they are *not*
  duplicated here.  `LCC/Flocq/FloatConv.lean` additionally proves the
  binary32↔binary64-specialized instances of `Bconv_BofZ` and
  `ZofB_range_Bconv` constructively.

  Conventions (as in LCC/Flocq/*): Coq `Z` is Lean `Int`, Coq `positive` is
  `LCC.Pos`, `prec`/`emax` are `Nat` (Coq's `Prec_gt_0`/`Prec_lt_emax` context
  hypotheses become explicit `0 < prec` / `prec < emax` arguments).
-/

import LCC.Flocq.Round
import LCC.Lib.Zbits

namespace LCC
namespace Flocq

/-! ## Section `Extra_ops` — remarks on `is_finite` -/

namespace BinaryFloat

variable {prec emax : Nat}

/-! ### Proof-carrying materialization for the division in `Bparse`

The real-valued port obtains these obligations from `Bdiv_correct_aux`.  Here
we keep the dependency direction of the computable layer and prove only the
integer digit bound needed by `binary_round_aux_valid_binary`. -/

/-- Scaling a positive numerator enough to expose `p` quotient bits gives a
    quotient of at least `2^(p-1)`. -/
private theorem bparse_scaled_div_lower (a b : Pos) (k p : Nat) (hp : 0 < p)
    (hscale : p + b.digits2.toNat ≤ a.digits2.toNat + k) :
    (2 : Int) ^ (p - 1) ≤
      ((a.toNat : Int) * (2 : Int) ^ k) / (b.toNat : Int) := by
  have haPos : (0 : Int) < (a.toNat : Int) := by
    exact Int.ofNat_lt.mpr (Pos.toNat_pos a)
  have hbPos : (0 : Int) < (b.toNat : Int) := by
    exact Int.ofNat_lt.mpr (Pos.toNat_pos b)
  have haBounds := pow_Zdigits2_bounds (a.toNat : Int) haPos
  have hbBounds := pow_Zdigits2_bounds (b.toNat : Int) hbPos
  have haLow : (2 : Int) ^ (a.digits2.toNat - 1) ≤ (a.toNat : Int) := by
    simpa [Int.toNat_natCast, Pos.ofNat2_toNat] using haBounds.1
  have hbHigh : (b.toNat : Int) < (2 : Int) ^ b.digits2.toNat := by
    simpa [Int.toNat_natCast, Pos.ofNat2_toNat] using hbBounds.2
  have hexp : p - 1 + b.digits2.toNat ≤ a.digits2.toNat - 1 + k := by omega
  have hpowNat : (2 : Nat) ^ (p - 1 + b.digits2.toNat) ≤
      2 ^ (a.digits2.toNat - 1 + k) :=
    Nat.pow_le_pow_right (by decide) hexp
  have hpow : (2 : Int) ^ (p - 1 + b.digits2.toNat) ≤
      2 ^ (a.digits2.toNat - 1 + k) := by
    calc
      (2 : Int) ^ (p - 1 + b.digits2.toNat) =
          ((2 : Nat) ^ (p - 1 + b.digits2.toNat) : Int) :=
        (Int.natCast_pow 2 _).symm
      _ ≤ ((2 : Nat) ^ (a.digits2.toNat - 1 + k) : Int) :=
        Int.ofNat_le.mpr hpowNat
      _ = (2 : Int) ^ (a.digits2.toNat - 1 + k) := Int.natCast_pow 2 _
  have htargetPos : (0 : Int) < (2 : Int) ^ (p - 1) := Int.pow_pos (by omega)
  have hkNonneg : (0 : Int) ≤ (2 : Int) ^ k :=
    Int.le_of_lt (Int.pow_pos (by omega))
  apply (Int.le_ediv_iff_mul_le hbPos).mpr
  apply Int.le_of_lt
  calc
    (2 : Int) ^ (p - 1) * (b.toNat : Int) <
        2 ^ (p - 1) * 2 ^ b.digits2.toNat :=
      Int.mul_lt_mul_of_pos_left hbHigh htargetPos
    _ = 2 ^ (p - 1 + b.digits2.toNat) := by rw [Int.pow_add]
    _ ≤ 2 ^ (a.digits2.toNat - 1 + k) := hpow
    _ = 2 ^ (a.digits2.toNat - 1) * 2 ^ k := by rw [Int.pow_add]
    _ ≤ (a.toNat : Int) * 2 ^ k :=
      Int.mul_le_mul_of_nonneg_right haLow hkNonneg

/-- A positive integer above `2^(p-1)` has at least `p` binary digits. -/
private theorem bparse_digits_ge (q : Int) (p : Nat) (hq : 0 < q) (hp : 0 < p)
    (hlower : (2 : Int) ^ (p - 1) ≤ q) :
    (p : Int) ≤ Zdigits2 q := by
  rw [Zdigits2_eq_of_pos q hq]
  let d := (Pos.ofNat2 q.toNat).digits2.toNat
  have hd := pow_Zdigits2_bounds q hq
  by_cases hpd : p ≤ d
  · exact Int.ofNat_le.mpr hpd
  · have hdp : d ≤ p - 1 := by omega
    have hpowNat : (2 : Nat) ^ d ≤ 2 ^ (p - 1) :=
      Nat.pow_le_pow_right (by decide) hdp
    have hpow : (2 : Int) ^ d ≤ 2 ^ (p - 1) := by
      calc
        (2 : Int) ^ d = ((2 : Nat) ^ d : Int) := (Int.natCast_pow 2 d).symm
        _ ≤ ((2 : Nat) ^ (p - 1) : Int) := Int.ofNat_le.mpr hpowNat
        _ = (2 : Int) ^ (p - 1) := Int.natCast_pow 2 _
    dsimp [d] at hpow
    omega

/-- At the minimum exponent, a zero quotient is still a valid input to
    round-to-nearest-even: it rounds either to zero or to the least positive
    subnormal. -/
private theorem bparse_binary_round_aux_zero_emin_valid
    (hprec : 0 < prec) (hmax : prec < emax) (l : Location) :
    SpecFloat.valid_binary prec emax
      (binary_round_aux prec emax .mode_NE false 0 (emin prec emax) l) = true := by
  have hzzero : Zdigits2 0 = 0 := by simp [Zdigits2]
  have hfzero : fexp prec emax (Zdigits2 0 + emin prec emax) = emin prec emax := by
    rw [hzzero, Int.zero_add]
    unfold fexp
    exact Int.max_eq_right (by omega)
  have hshrzero (l' : Location) :
      shr_fexp prec emax 0 (emin prec emax) l' =
        (shr_record_of_loc 0 l', emin prec emax) := by
    unfold shr_fexp
    rw [hfzero]
    simp [shr]
  have hzone : Zdigits2 1 = 1 := by
    simpa only [Pos.toNat, Pos.digits2, Int.natCast_one] using
      (Zdigits2_pos_toNat_round Pos.xH)
  have hfone : fexp prec emax (Zdigits2 1 + emin prec emax) = emin prec emax := by
    rw [hzone]
    unfold fexp
    exact Int.max_eq_right (by omega)
  have hshrone :
      shr_fexp prec emax 1 (emin prec emax) .loc_Exact =
        (shr_record_of_loc 1 .loc_Exact, emin prec emax) := by
    unfold shr_fexp
    rw [hfone]
    simp [shr]
  have hofone : Pos.ofNat2 1 = .xH := by
    simpa only [Pos.toNat] using (Pos.ofNat2_toNat Pos.xH)
  have hcanon :
      canonical_mantissa prec emax (Pos.ofNat2 1) (emin prec emax) = true := by
    unfold canonical_mantissa
    rw [decide_eq_true_eq]
    rw [hofone]
    simpa only [Pos.digits2, Pos.toNat, Int.natCast_one, hzone] using hfone
  have hfit := binary_fit_aux_valid_binary prec emax hprec hmax .mode_NE false
    (Pos.ofNat2 1) (emin prec emax) hcanon
  unfold binary_round_aux
  rw [hshrzero l]
  cases l with
  | loc_Exact =>
      simp [choice_mode, cond_incr, round_N, shr_record_of_loc, loc_of_shr_record,
        hshrzero, SpecFloat.valid_binary]
  | loc_Inexact o =>
      cases o with
      | lt =>
          simp [choice_mode, cond_incr, round_N, shr_record_of_loc,
            loc_of_shr_record, hshrzero, SpecFloat.valid_binary]
      | eq =>
          simp [choice_mode, cond_incr, round_N, shr_record_of_loc,
            loc_of_shr_record, hshrzero, SpecFloat.valid_binary]
      | gt =>
          simpa [choice_mode, cond_incr, round_N, shr_record_of_loc,
            loc_of_shr_record, hshrone, hofone] using hfit

/-- The exact finite/finite division performed by the negative-exponent
    branch of `Bparse` always produces a valid payload-free float under
    Flocq's format assumptions. -/
theorem bparse_SFdiv_valid_binary (hprec : 0 < prec) (hmax : prec < emax)
    (a b : Pos) :
    SpecFloat.valid_binary prec emax
      (SFdiv prec emax .mode_NE (.S754_finite false a 0)
        (.S754_finite false b 0)) = true := by
  rcases hcore : SFdiv_core_binary prec emax (a.toNat : Int) 0
      (b.toNat : Int) 0 with ⟨q, ez, l⟩
  have hresult :
      SFdiv prec emax .mode_NE (.S754_finite false a 0)
          (.S754_finite false b 0) =
        binary_round_aux prec emax .mode_NE false q ez l := by
    simp [SFdiv, hcore]
  rw [hresult]
  have hshape := hcore
  simp only [SFdiv_core_binary, Int.add_zero, Int.sub_zero, Prod.mk.injEq] at hshape
  obtain ⟨hq, hez, hl⟩ := hshape
  have hezle : ez ≤ 0 := by
    rw [← hez]
    exact Int.min_le_right _ _
  have hqeq : q =
      ((a.toNat : Int) * (2 : Int) ^ (-ez).toNat) / (b.toNat : Int) := by
    rw [← hq, hez]
    by_cases hneg : ez < 0
    · simp [hneg]
    · have hzero : ez = 0 := by omega
      simp [hzero]
  have hqnonneg : 0 ≤ q := by
    rw [hqeq]
    apply Int.ediv_nonneg
    · exact Int.mul_nonneg (Int.natCast_nonneg _) (Int.pow_nonneg (by omega))
    · exact Int.natCast_nonneg _
  have heminle : emin prec emax ≤ 0 := by
    unfold emin
    omega
  by_cases hezmin : ez = emin prec emax
  · by_cases hqzero : q = 0
    · rw [hqzero, hezmin]
      exact bparse_binary_round_aux_zero_emin_valid hprec hmax l
    · have hqpos : 0 < q := by omega
      apply binary_round_aux_valid_binary prec emax hprec hmax .mode_NE false
        q ez l hqpos
      rw [hezmin]
      unfold fexp
      exact Int.le_max_right _ _
  · have hezNormal :
        ez ≤ Zdigits2 (a.toNat : Int) - Zdigits2 (b.toNat : Int) - (prec : Int) := by
      by_cases hn : emin prec emax ≤
          Zdigits2 (a.toNat : Int) - Zdigits2 (b.toNat : Int) - (prec : Int)
      · rw [← hez]
        unfold fexp
        rw [Int.max_eq_left hn]
        exact Int.min_le_left _ _
      · have hmaxeq : max
            (Zdigits2 (a.toNat : Int) - Zdigits2 (b.toNat : Int) - (prec : Int))
            (emin prec emax) = emin prec emax := Int.max_eq_right (by omega)
        have : ez = emin prec emax := by
          rw [← hez]
          unfold fexp
          rw [hmaxeq, Int.min_eq_left heminle]
        exact (hezmin this).elim
    have hscaleI :
        (prec : Int) + (b.digits2.toNat : Int) ≤
          (a.digits2.toNat : Int) + (-ez) := by
      rw [Zdigits2_pos_toNat_round a, Zdigits2_pos_toNat_round b] at hezNormal
      omega
    have hnegcast : ((-ez).toNat : Int) = -ez :=
      Int.toNat_of_nonneg (by omega)
    have hscale :
        prec + b.digits2.toNat ≤ a.digits2.toNat + (-ez).toNat := by
      apply Int.ofNat_le.mp
      simpa only [Int.natCast_add, hnegcast] using hscaleI
    have hlower := bparse_scaled_div_lower a b (-ez).toNat prec hprec hscale
    rw [← hqeq] at hlower
    have hpowpos : (0 : Int) < (2 : Int) ^ (prec - 1) := Int.pow_pos (by omega)
    have hqpos : 0 < q := Int.lt_of_lt_of_le hpowpos hlower
    have hdigits := bparse_digits_ge q prec hqpos hprec hlower
    apply binary_round_aux_valid_binary prec emax hprec hmax .mode_NE false
      q ez l hqpos
    unfold fexp
    exact Int.le_trans (by omega) (Int.le_max_left _ _)

/-- The finite-by-finite division shape used by `Bparse` cannot take
    `binary_round_aux`'s totalized negative-mantissa/NaN branch. -/
theorem bparse_SFdiv_not_nan (a b : Pos) :
    (SFdiv prec emax .mode_NE (.S754_finite false a 0)
      (.S754_finite false b 0)).is_nan = false := by
  unfold SFdiv SFdiv_core_binary
  dsimp only
  apply binary_round_aux_not_nan
  apply Int.ediv_nonneg
  · split
    · exact Int.mul_nonneg (Int.natCast_nonneg _) (Int.pow_nonneg (by omega))
    · split
      · exact Int.natCast_nonneg _
      · have hmin : min
            (fexp prec emax (Zdigits2 (a.toNat : Int) - Zdigits2 (b.toNat : Int))) 0 ≤
            0 := by
          by_cases h : fexp prec emax
              (Zdigits2 (a.toNat : Int) - Zdigits2 (b.toNat : Int)) ≤ 0
          · rw [Int.min_eq_left h]
            exact h
          · rw [Int.min_eq_right (by omega)]
            exact Int.le_refl 0
        omega
  · exact Int.natCast_nonneg _

/-- `IEEE754_extra.is_finite_not_is_nan`. -/
theorem is_finite_not_is_nan (f : BinaryFloat prec emax) (h : f.is_finite = true) :
    f.is_nan = false := by
  cases f <;> first | rfl | exact Bool.noConfusion h

/-- `IEEE754_extra.is_finite_strict_finite`. -/
theorem is_finite_strict_finite (f : BinaryFloat prec emax)
    (h : f.is_finite_strict = true) : f.is_finite = true := by
  cases f <;> first | rfl | exact Bool.noConfusion h

/-! ### FP numbers that cannot be `-0.0` -/

/-- `IEEE754_extra.is_finite_pos0`. -/
def is_finite_pos0 : BinaryFloat prec emax → Bool
  | .B754_zero s => !s
  | .B754_infinity _ => false
  | .B754_nan _ _ _ => false
  | .B754_finite _ _ _ _ => true

/-- `is_finite_pos0` implies `is_finite` (structural half of
    `IEEE754_extra.Bsign_pos0`'s premise handling). -/
theorem is_finite_of_is_finite_pos0 (f : BinaryFloat prec emax)
    (h : f.is_finite_pos0 = true) : f.is_finite = true := by
  cases f <;> first | rfl | exact Bool.noConfusion h

-- PORTED(IEEE754_extra_reals.lean): `IEEE754_extra.Bsign_pos0`
--   (`is_finite_pos0 x = true → Bsign x = Rlt_bool (B2R x) 0`) and
--   `IEEE754_extra.B2R_inj_pos0` both quantify over `B2R : binary_float → R`
--   and use `B2R_Bsign_inj`.  There is no real-number layer in LCC
--   (docs/flocq-strategy.md §2), so neither statement can even be written.

/-- `IEEE754_extra.Beq_dec`: decidable equality on `binary_float`.
    Coq derives it by hand from `UIP_dec` on `bool`; in Lean the same fact is
    the `DecidableEq` instance of `LCC/Flocq/Binary.lean` (built from
    `B2FF_inj` + proof irrelevance).  Kept under its CompCert name. -/
def Beq_dec (f1 f2 : BinaryFloat prec emax) : Decidable (f1 = f2) := inferInstance

end BinaryFloat

/-! ## Conversion from an integer to a FP number

  `IEEE754_extra.BofZ` itself is `LCC/Flocq/Round.lean`'s
  `BinaryFloat.binary_normalize mode_NE n 0 false`.

  PORTED(IEEE754_extra_reals.lean): `integer_representable` is defined as
  `Z.abs n ≤ 2^emax - 2^(emax-prec) ∧ generic_format radix2 fexp (IZR n)`;
  its second conjunct is a real-number predicate, so the definition and the
  whole family that depends on it is out of reach:
  `integer_representable_n2p`, `integer_representable_2p`,
  `integer_representable_opp`, `integer_representable_n2p_wide`,
  `integer_representable_n`, `round_int_no_overflow`, `BofZ_correct`,
  `BofZ_finite`, `BofZ_representable`, `BofZ_exact`, `BofZ_finite_pos0`,
  `BofZ_finite_equal`, `BofZ_plus`, `BofZ_minus`, `BofZ_mult`,
  `BofZ_mult_2p`, `round_odd_flt`, `round_odd_fix`, `Zrnd_odd_int`,
  `BofZ_round_odd`.  Only the integer-arithmetic lemmas below survive. -/

/-- `IEEE754_extra.int_upper_bound_eq`:
    `2^emax - 2^(emax - prec) = (2^prec - 1) * 2^(emax - prec)`.
    (Coq's `emax - prec` is `Z` subtraction under `0 < prec < emax`; here the
    exponents are `Nat`, so the hypothesis `prec ≤ emax` makes `emax - prec`
    the same number.) -/
theorem int_upper_bound_eq (prec emax : Nat) (h : prec ≤ emax) :
    (2 : Int) ^ emax - 2 ^ (emax - prec) = (2 ^ prec - 1) * 2 ^ (emax - prec) := by
  have hsplit : (2 : Int) ^ emax = 2 ^ prec * 2 ^ (emax - prec) := by
    rw [← Int.pow_add]
    congr 1
    omega
  rw [hsplit, Int.sub_mul, Int.one_mul]

/-! ### Round-to-odd on integers — `IEEE754_extra` `int_round_odd` -/

/-- `IEEE754_extra.int_round_odd`:
    `(if (x mod 2^p =? 0) || Z.odd (x / 2^p) then x / 2^p else x / 2^p + 1) * 2^p`.
    All CompCert lemmas about it assume `0 ≤ p`; we write the shift amount as
    `p.toNat`, which agrees with Coq's `2^p` on that range.  Lean's `Int` `/`
    and `%` are Euclidean, hence equal to Coq's `Z.div`/`Z.modulo` for the
    positive divisor `2^p`, and `q % 2 = 1` is Coq's `Z.odd q`. -/
def int_round_odd (x p : Int) : Int :=
  (if x % 2 ^ p.toNat = 0 ∨ (x / 2 ^ p.toNat) % 2 = 1
   then x / 2 ^ p.toNat
   else x / 2 ^ p.toNat + 1) * 2 ^ p.toNat

/-- `IEEE754_extra.int_round_odd_exact`: rounding an exact multiple is the
    identity. -/
theorem int_round_odd_exact (p x : Int) (_hp : 0 ≤ p)
    (hdvd : (2 : Int) ^ p.toNat ∣ x) : int_round_odd x p = x := by
  have hzero : x % 2 ^ p.toNat = 0 := Int.emod_eq_zero_of_dvd hdvd
  unfold int_round_odd
  rw [if_pos (Or.inl hzero), Int.mul_comm]
  have := Int.mul_ediv_add_emod x ((2 : Int) ^ p.toNat)
  rw [hzero] at this
  omega

/-- `IEEE754_extra.int_round_odd_le`: round-to-odd is monotone.
    (CompCert proves this by transporting `Zrnd_le` for `Zrnd_odd` through
    `Zrnd_odd_int`; without reals we argue directly on quotients and
    remainders.) -/
theorem int_round_odd_le (p x y : Int) (_hp : 0 ≤ p) (hxy : x ≤ y) :
    int_round_odd x p ≤ int_round_odd y p := by
  have hd0 : (0 : Int) < 2 ^ p.toNat := Int.pow_pos (by decide)
  have hq : x / 2 ^ p.toNat ≤ y / 2 ^ p.toNat := Int.ediv_le_ediv hd0 hxy
  have hxd := Int.mul_ediv_add_emod x ((2 : Int) ^ p.toNat)
  have hyd := Int.mul_ediv_add_emod y ((2 : Int) ^ p.toNat)
  have hrx : 0 ≤ x % 2 ^ p.toNat := Int.emod_nonneg x (by omega)
  have hry : 0 ≤ y % 2 ^ p.toNat := Int.emod_nonneg y (by omega)
  have key : ∀ a b : Int, a ≤ b → a * 2 ^ p.toNat ≤ b * 2 ^ p.toNat := by
    intro a b hab
    exact Int.mul_le_mul_of_nonneg_right hab (Int.le_of_lt hd0)
  unfold int_round_odd
  refine key _ _ ?_
  rcases Int.lt_or_eq_of_le hq with hlt | heq
  · split <;> split <;> omega
  · have hrle : x % 2 ^ p.toNat ≤ y % 2 ^ p.toNat := by
      rw [heq] at hxd; omega
    rw [heq]
    split <;> split <;> omega

/-- Coq's `Z.lor n 1` on the integers reachable in `int_round_odd_shifts`.
    Core Lean has no bitwise `Int` operations, but the Coq proof of
    `IEEE754_extra.int_round_odd_shifts` establishes exactly the identity
    `(if Z.odd n then n else n + 1) = Z.lor n 1` (its inner `assert`), so we
    take that right-hand side as the definition. -/
def Zlor_one (n : Int) : Int := if n % 2 = 1 then n else n + 1

/-- `IEEE754_extra.int_round_odd_shifts`: `int_round_odd` in shift form,
    `Z.shiftl (if x mod 2^p =? 0 then Z.shiftr x p else Z.lor (Z.shiftr x p) 1) p`
    (with `Z.lor _ 1` written as `Zlor_one`, see above). -/
theorem int_round_odd_shifts (x p : Int) (_hp : 0 ≤ p) :
    int_round_odd x p =
      (if x % 2 ^ p.toNat = 0 then x >>> p.toNat
       else Zlor_one (x >>> p.toNat)) <<< p.toNat := by
  have hsr : x >>> p.toNat = x / 2 ^ p.toNat := by
    rw [Int.shiftRight_eq_div_pow]
    norm_cast
  unfold int_round_odd Zlor_one
  rw [hsr, Int.shiftLeft_eq]
  by_cases h0 : x % 2 ^ p.toNat = 0
  · rw [if_pos h0, if_pos (Or.inl h0)]
  · rw [if_neg h0]
    by_cases hodd : (x / 2 ^ p.toNat) % 2 = 1
    · rw [if_pos hodd, if_pos (Or.inr hodd)]
    · rw [if_neg hodd, if_neg (fun hor => hor.elim h0 hodd)]

/-! #### Bit-level characterization of `int_round_odd`

  Coq proves `int_round_odd_bits` with `Z.bits_inj'` and the `Z.shiftl`/`Z.shiftr`
  bit specifications.  Core Lean has no `Int` bit theory at all, so the four
  auxiliary facts below are proved here from `LCC/Lib/Zbits.lean`'s `Ztestbit`
  (which is Coq's `Z.testbit` with a `Nat` index) and Euclidean division. -/

/-- `Zbits.Ztestbit` as a division test (Coq `Z.testbit` unfolded through
    `Z.shiftr_div_pow2`). -/
private theorem Ztestbit_eq (x : Int) (i : Nat) :
    Zbits.Ztestbit x i = decide (x / 2 ^ i % 2 = 1) := by
  unfold Zbits.Ztestbit
  rw [Int.shiftRight_eq_div_pow]
  norm_cast

/-- Bit `0` is the parity bit. -/
private theorem Ztestbit_zero_eq (x : Int) :
    Zbits.Ztestbit x 0 = decide (x % 2 = 1) := by
  rw [Ztestbit_eq]
  simp

/-- Coq `Z.shiftr_spec`: shifting right by `p` shifts the bit indices down. -/
private theorem Ztestbit_shift (x : Int) (p j : Nat) :
    Zbits.Ztestbit (x / 2 ^ p) j = Zbits.Ztestbit x (p + j) := by
  rw [Ztestbit_eq, Ztestbit_eq, Int.ediv_ediv_of_nonneg
    (Int.le_of_lt (Int.pow_pos (by decide : (0:Int) < 2))), ← Int.pow_add]

/-- Coq `Z.shiftl_spec_low`: below the shift amount, all bits of `m * 2^p`
    are zero. -/
private theorem Ztestbit_mul_pow2_low (m : Int) (p i : Nat) (h : i < p) :
    Zbits.Ztestbit (m * 2 ^ p) i = false := by
  have hsplit : m * 2 ^ p = (m * 2 ^ (p - i)) * 2 ^ i := by
    rw [Int.mul_assoc, ← Int.pow_add]
    congr 2
    omega
  have hne : (2 : Int) ^ i ≠ 0 := Int.ne_of_gt (Int.pow_pos (by decide))
  have h2 : (2 : Int) ∣ 2 ^ (p - i) := by
    refine ⟨2 ^ (p - i - 1), ?_⟩
    rw [← Int.pow_succ']
    congr 1
    omega
  obtain ⟨c, hc⟩ := h2
  have heven : m * 2 ^ (p - i) % 2 = 0 := by
    refine Int.emod_eq_zero_of_dvd ⟨m * c, ?_⟩
    rw [hc, Int.mul_left_comm]
  rw [Ztestbit_eq, hsplit, Int.mul_ediv_cancel _ hne, heven]
  decide

/-- Coq `Z.shiftl_spec_high`: above the shift amount, `m * 2^p` has the bits
    of `m`, shifted up. -/
private theorem Ztestbit_mul_pow2_high (m : Int) (p i : Nat) (h : p ≤ i) :
    Zbits.Ztestbit (m * 2 ^ p) i = Zbits.Ztestbit m (i - p) := by
  have hne : (2 : Int) ^ p ≠ 0 := Int.ne_of_gt (Int.pow_pos (by decide))
  have hsplit : Zbits.Ztestbit (m * 2 ^ p) i =
      Zbits.Ztestbit ((m * 2 ^ p) / 2 ^ p) (i - p) := by
    rw [Ztestbit_shift]
    congr 1
    omega
  rw [hsplit, Int.mul_ediv_cancel _ hne]

/-- Coq `Z.bits_inj'`: an integer is determined by its bits.  (Proved from
    `Zbits.eqmod_same_bits`: agreeing on the low `n` bits for every `n` means
    the difference is divisible by every `2^n`, hence zero.) -/
private theorem Ztestbit_ext {x y : Int}
    (h : ∀ i : Nat, Zbits.Ztestbit x i = Zbits.Ztestbit y i) : x = y := by
  refine Classical.byContradiction (fun hne => ?_)
  obtain ⟨k, hk⟩ :=
    Zbits.eqmod_same_bits (x - y).natAbs x y (fun i _ => h i)
  have hlt : (x - y).natAbs < 2 ^ (x - y).natAbs := Nat.lt_two_pow_self
  have hlt' : ((x - y).natAbs : Int) < (2 : Int) ^ (x - y).natAbs := by
    have hc : ((x - y).natAbs : Int) < ((2 ^ (x - y).natAbs : Nat) : Int) := by
      exact_mod_cast hlt
    rwa [show ((2 ^ (x - y).natAbs : Nat) : Int) = (2 : Int) ^ (x - y).natAbs by
      push_cast; rfl] at hc
  have hpow : (0 : Int) < 2 ^ (x - y).natAbs := Int.pow_pos (by decide)
  have hkne : k ≠ 0 := by
    intro hk0
    apply hne
    rw [hk0] at hk
    omega
  rcases Int.lt_or_lt_of_ne hkne with hklt | hkgt
  · have hb : k * 2 ^ (x - y).natAbs ≤ (-1) * 2 ^ (x - y).natAbs :=
      Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt hpow)
    omega
  · have hb : (1 : Int) * 2 ^ (x - y).natAbs ≤ k * 2 ^ (x - y).natAbs :=
      Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt hpow)
    omega

/-- `IEEE754_extra.int_round_odd_bits`: the bit-level characterization of
    round-to-odd used by `Float.of_longu`/`Float.of_long` in lib/Floats.v.
    Deviation: Coq indexes bits by a `Z` with a `0 ≤ i` side condition; here bit
    indices are `Nat` and the shift amount `p` is a `Nat` cast into `Int` (all
    CompCert uses have `0 ≤ p`). -/
theorem int_round_odd_bits (x y : Int) (p : Nat)
    (below : ∀ i : Nat, i < p → Zbits.Ztestbit y i = false)
    (hat : Zbits.Ztestbit y p =
      if x % 2 ^ p = 0 then Zbits.Ztestbit x p else true)
    (above : ∀ i : Nat, p < i → Zbits.Ztestbit y i = Zbits.Ztestbit x i) :
    int_round_odd x (p : Int) = y := by
  have htn : ((p : Int)).toNat = p := Int.toNat_natCast p
  refine Ztestbit_ext (fun i => ?_)
  unfold int_round_odd
  rw [htn]
  rcases Nat.lt_trichotomy i p with hlt | heq | hgt
  · rw [below i hlt, Ztestbit_mul_pow2_low _ _ _ hlt]
  · subst heq
    rw [hat, Ztestbit_mul_pow2_high _ _ _ (Nat.le_refl _), Nat.sub_self,
      Ztestbit_zero_eq, Ztestbit_eq]
    by_cases h0 : x % 2 ^ i = 0
    · rw [if_pos h0, if_pos (Or.inl h0)]
    · rw [if_neg h0]
      by_cases hodd : x / 2 ^ i % 2 = 1
      · rw [if_pos (Or.inr hodd), hodd]
        decide
      · rw [if_neg (fun hor => hor.elim h0 hodd)]
        have h1 : (x / 2 ^ i + 1) % 2 = 1 := by omega
        rw [h1]
        decide
  · rw [above i hgt, Ztestbit_mul_pow2_high _ _ _ (Nat.le_of_lt hgt)]
    have hshift : Zbits.Ztestbit x i = Zbits.Ztestbit (x / 2 ^ p) (i - p) := by
      rw [Ztestbit_shift]
      congr 1
      omega
    rw [hshift]
    by_cases h0 : x % 2 ^ p = 0
    · rw [if_pos (Or.inl h0)]
    · by_cases hodd : x / 2 ^ p % 2 = 1
      · rw [if_pos (Or.inr hodd)]
      · rw [if_neg (fun hor => hor.elim h0 hodd),
          show i - p = 1 + (i - p - 1) by omega, ← Ztestbit_shift,
          ← Ztestbit_shift]
        have h1 : (x / 2 ^ p + 1) / 2 ^ 1 = x / 2 ^ p / 2 ^ 1 := by
          simp only [Int.pow_one]
          omega
        rw [h1]

/-! ### `ZofB` and `ZofB_range`

  The definitions are in `LCC/Flocq/Round.lean`.

  PORTED(IEEE754_extra_reals.lean): `ZofB_correct` (`ZofB f = if is_finite f then
  Some (Ztrunc (B2R f)) else None`) and everything derived from it —
  `Ztrunc_range_pos`, `Ztrunc_range_zero`, `ZofB_range_pos`, `ZofB_range_neg`,
  `ZofB_range_zero`, `ZofB_range_nonneg`, `ZofBofZ_exact`, `Zfloor_minus`,
  `ZofB_minus`, `ZofB_range_correct`, `ZofB_range_minus` — are statements
  about `B2R`/`Ztrunc` and cannot be expressed without reals.  The purely
  syntactic inversion lemma below is the part CompCert clients actually use
  when they only need the bounds back. -/

namespace BinaryFloat

variable {prec emax : Nat}

/-- `IEEE754_extra.ZofB_range_inversion`. -/
theorem ZofB_range_inversion (f : BinaryFloat prec emax) (zmin zmax n : Int)
    (h : ZofB_range f zmin zmax = some n) :
    zmin ≤ n ∧ n ≤ zmax ∧ ZofB f = some n := by
  unfold ZofB_range at h
  split at h
  · simp at h
  · next z hz =>
    split at h
    · next hb =>
      have hn : z = n := Option.some.inj h
      subst hn
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
      exact ⟨hb.1, hb.2, hz⟩
    · simp at h

/-- The converse of `ZofB_range_inversion`: the real-free half of
    `IEEE754_extra.ZofB_range_correct` (whose full statement needs
    `Ztrunc (B2R f)`). -/
theorem ZofB_range_intro (f : BinaryFloat prec emax) (zmin zmax n : Int)
    (h : ZofB f = some n) (h1 : zmin ≤ n) (h2 : n ≤ zmax) :
    ZofB_range f zmin zmax = some n := by
  simp only [ZofB_range, h, decide_eq_true_eq, Bool.and_eq_true, h1, h2,
    and_self, if_pos]

end BinaryFloat

/-! ## Algebraic identities: commutativity of addition and multiplication

  CompCert's proofs are structural (no `B2R`), so they port directly.  We first
  prove the commutation lemmas for the payload-free `SpecFloat` pipeline of
  `LCC/Flocq/Round.lean`, then lift them through the NaN handlers. -/

/-- Commutativity of `Fplus_naive` in its two operands (Coq: `Zplus_comm`
    inside `Bplus_commut`). -/
theorem Fplus_naive_comm (sx : Bool) (mx : Pos) (ex : Int) (sy : Bool) (my : Pos)
    (ey ez : Int) :
    Fplus_naive sx mx ex sy my ey ez = Fplus_naive sy my ey sx mx ex ez := by
  unfold Fplus_naive
  exact Int.add_comm _ _

/-- Commutativity of the `SpecFloat`-level addition (the structural core of
    `IEEE754_extra.Bplus_commut`). -/
theorem SFadd_comm (prec emax : Nat) (m : Mode) (x y : SpecFloat) :
    SFadd prec emax m x y = SFadd prec emax m y x := by
  cases x <;> cases y <;>
    simp only [SFadd] <;>
    first
      | rfl
      | (rename_i a b; cases a <;> cases b <;> rfl)
      | simp only [Fplus_naive, Int.min_comm, Int.add_comm]

/-- Commutativity of the `SpecFloat`-level multiplication (the structural core
    of `IEEE754_extra.Bmult_commut`). -/
theorem SFmul_comm (prec emax : Nat) (m : Mode) (x y : SpecFloat) :
    SFmul prec emax m x y = SFmul prec emax m y x := by
  cases x <;> cases y <;>
    simp only [SFmul] <;>
    first
      | rfl
      | simp only [Bool.xor_comm, Int.add_comm, Int.mul_comm]

namespace BinaryFloat

variable {prec emax : Nat}

/-- `IEEE754_extra.Bplus_commut`. -/
theorem Bplus_commut
    (plus_nan : BinaryFloat prec emax → BinaryFloat prec emax →
      { x : BinaryFloat prec emax // x.is_nan = true })
    (m : Mode) (x y : BinaryFloat prec emax) (hnan : plus_nan x y = plus_nan y x) :
    Bplus plus_nan m x y = Bplus plus_nan m y x := by
  unfold Bplus
  rw [hnan, SFadd_comm]

/-- `IEEE754_extra.Bmult_commut`. -/
theorem Bmult_commut
    (mult_nan : BinaryFloat prec emax → BinaryFloat prec emax →
      { x : BinaryFloat prec emax // x.is_nan = true })
    (m : Mode) (x y : BinaryFloat prec emax) (hnan : mult_nan x y = mult_nan y x) :
    Bmult mult_nan m x y = Bmult mult_nan m y x := by
  unfold Bmult
  rw [hnan, SFmul_comm]

-- PORTED(IEEE754_extra_reals2.lean): `IEEE754_extra.Bmult2_Bplus` (`x + x = x * 2`) is proved
-- from `Bmult_correct`/`Bplus_correct` and `B2R_Bsign_inj`; all three are
-- real-valued statements of Flocq's `Binary.v` that LCC does not have.

end BinaryFloat

/-! ## Divisions that can be turned into multiplications by an inverse -/

/-- `IEEE754_extra.Bexact_inverse_mantissa := Z.iter (prec - 1) xO xH`,
    i.e. the positive `2^(prec-1)`. -/
def Bexact_inverse_mantissa (prec : Nat) : Pos := Pos.shiftl_nat .xH (prec - 1)

/-- `Pos.shiftl_nat` adds `n` binary digits (auxiliary, matching the `DIGITS`
    claim inside Coq's `Bexact_inverse_mantissa_digits2_pos`). -/
theorem digits2_shiftl_nat (p : Pos) (n : Nat) :
    (p.shiftl_nat n).digits2.toNat = p.digits2.toNat + n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Pos.shiftl_nat, Pos.digits2, Pos.toNat_succ, ih]
    omega

/-- `IEEE754_extra.Bexact_inverse_mantissa_value`. -/
theorem Bexact_inverse_mantissa_value (prec : Nat) :
    (Bexact_inverse_mantissa prec).toNat = 2 ^ (prec - 1) := by
  unfold Bexact_inverse_mantissa
  rw [toNat_shiftl_nat]
  exact Nat.one_mul _

/-- `IEEE754_extra.Bexact_inverse_mantissa_digits2_pos`. -/
theorem Bexact_inverse_mantissa_digits2_pos (prec : Nat) (hprec : 0 < prec) :
    (Bexact_inverse_mantissa prec).digits2.toNat = prec := by
  unfold Bexact_inverse_mantissa
  rw [digits2_shiftl_nat]
  have : (Pos.xH.digits2).toNat = 1 := rfl
  omega

/-- `IEEE754_extra.bounded_Bexact_inverse`. -/
theorem bounded_Bexact_inverse (prec emax : Nat) (hprec : 0 < prec) (e : Int) :
    (emin prec emax ≤ e ∧ e ≤ (emax : Int) - (prec : Int)) ↔
      bounded prec emax (Bexact_inverse_mantissa prec) e = true := by
  simp only [bounded, canonical_mantissa, fexp, Bool.and_eq_true,
    decide_eq_true_eq, Bexact_inverse_mantissa_digits2_pos prec hprec]
  omega

namespace BinaryFloat

variable {prec emax : Nat}

/-- `IEEE754_extra.Bexact_inverse`: if `f` is `± 2^e` (a mantissa of exactly
    `2^(prec-1)`), return the float `± 2^(-e)`, else `none`.

    Deviation: Coq's `Program Definition` discharges the `bounded` obligation
    from the argument's own `bounded` proof; we re-check the decidable
    `bounded` instead (as `LCC/Flocq/Round.lean` does elsewhere).  The two
    agree: `Bexact_inverse_total` below shows that under `0 < prec` the check
    always succeeds when Coq's guards `emin ≤ e'` and `e' ≤ emax` do.  (This is
    also, verbatim, the private `exact_inverse` of `LCC/X86/SelectDiv.lean`.) -/
def Bexact_inverse (f : BinaryFloat prec emax) : Option (BinaryFloat prec emax) :=
  match f with
  | .B754_finite s m e _ =>
    if m = Bexact_inverse_mantissa prec then
      let e' := -e - ((prec : Int) - 1) * 2
      if h : bounded prec emax m e' = true then some (.B754_finite s m e' h)
      else none
    else none
  | _ => none

/-- Coq's obligation for `IEEE754_extra.Bexact_inverse`: on a well-formed
    argument with mantissa `2^(prec-1)`, the reciprocal exponent is in range,
    so the `bounded` re-check of our definition never fails and
    `Bexact_inverse` returns the same result as Coq's `Program Definition`. -/
theorem Bexact_inverse_total (hprec : 0 < prec) (s : Bool) (e : Int)
    (hb : bounded prec emax (Bexact_inverse_mantissa prec) e = true)
    (h1 : emin prec emax ≤ -e - ((prec : Int) - 1) * 2)
    (_h2 : -e - ((prec : Int) - 1) * 2 ≤ (emax : Int)) :
    ∃ h, Bexact_inverse (.B754_finite s (Bexact_inverse_mantissa prec) e hb) =
      some (.B754_finite s (Bexact_inverse_mantissa prec)
        (-e - ((prec : Int) - 1) * 2) h) := by
  have hrange := (bounded_Bexact_inverse prec emax hprec e).mpr hb
  have hb' : bounded prec emax (Bexact_inverse_mantissa prec)
      (-e - ((prec : Int) - 1) * 2) = true := by
    refine (bounded_Bexact_inverse prec emax hprec _).mp ⟨h1, ?_⟩
    have : emin prec emax ≤ e := hrange.1
    unfold emin at this
    omega
  refine ⟨hb', ?_⟩
  simp [Bexact_inverse, hb']

/- The converse shape invariant for a successful `Bexact_inverse` call. -/
theorem Bexact_inverse_result_shape (f f' : BinaryFloat prec emax)
    (h : Bexact_inverse f = some f') :
    ∃ (s : Bool) (e : Int)
      (hb : bounded prec emax (Bexact_inverse_mantissa prec) e = true)
      (hb' : bounded prec emax (Bexact_inverse_mantissa prec)
        (-e - ((prec : Int) - 1) * 2) = true),
      f = .B754_finite s (Bexact_inverse_mantissa prec) e hb ∧
      f' = .B754_finite s (Bexact_inverse_mantissa prec)
        (-e - ((prec : Int) - 1) * 2) hb' := by
  cases f with
  | B754_zero s => simp [Bexact_inverse] at h
  | B754_infinity s => simp [Bexact_inverse] at h
  | B754_nan s payload hp => simp [Bexact_inverse] at h
  | B754_finite s m e hb0 =>
    simp only [Bexact_inverse] at h
    by_cases hm : m = Bexact_inverse_mantissa prec
    · rw [if_pos hm] at h
      by_cases hbd : bounded prec emax m (-e - ((prec : Int) - 1) * 2) = true
      · rw [dif_pos hbd] at h
        subst m
        have hf' := Option.some.inj h
        subst f'
        exact ⟨s, e, hb0, hbd, rfl, rfl⟩
      · rw [dif_neg hbd] at h
        simp at h
    · rw [if_neg hm] at h
      simp at h

/-- The real-free fragment of `IEEE754_extra.Bexact_inverse_correct`: the
    argument and the result are finite and nonzero, and they have the same
    sign.  The two remaining conjuncts of the Coq statement
    (`B2R f' = / B2R f` and `B2R f ≠ 0`) are real-valued.
    PORTED(IEEE754_extra_reals.lean): complete once a `B2R` layer exists. -/
theorem Bexact_inverse_correct_finite_sign (f f' : BinaryFloat prec emax)
    (h : Bexact_inverse f = some f') :
    f.is_finite_strict = true ∧ f'.is_finite_strict = true ∧
      f'.Bsign = f.Bsign := by
  cases f with
  | B754_zero _ => simp [Bexact_inverse] at h
  | B754_infinity _ => simp [Bexact_inverse] at h
  | B754_nan _ _ _ => simp [Bexact_inverse] at h
  | B754_finite s m e hb =>
    simp only [Bexact_inverse] at h
    by_cases hm : m = Bexact_inverse_mantissa prec
    · rw [if_pos hm] at h
      by_cases hbd : bounded prec emax m (-e - ((prec : Int) - 1) * 2) = true
      · rw [dif_pos hbd] at h
        have hf := Option.some.inj h
        subst hf
        exact ⟨rfl, rfl, rfl⟩
      · rw [dif_neg hbd] at h; simp at h
    · rw [if_neg hm] at h; simp at h

-- PORTED(IEEE754_extra_reals2.lean): `IEEE754_extra.Bdiv_mult_inverse`
-- (`Bdiv x y = Bmult x z` when `Bexact_inverse y = Some z`) is proved from
-- `Bdiv_correct`/`Bmult_correct` plus `B2R_Bsign_inj`: real-valued.

end BinaryFloat

/-! ## Conversion from scientific notation — `Bparse` -/

/-- The `Nat`-valued core of CompCert's Russian-peasant exponentiation.
    Recursing on the binary representation of `y` is logarithmic in its value,
    unlike recursing on `y.toNat`. -/
private def posPowNat (x : Nat) : Pos → Nat
  | .xH => x
  | .xO y =>
      let z := posPowNat x y
      z * z
  | .xI y =>
      let z := posPowNat x y
      x * (z * z)

private theorem posPowNat_spec (x : Nat) (y : Pos) :
    posPowNat x y = x ^ y.toNat := by
  induction y with
  | xH => simp [posPowNat, Pos.toNat]
  | xO y ih =>
    simp only [posPowNat, ih, Pos.toNat]
    rw [show 2 * y.toNat = y.toNat + y.toNat by omega, Nat.pow_add]
  | xI y ih =>
    simp only [posPowNat, ih, Pos.toNat]
    rw [show 2 * y.toNat + 1 = y.toNat + y.toNat + 1 by omega,
      Nat.pow_succ, Nat.pow_add]
    ac_rfl

/-- `IEEE754_extra.pos_pow`: Russian-peasant exponentiation of positives,
    following the source recursion on the binary exponent. -/
def pos_pow (x y : Pos) : Pos := Pos.ofNat2 (posPowNat x.toNat y)

/-- `IEEE754_extra.pos_pow_spec`. -/
theorem pos_pow_spec (x y : Pos) : (pos_pow x y).toNat = x.toNat ^ y.toNat := by
  unfold pos_pow
  rw [Pos.toNat_ofNat2 _ (by
    rw [posPowNat_spec]
    exact Nat.pow_pos (Pos.toNat_pos x)), posPowNat_spec]

/-- Coq stdlib `Z.log2` (`0` on non-positive arguments). -/
def Zlog2 (n : Int) : Int := if n ≤ 0 then 0 else (Nat.log2 n.toNat : Int)

/-- Coq stdlib `Z.log2_up`: `0` for `n ≤ 1`, else `Z.log2 (n - 1) + 1`. -/
def Zlog2_up (n : Int) : Int := if n ≤ 1 then 0 else Zlog2 (n - 1) + 1

namespace BinaryFloat

variable {prec emax : Nat}

/-- Flocq `Binary.BSN2B'`: materialize a `SpecFloat` known not to be a NaN as a
    `binary_float`, without a NaN handler.  Deviation (as for
    `BinaryFloat.binary_normalize` in `LCC/Flocq/Round.lean`): Coq transports a
    `¬ is_nan` proof and a `valid_binary` proof, we re-check `bounded` and fall
    back to `+0.0` on the two unreachable branches. -/
def BSN2B' : SpecFloat → BinaryFloat prec emax
  | .S754_zero s => .B754_zero s
  | .S754_infinity s => .B754_infinity s
  | .S754_nan => .B754_zero false          -- unreachable (Coq's obligation)
  | .S754_finite s m e =>
    if h : bounded prec emax m e = true then .B754_finite s m e h
    else .B754_zero false                  -- unreachable pending Stage-2 proofs

/-- The proof-erased materializer never produces a NaN.  The `S754_nan` and
    failed-bounded branches are deliberately totalized to positive zero. -/
theorem BSN2B'_not_nan (x : SpecFloat) :
    (BSN2B' (prec := prec) (emax := emax) x).is_nan = false := by
  cases x with
  | S754_zero s => rfl
  | S754_infinity s => rfl
  | S754_nan => rfl
  | S754_finite s m e =>
    by_cases hb : bounded prec emax m e = true <;>
      simp [BinaryFloat.is_nan, BSN2B', hb]

/-- On valid non-NaN inputs, the legacy checked materializer agrees with the
    proof-carrying materializer from `Round`. -/
theorem BSN2B'_eq_SF2B_valid_non_nan (x : SpecFloat)
    (hv : SpecFloat.valid_binary prec emax x = true) (hn : x.is_nan = false) :
    BSN2B' (prec := prec) (emax := emax) x = SF2B_valid_non_nan x hv hn := by
  cases x with
  | S754_zero s => rfl
  | S754_infinity s => rfl
  | S754_nan => simp [SpecFloat.is_nan] at hn
  | S754_finite s mm ee =>
      have hb : bounded prec emax mm ee = true := hv
      simp only [BSN2B', dif_pos hb, SF2B_valid_non_nan]

/-- `IEEE754_extra.Bparse base m e`: the float closest to `m * base ^ e`,
    computed with round-to-odd then round-to-nearest-even, with the very large
    and very small exponents short-circuited to `+∞` and `+0.0`.
    Coq's `Zpos p`/`Zneg p` case split on `e` is written here as a sign test. -/
def Bparse (base m : Pos) (e : Int) : BinaryFloat prec emax :=
  if e = 0 then
    BofZ (m.toNat : Int)
  else if 0 < e then
    if e * Zlog2 (base.toNat : Int) < (emax : Int) then
      BofZ ((m.toNat : Int) * ((pos_pow base (Pos.ofNat2 e.toNat)).toNat : Int))
    else .B754_infinity false
  else
    if e * Zlog2 (base.toNat : Int) + Zlog2_up (m.toNat : Int) < emin prec emax then
      .B754_zero false
    else
      BSN2B' (SFdiv prec emax .mode_NE (.S754_finite false m 0)
        (.S754_finite false (pos_pow base (Pos.ofNat2 (-e).toNat)) 0))

/-- Proof-carrying `Bparse` under Flocq's format hypotheses.  Its division
    branch contains neither an executable boundedness check nor an invalid
    finite/NaN fallback.  The generic `Bparse` above remains available for
    callers whose format parameters are not accompanied by these proofs. -/
def Bparse_proved (hprec : 0 < prec) (hmax : prec < emax)
    (base m : Pos) (e : Int) : BinaryFloat prec emax :=
  if e = 0 then
    BofZ (m.toNat : Int)
  else if 0 < e then
    if e * Zlog2 (base.toNat : Int) < (emax : Int) then
      BofZ ((m.toNat : Int) * ((pos_pow base (Pos.ofNat2 e.toNat)).toNat : Int))
    else .B754_infinity false
  else
    if e * Zlog2 (base.toNat : Int) + Zlog2_up (m.toNat : Int) < emin prec emax then
      .B754_zero false
    else
      let divisor := pos_pow base (Pos.ofNat2 (-e).toNat)
      let z := SFdiv prec emax .mode_NE (.S754_finite false m 0)
        (.S754_finite false divisor 0)
      SF2B_valid_non_nan z
        (bparse_SFdiv_valid_binary hprec hmax m divisor)
        (bparse_SFdiv_not_nan m divisor)

/-- The generic and proof-carrying parsers agree whenever the format satisfies
    Flocq's standard assumptions. -/
theorem Bparse_eq_proved (hprec : 0 < prec) (hmax : prec < emax)
    (base m : Pos) (e : Int) :
    Bparse (prec := prec) (emax := emax) base m e =
      Bparse_proved hprec hmax base m e := by
  unfold Bparse Bparse_proved
  by_cases hzero : e = 0
  · simp [hzero]
  · simp only [if_neg hzero]
    by_cases hpos : 0 < e
    · simp only [if_pos hpos]
    · simp only [if_neg hpos]
      by_cases hsmall :
          e * Zlog2 (base.toNat : Int) + Zlog2_up (m.toNat : Int) < emin prec emax
      · simp only [if_pos hsmall]
      · simp only [if_neg hsmall]
        exact BSN2B'_eq_SF2B_valid_non_nan _
          (bparse_SFdiv_valid_binary hprec hmax m
            (pos_pow base (Pos.ofNat2 (-e).toNat)))
          (bparse_SFdiv_not_nan m (pos_pow base (Pos.ofNat2 (-e).toNat)))

theorem BofZ_not_nan (n : Int) :
    (BofZ (prec := prec) (emax := emax) n).is_nan = false := by
  unfold BofZ binary_normalize
  cases h : Flocq.binary_normalize prec emax .mode_NE n 0 false with
  | S754_zero s => rfl
  | S754_infinity s => rfl
  | S754_nan => rfl
  | S754_finite s m e =>
    by_cases hb : bounded prec emax m e = true <;>
      simp [BinaryFloat.is_nan, hb]

/-- The computable parser's totalized result is never a NaN. -/
theorem Bparse_not_nan (base m : Pos) (e : Int) :
    (Bparse (prec := prec) (emax := emax) base m e).is_nan = false := by
  unfold Bparse
  by_cases h0 : e = 0
  · simp [h0, BofZ_not_nan]
  · rw [if_neg h0]
    by_cases hp : 0 < e
    · rw [if_pos hp]
      by_cases hb : e * Zlog2 (base.toNat : Int) < (emax : Int)
      · simp [hb, BofZ_not_nan]
      · simp [hb, is_nan]
    · rw [if_neg hp]
      by_cases hs : e * Zlog2 (base.toNat : Int) + Zlog2_up (m.toNat : Int) <
          emin prec emax
      · simp [hs, is_nan]
      · simp [hs, BSN2B'_not_nan]

-- PORTED(IEEE754_extra_reals.lean): `IEEE754_extra.Bparse_correct` and its auxiliaries
-- `Zpower_log`, `bpow_log_pos`, `bpow_log_neg`, `round_integer_overflow`,
-- `round_NE_underflows`, `round_integer_underflow` are all statements about
-- `round radix2 fexp` on reals.

end BinaryFloat

/-! ## Section `Conversions` and `Compose_Conversions`

  `IEEE754_extra.Bconv` is defined in `LCC/Flocq/Round.lean`.

  PORTED(IEEE754_extra_reals.lean): `Bconv_correct`, `Bconv_widen_exact`, `Bconv_BofZ`,
  `ZofB_Bconv`, `ZofB_range_Bconv`, `Bcompare_Bconv_widen` and
  `Bconv_narrow_widen` are all stated with `B2R`/`round`.  The two instances
  CompCert's x86 selection proof actually needs are proved constructively, at
  the binary32/binary64 formats, in `LCC/Flocq/FloatConv.lean`
  (`Float32'.to_intu_double`, `Float32'.of_intu_double`).
 -/

/-! ## Validation

  The first guard exercises `pos_pow` at an exponent whose numeric value is far
  too large for value-linear recursion.  `Bparse` then exercises the
  `SFdiv`/`binary_round` pipeline of `LCC/Flocq/Round.lean`.  The expected bit
  patterns below are x86-64 hardware doubles (`(0.1 : Float).toBits`, …); a
  failing `#guard` fails elaboration, so these run on every build.
  More kernel tests live in `LCC/Flocq/Tests.lean`. -/

section Validation

-- The exponent is 2^60, but its binary representation has only 61 constructors.
#guard pos_pow .xH (Pos.shiftl_nat .xH 60) = .xH

private def bparse64 (m : Nat) (e : Int) : BitVec 64 :=
  bits_of_b64 (BinaryFloat.Bparse (prec := 53) (emax := 1024)
    (Pos.ofNat2 10) (Pos.ofNat2 m) e)

-- 3 = 3e0, exact
#guard bparse64 3 0 = 0x4008000000000000#64
-- 0.125 = 125e-3, exact
#guard bparse64 125 (-3) = 0x3FC0000000000000#64
-- 0.1 = 1e-1, the classic inexact decimal literal
#guard bparse64 1 (-1) = 0x3FB999999999999A#64
-- 1234.56789 = 123456789e-5
#guard bparse64 123456789 (-5) = 0x40934A4584F4C6E7#64
-- 1e400 overflows to +∞, 1e-400 underflows to +0.0 (the short-circuit branches)
#guard bparse64 1 400 = 0x7FF0000000000000#64
#guard bparse64 1 (-400) = 0x0000000000000000#64

-- Round-to-odd on integers: 4 is exact, 5 and 7 both round to 6 (quotient 3,
-- which is odd), and rounding is symmetric on negatives.
#guard int_round_odd 4 1 = 4
#guard int_round_odd 5 1 = 6
#guard int_round_odd 7 1 = 6
#guard int_round_odd (-5) 1 = -6

end Validation

end Flocq
end LCC
