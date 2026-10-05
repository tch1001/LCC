/-
  LCC — Lean C Compiler
  Port of Flocq `Core/Digits.v` (Flocq 4.2.2): digit extraction (`Zdigit`),
  shifts (`Zscale`), slices (`Zslice`) and the digit-count function `Zdigits`
  over a generic radix, plus the radix-2 bridge to the computable kernel's
  `Pos.digits2` (LCC/Flocq/Binary.lean) / `Zdigits2` (LCC/Flocq/Round.lean).

  Source of truth: /home/degen2/lcc/flocq/Core/Digits.v

  Mapping conventions (docs/progress/Flocq-Reals-substrate.md):
  - Coq `Z` is Lean `Int`; Coq `Z.quot`/`Z.rem` (truncated, remainder has the
    sign of the dividend) are Lean `Int.tdiv`/`Int.tmod`.
  - The section variable `beta : radix` becomes an explicit leading argument.
  - `Zdigits` deviation: Coq computes it with the fuel-based `Zdigits_aux`
    loop (fuel `digits2_Pnat`); we define the same value directly from
    Mathlib's `Nat.log` (mirroring `mag`'s use of `Int.log` in Raux.lean).
    `Zdigits_correct` + `Zdigits_unique` pin the function down extensionally,
    so every Coq lemma keeps its exact statement.  Consequently
    `digits2_Pnat`, `digits2_Pnat_correct` and `Zdigits_aux` have no Lean
    counterpart (the kernel-side bit counter is `Pos.digits2`, whose
    correctness lemma is `Pos.digits2_spec` in LCC/Flocq/Bits.lean), and
    `Z_of_nat_S_digits2_Pnat` is subsumed by `Zpos_digits2_pos` below.
  - Zaux.v's truncated div/mod helpers (`ZOdiv_small_abs`, `ZOmod_small_abs`,
    `ZOmod_mod_mult`, `ZOdiv_mod_mult`, `Zquot_Zquot`, `Zsame_sign_odiv`)
    were deliberately dropped from Reals/Zaux.lean ("Div_Mod/Same_sign —
    Calc wave"); the ones Digits.v needs are proved here, next to their use.
    Proof pattern: `tdiv`/`tmod` are odd in the dividend (`Int.neg_tdiv`/
    `Int.neg_tmod`), so prove the nonnegative case — where they agree with
    `ediv`/`emod` or reduce to `Nat` — and lift.
-/

import LCC.Flocq.Reals.Zaux
import LCC.Flocq.Bits
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace LCC.Flocq

/-! ## Truncated div/mod helpers — Coq `Zaux.v`, section `Div_Mod` -/

/-- Helper (not in Coq): `|n|` as the cast of `Int.natAbs`, in the direction
    the `omega`-driven proofs below rewrite. -/
theorem abs_eq_natAbs' (n : Int) : |n| = (n.natAbs : Int) := by
  rcases le_or_gt 0 n with h | h
  · rw [abs_of_nonneg h]; omega
  · rw [abs_of_neg h]; omega

/-- Coq `Zaux.ZOdiv_small_abs`: `|a| < b → Z.quot a b = 0`. -/
theorem ZOdiv_small_abs (a b : Int) (h : |a| < b) : a.tdiv b = 0 := by
  rcases le_or_gt 0 a with ha | ha
  · exact Int.tdiv_eq_zero_of_lt ha (by rwa [abs_of_nonneg ha] at h)
  · rw [← neg_neg a, Int.neg_tdiv,
      Int.tdiv_eq_zero_of_lt (by omega) (by rwa [abs_of_neg ha] at h), neg_zero]

/-- Coq `Zaux.ZOmod_small_abs`: `|a| < b → Z.rem a b = a`. -/
theorem ZOmod_small_abs (a b : Int) (h : |a| < b) : a.tmod b = a := by
  rcases le_or_gt 0 a with ha | ha
  · exact Int.tmod_eq_of_lt ha (by rwa [abs_of_nonneg ha] at h)
  · rw [← neg_neg a, Int.neg_tmod,
      Int.tmod_eq_of_lt (by omega) (by rwa [abs_of_neg ha] at h)]

/-- Coq `Zaux.ZOmod_mod_mult`: `Z.rem (Z.rem n (a*b)) b = Z.rem n b`. -/
theorem ZOmod_mod_mult (n a b : Int) : (n.tmod (a * b)).tmod b = n.tmod b :=
  Int.tmod_tmod_of_dvd n (dvd_mul_left b a)

/-- Coq `Zaux.ZOdiv_mod_mult`: `Z.quot (Z.rem n (a*b)) a = Z.rem (Z.quot n a) b`.
    Stated for `0 ≤ a`, `0 ≤ b` — the only shape Digits.v uses (powers of the
    radix); Coq's unconditional version needs the same-sign machinery. -/
theorem ZOdiv_mod_mult (n a b : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (n.tmod (a * b)).tdiv a = (n.tdiv a).tmod b := by
  have key : ∀ m : Int, 0 ≤ m → (m.tmod (a * b)).tdiv a = (m.tdiv a).tmod b := by
    intro m hm
    obtain ⟨m', rfl⟩ := Int.eq_ofNat_of_zero_le hm
    obtain ⟨a', rfl⟩ := Int.eq_ofNat_of_zero_le ha
    obtain ⟨b', rfl⟩ := Int.eq_ofNat_of_zero_le hb
    have h := Nat.mod_mul_right_div_self m' a' b'
    simp only [← Int.natCast_mul, ← Int.ofNat_tmod, ← Int.ofNat_tdiv]
    exact_mod_cast h
  rcases le_or_gt 0 n with hn | hn
  · exact key n hn
  · have h := key (-n) (by omega)
    rw [Int.neg_tmod, Int.neg_tdiv, Int.neg_tdiv, Int.neg_tmod] at h
    omega

/-- Coq stdlib `Z.quot_quot` (first-divisor-nonnegative case, all Digits.v
    needs): `Z.quot (Z.quot a b) c = Z.quot a (b*c)`. -/
theorem Zquot_Zquot (a b c : Int) (hb : 0 ≤ b) :
    (a.tdiv b).tdiv c = a.tdiv (b * c) := by
  have key : ∀ m : Int, 0 ≤ m → (m.tdiv b).tdiv c = m.tdiv (b * c) := by
    intro m hm
    rw [Int.tdiv_eq_ediv_of_nonneg hm, Int.tdiv_eq_ediv_of_nonneg (Int.ediv_nonneg hm hb),
      Int.tdiv_eq_ediv_of_nonneg hm]
    exact Int.ediv_ediv_of_nonneg hb
  rcases le_or_gt 0 a with ha | ha
  · exact key a ha
  · have h := key (-a) (by omega)
    rw [Int.neg_tdiv, Int.neg_tdiv, Int.neg_tdiv] at h
    omega

/-- Coq `Zaux.Zsame_sign_odiv`: `0 ≤ v → 0 ≤ u * Z.quot u v`. -/
theorem Zsame_sign_odiv (u v : Int) (hv : 0 ≤ v) : 0 ≤ u * u.tdiv v := by
  rcases le_or_gt 0 u with hu | hu
  · exact mul_nonneg hu (Int.tdiv_nonneg hu hv)
  · have h1 : u.tdiv v ≤ 0 := by
      have h := Int.tdiv_nonneg (by omega : (0:Int) ≤ -u) hv
      rw [Int.neg_tdiv] at h; omega
    have h2 := mul_nonneg (neg_nonneg.mpr hu.le) (neg_nonneg.mpr h1)
    rwa [neg_mul_neg] at h2

/-- Helper (not in Coq): `beta^1 = beta` in the Coq-`Zpower` sense. -/
theorem Zpower_1 (beta : Radix) : Zpower beta.val 1 = beta.val := by
  rw [Zpower_of_nonneg _ zero_le_one]
  simp

/-! ## Digit extraction — Coq `Digits.v`, section `Fcore_digits` -/

/-- Coq `Digits.Zdigit`: digit of rank `k` of `n` in radix `beta`
    (`Z.rem (Z.quot n (beta^k)) beta`; digits of a negative number are
    nonpositive, matching truncated division). -/
def Zdigit (beta : Radix) (n k : Int) : Int :=
  (n.tdiv (Zpower beta.val k)).tmod beta.val

/-- Coq `Digits.Zdigit_lt`: digits at negative ranks are `0`. -/
theorem Zdigit_lt (beta : Radix) (n k : Int) (hk : k < 0) : Zdigit beta n k = 0 := by
  unfold Zdigit
  rw [Zpower_of_neg _ hk, Int.tdiv_zero, Int.zero_tmod]

/-- Coq `Digits.Zdigit_0`: all digits of `0` are `0`. -/
theorem Zdigit_0 (beta : Radix) (k : Int) : Zdigit beta 0 k = 0 := by
  unfold Zdigit
  rw [Int.zero_tdiv, Int.zero_tmod]

/-- Coq `Digits.Zdigit_opp`: `Zdigit (-n) k = -(Zdigit n k)`. -/
theorem Zdigit_opp (beta : Radix) (n k : Int) :
    Zdigit beta (-n) k = -Zdigit beta n k := by
  unfold Zdigit
  rw [Int.neg_tdiv, Int.neg_tmod]

/-- Coq `Digits.Zdigit_ge_Zpower_pos`: digits of `0 ≤ n < beta^e` vanish from
    rank `e` on. -/
theorem Zdigit_ge_Zpower_pos (beta : Radix) (e n : Int)
    (hn : 0 ≤ n ∧ n < Zpower beta.val e) (k : Int) (hk : e ≤ k) :
    Zdigit beta n k = 0 := by
  unfold Zdigit
  rw [Int.tdiv_eq_zero_of_lt hn.1 (lt_of_lt_of_le hn.2 (Zpower_le beta e k hk)),
    Int.zero_tmod]

/-- Coq `Digits.Zdigit_ge_Zpower`: digits of `|n| < beta^e` vanish from rank
    `e` on. -/
theorem Zdigit_ge_Zpower (beta : Radix) (e n : Int)
    (hn : |n| < Zpower beta.val e) (k : Int) (hk : e ≤ k) :
    Zdigit beta n k = 0 := by
  rcases le_or_gt 0 n with h | h
  · exact Zdigit_ge_Zpower_pos beta e n ⟨h, by rwa [abs_of_nonneg h] at hn⟩ k hk
  · rw [← neg_neg n, Zdigit_opp,
      Zdigit_ge_Zpower_pos beta e (-n) ⟨by omega, by rwa [abs_of_neg h] at hn⟩ k hk,
      neg_zero]

/-- Coq `Digits.Zdigit_not_0_pos`: the leading digit of
    `beta^e ≤ n < beta^(e+1)` is nonzero. -/
theorem Zdigit_not_0_pos (beta : Radix) (e n : Int) (he : 0 ≤ e)
    (hn : Zpower beta.val e ≤ n ∧ n < Zpower beta.val (e + 1)) :
    Zdigit beta n e ≠ 0 := by
  have hpe : 0 < Zpower beta.val e := Zpower_gt_0 beta e he
  have hn0 : 0 ≤ n := le_trans hpe.le hn.1
  have hsplit : Zpower beta.val (e + 1) = Zpower beta.val e * beta.val := by
    rw [Zpower_plus beta.val e 1 he zero_le_one, Zpower_1]
  unfold Zdigit
  rw [Int.tdiv_eq_ediv_of_nonneg hn0]
  have h1 : 1 ≤ n / Zpower beta.val e := by
    rw [Int.le_ediv_iff_mul_le hpe]
    omega
  have h2 : n / Zpower beta.val e < beta.val := by
    rw [Int.ediv_lt_iff_lt_mul hpe]
    calc n < Zpower beta.val (e + 1) := hn.2
    _ = beta.val * Zpower beta.val e := by rw [hsplit]; ring
  rw [Int.tmod_eq_of_lt (by omega) h2]
  omega

/-- Coq `Digits.Zdigit_not_0`: the leading digit of
    `beta^e ≤ |n| < beta^(e+1)` is nonzero. -/
theorem Zdigit_not_0 (beta : Radix) (e n : Int) (he : 0 ≤ e)
    (hn : Zpower beta.val e ≤ |n| ∧ |n| < Zpower beta.val (e + 1)) :
    Zdigit beta n e ≠ 0 := by
  rcases le_or_gt 0 n with h | h
  · exact Zdigit_not_0_pos beta e n he (by rwa [abs_of_nonneg h] at hn)
  · have hpos := Zdigit_not_0_pos beta e (-n) he (by rwa [abs_of_neg h] at hn)
    intro H
    apply hpos
    rw [Zdigit_opp, H, neg_zero]

/-- Coq `Digits.Zdigit_mul_pow`: `Zdigit (n * beta^k') k = Zdigit n (k - k')`
    for `0 ≤ k'`. -/
theorem Zdigit_mul_pow (beta : Radix) (n k k' : Int) (hk' : 0 ≤ k') :
    Zdigit beta (n * Zpower beta.val k') k = Zdigit beta n (k - k') := by
  rcases lt_or_ge k 0 with hk | hk
  · rw [Zdigit_lt beta _ k hk, Zdigit_lt beta n (k - k') (by omega)]
  rcases le_or_gt k' k with h | h
  · -- k' ≤ k: cancel the common factor beta^k'
    unfold Zdigit
    congr 1
    have hsplit : Zpower beta.val k = Zpower beta.val k' * Zpower beta.val (k - k') := by
      rw [← Zpower_plus beta.val k' (k - k') hk' (by omega)]
      congr 1
      ring
    rw [hsplit, mul_comm n (Zpower beta.val k'),
      Int.mul_tdiv_mul_of_pos _ _ (Zpower_gt_0 beta k' hk')]
  · -- k < k': the quotient keeps a factor beta, so the remainder is 0
    rw [Zdigit_lt beta n (k - k') (by omega)]
    unfold Zdigit
    have hsplit : Zpower beta.val k' = Zpower beta.val k * Zpower beta.val (k' - k) := by
      rw [← Zpower_plus beta.val k (k' - k) hk (by omega)]
      congr 1
      ring
    rw [hsplit, show n * (Zpower beta.val k * Zpower beta.val (k' - k))
        = Zpower beta.val k * (n * Zpower beta.val (k' - k)) by ring,
      Int.mul_tdiv_cancel_left _ (ne_of_gt (Zpower_gt_0 beta k hk))]
    have hsplit2 : Zpower beta.val (k' - k) = beta.val * Zpower beta.val (k' - k - 1) := by
      have hp := Zpower_plus beta.val 1 (k' - k - 1) zero_le_one (by omega)
      rw [show (1 : Int) + (k' - k - 1) = k' - k by ring] at hp
      rw [hp, Zpower_1]
    rw [hsplit2, show n * (beta.val * Zpower beta.val (k' - k - 1))
        = n * Zpower beta.val (k' - k - 1) * beta.val by ring,
      Int.mul_tmod_left]

/-- Coq `Digits.Zdigit_div_pow`: `Zdigit (Z.quot n (beta^k')) k = Zdigit n (k + k')`
    for `0 ≤ k`, `0 ≤ k'`. -/
theorem Zdigit_div_pow (beta : Radix) (n k k' : Int) (hk : 0 ≤ k) (hk' : 0 ≤ k') :
    Zdigit beta (n.tdiv (Zpower beta.val k')) k = Zdigit beta n (k + k') := by
  unfold Zdigit
  rw [Zquot_Zquot n _ _ (Zpower_ge_0 beta k'),
    mul_comm (Zpower beta.val k') (Zpower beta.val k),
    ← Zpower_plus beta.val k k' hk hk']

/-- Coq `Digits.Zdigit_mod_pow`: `Zdigit (Z.rem n (beta^k')) k = Zdigit n k`
    for `k < k'`. -/
theorem Zdigit_mod_pow (beta : Radix) (n k k' : Int) (h : k < k') :
    Zdigit beta (n.tmod (Zpower beta.val k')) k = Zdigit beta n k := by
  rcases lt_or_ge k 0 with hk | hk
  · rw [Zdigit_lt beta _ k hk, Zdigit_lt beta n k hk]
  · unfold Zdigit
    have hsplit : Zpower beta.val k' = Zpower beta.val k * Zpower beta.val (k' - k) := by
      rw [← Zpower_plus beta.val k (k' - k) hk (by omega)]
      congr 1
      ring
    rw [hsplit, ZOdiv_mod_mult n _ _ (Zpower_ge_0 beta k) (Zpower_ge_0 beta (k' - k))]
    apply Int.tmod_tmod_of_dvd
    rw [Zpower_of_nonneg _ (by omega : (0:Int) ≤ k' - k)]
    exact dvd_pow_self beta.val (by omega)

/-- Coq `Digits.Zdigit_mod_pow_out`: digits of `Z.rem n (beta^k')` vanish from
    rank `k'` on. -/
theorem Zdigit_mod_pow_out (beta : Radix) (n k k' : Int) (h : 0 ≤ k' ∧ k' ≤ k) :
    Zdigit beta (n.tmod (Zpower beta.val k')) k = 0 := by
  unfold Zdigit
  have hp : 0 < Zpower beta.val k' := Zpower_gt_0 beta k' h.1
  have habs : |n.tmod (Zpower beta.val k')| < Zpower beta.val k' := by
    have h1 := Int.natAbs_tmod n (Zpower beta.val k')
    have h2 : n.natAbs % (Zpower beta.val k').natAbs < (Zpower beta.val k').natAbs :=
      Nat.mod_lt _ (by omega)
    rw [abs_eq_natAbs']
    omega
  rw [ZOdiv_small_abs _ _ (lt_of_lt_of_le habs (Zpower_le beta k' k h.2)), Int.zero_tmod]

/-! ## Reconstruction from digits — Coq `Digits.v`, `Zsum_digit` -/

/-- Coq `Digits.Zsum_digit`: the first `k` radix digits, weighted by their
    powers of `beta`.  The Coq `%Z` annotation in the source is a type
    annotation, not an additional remainder operation. -/
def Zsum_digit (beta : Radix) (f : Int → Int) : Nat → Int
  | 0 => 0
  | k + 1 => Zsum_digit beta f k + f (k : Int) * Zpower beta.val (k : Int)

/-- Coq `Digits.Zsum_digit_digit`: summing the first `k` digits reconstructs
    the remainder modulo `beta^k`. -/
theorem Zsum_digit_digit (beta : Radix) (n : Int) (k : Nat) :
    Zsum_digit beta (Zdigit beta n) k = n.tmod (Zpower beta.val (k : Int)) := by
  induction k with
  | zero =>
      simp [Zsum_digit, Zpower_of_nonneg]
  | succ k ih =>
      have hk : (0 : Int) ≤ k := by omega
      have hp : 0 ≤ Zpower beta.val (k : Int) := Zpower_ge_0 beta (k : Int)
      have hb : 0 ≤ beta.val := le_trans (by norm_num) beta.prop
      have hstep : Zpower beta.val (k + 1 : Nat) =
          Zpower beta.val (k : Int) * beta.val := by
        rw [show (k + 1 : Nat) = k + 1 by rfl]
        rw [show ((k + 1 : Nat) : Int) = (k : Int) + 1 by omega,
          Zpower_plus beta.val (k : Int) 1 hk zero_le_one, Zpower_1]
      have hdiv : (n.tdiv (Zpower beta.val (k : Int))).tmod beta.val =
          (n.tmod (Zpower beta.val (k : Int) * beta.val)).tdiv
            (Zpower beta.val (k : Int)) := by
        symm
        exact ZOdiv_mod_mult n (Zpower beta.val (k : Int)) beta.val hp
          hb
      have hrem : (n.tmod (Zpower beta.val (k : Int) * beta.val)).tmod
          (Zpower beta.val (k : Int)) = n.tmod (Zpower beta.val (k : Int)) := by
        rw [show Zpower beta.val (k : Int) * beta.val =
            beta.val * Zpower beta.val (k : Int) by ring]
        exact ZOmod_mod_mult n beta.val (Zpower beta.val (k : Int))
      simp only [Zsum_digit, ih, hstep, Zdigit]
      rw [hdiv, ← hrem]
      exact Int.tmod_add_tdiv_mul (n.tmod
        (Zpower beta.val (k : Int) * beta.val)) (Zpower beta.val (k : Int))

/-- Coq `Digits.Zdigit_ext`: nonnegative-rank digits determine an integer. -/
theorem Zdigit_ext (beta : Radix) (n1 n2 : Int)
    (h : ∀ k : Int, 0 ≤ k → Zdigit beta n1 k = Zdigit beta n2 k) :
    n1 = n2 := by
  let e : Int := max |n1| |n2|
  have he1 : |n1| ≤ e := le_max_left _ _
  have he2 : |n2| ≤ e := le_max_right _ _
  have he : 0 ≤ e := le_trans (abs_nonneg n1) he1
  have hpow1 : |n1| < Zpower beta.val e := by
    exact lt_of_le_of_lt he1 (Zpower_gt_id beta e)
  have hpow2 : |n2| < Zpower beta.val e := by
    exact lt_of_le_of_lt he2 (Zpower_gt_id beta e)
  have hrem1 : n1.tmod (Zpower beta.val e) = n1 := by
    exact ZOmod_small_abs n1 _ hpow1
  have hrem2 : n2.tmod (Zpower beta.val e) = n2 := by
    exact ZOmod_small_abs n2 _ hpow2
  have hk : ∀ k : Nat, Zsum_digit beta (Zdigit beta n1) k =
      Zsum_digit beta (Zdigit beta n2) k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
        simp only [Zsum_digit, ih]
        rw [h (k : Int) (by omega)]
  have hs1 := Zsum_digit_digit beta n1 e.toNat
  have hs2 := Zsum_digit_digit beta n2 e.toNat
  have hecast : (e.toNat : Int) = e := by omega
  calc
    n1 = n1.tmod (Zpower beta.val e) := hrem1.symm
    _ = Zsum_digit beta (Zdigit beta n1) e.toNat := by
      simpa [hecast] using hs1.symm
    _ = Zsum_digit beta (Zdigit beta n2) e.toNat := hk e.toNat
    _ = n2.tmod (Zpower beta.val e) := by
      simpa [hecast] using hs2
    _ = n2 := hrem2

/-! ## Addition without digit overlap — Coq `Digits.v` -/

/-- Coq `Digits.ZOmod_plus_pow_digit`: when `u` and `v` have the same sign
    and no nonzero digits overlap below rank `n`, truncated remainder modulo
    `beta^n` distributes over their sum. -/
theorem ZOmod_plus_pow_digit (beta : Radix) (u v n : Int) (huv : 0 ≤ u * v)
    (hd : ∀ k : Int, 0 ≤ k ∧ k < n →
      Zdigit beta u k = 0 ∨ Zdigit beta v k = 0) :
    (u + v).tmod (Zpower beta.val n) =
      u.tmod (Zpower beta.val n) + v.tmod (Zpower beta.val n) := by
  rcases lt_or_ge n 0 with hn | hn
  · rw [Zpower_of_neg _ hn, Int.tmod_zero, Int.tmod_zero, Int.tmod_zero]
  have hbeta : 0 < beta.val := lt_of_lt_of_le (by norm_num) beta.prop
  have hdigit_abs_lt : ∀ a k : Int, |Zdigit beta a k| < beta.val := by
    intro a k
    unfold Zdigit
    have hmod := Int.natAbs_tmod (a.tdiv (Zpower beta.val k)) beta.val
    have hlt : (a.tdiv (Zpower beta.val k)).natAbs % beta.val.natAbs <
        beta.val.natAbs := Nat.mod_lt _ (by omega)
    rw [abs_eq_natAbs']
    omega
  have hsum : ∀ p : Nat, (p : Int) ≤ n →
      |Zsum_digit beta (Zdigit beta u) p +
          Zsum_digit beta (Zdigit beta v) p| <
        Zpower beta.val (p : Int) := by
    intro p
    induction p with
    | zero =>
        intro _
        simp [Zsum_digit, Zpower_of_nonneg]
    | succ p ih =>
        intro hpn
        have hp0 : (0 : Int) ≤ p := by omega
        have hppow : 0 ≤ Zpower beta.val (p : Int) := Zpower_ge_0 beta (p : Int)
        have hdisj := hd (p : Int) (by omega)
        have hdsum :
            |Zdigit beta u (p : Int) + Zdigit beta v (p : Int)| ≤ beta.val - 1 := by
          rcases hdisj with hu0 | hv0
          · rw [hu0, zero_add]
            have := hdigit_abs_lt v (p : Int)
            omega
          · rw [hv0, add_zero]
            have := hdigit_abs_lt u (p : Int)
            omega
        have hrearr :
            Zsum_digit beta (Zdigit beta u) (p + 1) +
                Zsum_digit beta (Zdigit beta v) (p + 1) =
              (Zsum_digit beta (Zdigit beta u) p +
                  Zsum_digit beta (Zdigit beta v) p) +
                (Zdigit beta u (p : Int) + Zdigit beta v (p : Int)) *
                  Zpower beta.val (p : Int) := by
          simp only [Zsum_digit]
          ring
        have hstep : Zpower beta.val ((p + 1 : Nat) : Int) =
            Zpower beta.val (p : Int) * beta.val := by
          rw [show ((p + 1 : Nat) : Int) = (p : Int) + 1 by omega,
            Zpower_plus beta.val (p : Int) 1 hp0 zero_le_one, Zpower_1]
        rw [hrearr]
        calc
          |(Zsum_digit beta (Zdigit beta u) p +
                Zsum_digit beta (Zdigit beta v) p) +
              (Zdigit beta u (p : Int) + Zdigit beta v (p : Int)) *
                Zpower beta.val (p : Int)| ≤
              |Zsum_digit beta (Zdigit beta u) p +
                Zsum_digit beta (Zdigit beta v) p| +
              |(Zdigit beta u (p : Int) + Zdigit beta v (p : Int)) *
                Zpower beta.val (p : Int)| := abs_add_le _ _
          _ = |Zsum_digit beta (Zdigit beta u) p +
                Zsum_digit beta (Zdigit beta v) p| +
              |Zdigit beta u (p : Int) + Zdigit beta v (p : Int)| *
                Zpower beta.val (p : Int) := by
                  rw [abs_mul, abs_of_nonneg hppow]
          _ < Zpower beta.val (p : Int) +
              (beta.val - 1) * Zpower beta.val (p : Int) :=
                add_lt_add_of_lt_of_le (ih (by omega))
                  (mul_le_mul_of_nonneg_right hdsum hppow)
          _ = Zpower beta.val ((p + 1 : Nat) : Int) := by
                rw [hstep]
                ring
  have hncast : (n.toNat : Int) = n := by omega
  have hrem :
      |u.tmod (Zpower beta.val n) + v.tmod (Zpower beta.val n)| <
        Zpower beta.val n := by
    have h := hsum n.toNat (by omega)
    rw [Zsum_digit_digit, Zsum_digit_digit, hncast] at h
    exact h
  have add_tmod_of_nonneg : ∀ a b : Int, 0 ≤ a → 0 ≤ b →
      |a.tmod (Zpower beta.val n) + b.tmod (Zpower beta.val n)| <
          Zpower beta.val n →
      (a + b).tmod (Zpower beta.val n) =
        a.tmod (Zpower beta.val n) + b.tmod (Zpower beta.val n) := by
    intro a b ha hb hab
    have hta := Int.tmod_eq_emod_of_nonneg ha (b := Zpower beta.val n)
    have htb := Int.tmod_eq_emod_of_nonneg hb (b := Zpower beta.val n)
    have hab0 : 0 ≤ a.tmod (Zpower beta.val n) + b.tmod (Zpower beta.val n) :=
      add_nonneg (Int.tmod_nonneg _ ha) (Int.tmod_nonneg _ hb)
    rw [abs_of_nonneg hab0] at hab
    calc
      (a + b).tmod (Zpower beta.val n) = (a + b) % Zpower beta.val n :=
        Int.tmod_eq_emod_of_nonneg (add_nonneg ha hb)
      _ = (a % Zpower beta.val n + b % Zpower beta.val n) %
          Zpower beta.val n := Int.add_emod a b _
      _ = a % Zpower beta.val n + b % Zpower beta.val n := by
        rw [Int.emod_eq_of_lt (by simpa [← hta, ← htb] using hab0)
          (by simpa [← hta, ← htb] using hab)]
      _ = a.tmod (Zpower beta.val n) + b.tmod (Zpower beta.val n) := by
        rw [hta, htb]
  rcases lt_or_ge u 0 with hu | hu
  · have hv : v ≤ 0 := by
      by_contra hv
      exact (not_lt_of_ge huv) (mul_neg_of_neg_of_pos hu (lt_of_not_ge hv))
    have hneg :
        |(-u).tmod (Zpower beta.val n) + (-v).tmod (Zpower beta.val n)| <
          Zpower beta.val n := by
      rw [Int.neg_tmod, Int.neg_tmod, ← neg_add, abs_neg]
      exact hrem
    have h := add_tmod_of_nonneg (-u) (-v) (by omega) (by omega) hneg
    rw [show -u + -v = -(u + v) by ring,
      Int.neg_tmod, Int.neg_tmod, Int.neg_tmod] at h
    omega
  · rcases eq_or_lt_of_le hu with rfl | hu
    · simp
    · have hv : 0 ≤ v := by
        by_contra hv
        exact (not_lt_of_ge huv) (mul_neg_of_pos_of_neg hu (lt_of_not_ge hv))
      exact add_tmod_of_nonneg u v hu.le hv hrem

/-- Coq `Digits.ZOdiv_plus_pow_digit`: under the same no-overlap hypotheses,
    truncated quotient by `beta^n` distributes over addition. -/
theorem ZOdiv_plus_pow_digit (beta : Radix) (u v n : Int) (huv : 0 ≤ u * v)
    (hd : ∀ k : Int, 0 ≤ k ∧ k < n →
      Zdigit beta u k = 0 ∨ Zdigit beta v k = 0) :
    (u + v).tdiv (Zpower beta.val n) =
      u.tdiv (Zpower beta.val n) + v.tdiv (Zpower beta.val n) := by
  rcases lt_or_ge n 0 with hn | hn
  · simp [Zpower_of_neg _ hn]
  have hp : 0 < Zpower beta.val n := Zpower_gt_0 beta n hn
  have hmod := ZOmod_plus_pow_digit beta u v n huv hd
  apply Int.eq_of_mul_eq_mul_right hp.ne'
  calc
    (u + v).tdiv (Zpower beta.val n) * Zpower beta.val n =
        (u + v) - (u + v).tmod (Zpower beta.val n) :=
      Int.tdiv_mul_self _ _
    _ = (u - u.tmod (Zpower beta.val n)) +
        (v - v.tmod (Zpower beta.val n)) := by rw [hmod]; ring
    _ = u.tdiv (Zpower beta.val n) * Zpower beta.val n +
        v.tdiv (Zpower beta.val n) * Zpower beta.val n := by
      rw [Int.tdiv_mul_self, Int.tdiv_mul_self]
    _ = (u.tdiv (Zpower beta.val n) + v.tdiv (Zpower beta.val n)) *
        Zpower beta.val n := by ring

/-- Coq `Digits.Zdigit_plus`: same-sign integers whose nonnegative-rank
    nonzero digits never overlap add digitwise, without carries. -/
theorem Zdigit_plus (beta : Radix) (u v : Int) (huv : 0 ≤ u * v)
    (hd : ∀ k : Int, 0 ≤ k →
      Zdigit beta u k = 0 ∨ Zdigit beta v k = 0) (k : Int) :
    Zdigit beta (u + v) k = Zdigit beta u k + Zdigit beta v k := by
  rcases lt_or_ge k 0 with hk | hk
  · rw [Zdigit_lt beta _ k hk, Zdigit_lt beta u k hk,
      Zdigit_lt beta v k hk, zero_add]
  unfold Zdigit
  rw [ZOdiv_plus_pow_digit beta u v k huv (by
    intro j hj
    exact hd j hj.1)]
  let p := Zpower beta.val k
  have hp0 : 0 ≤ p := Zpower_ge_0 beta k
  have hqsign : 0 ≤ (u.tdiv p) * (v.tdiv p) := by
    rcases lt_or_ge u 0 with hu | hu
    · have hv : v ≤ 0 := by
        by_contra hv
        exact (not_lt_of_ge huv) (mul_neg_of_neg_of_pos hu (lt_of_not_ge hv))
      have hqu : u.tdiv p ≤ 0 := by
        have h := Int.tdiv_nonneg (a := -u) (b := p) (by omega) hp0
        rw [Int.neg_tdiv] at h
        omega
      have hqv : v.tdiv p ≤ 0 := by
        have h := Int.tdiv_nonneg (a := -v) (b := p) (by omega) hp0
        rw [Int.neg_tdiv] at h
        omega
      exact mul_nonneg_of_nonpos_of_nonpos hqu hqv
    · rcases eq_or_lt_of_le hu with rfl | hu
      · simp
      · have hv : 0 ≤ v := by
          by_contra hv
          exact (not_lt_of_ge huv) (mul_neg_of_pos_of_neg hu (lt_of_not_ge hv))
        exact mul_nonneg (Int.tdiv_nonneg hu.le hp0) (Int.tdiv_nonneg hv hp0)
  have hqdigits : ∀ j : Int, 0 ≤ j ∧ j < 1 →
      Zdigit beta (u.tdiv p) j = 0 ∨ Zdigit beta (v.tdiv p) j = 0 := by
    intro j hj
    dsimp [p]
    rw [Zdigit_div_pow beta u j k hj.1 hk,
      Zdigit_div_pow beta v j k hj.1 hk]
    exact hd (j + k) (by omega)
  simpa only [Zpower_1] using
    ZOmod_plus_pow_digit beta (u.tdiv p) (v.tdiv p) 1 hqsign hqdigits

/-! ## Shifts — Coq `Digits.v` `Zscale` -/

/-- Coq `Digits.Zscale`: shift `n` by `k` digits (left for `k ≥ 0`, right
    with truncation otherwise). -/
def Zscale (beta : Radix) (n k : Int) : Int :=
  if 0 ≤ k then n * Zpower beta.val k else n.tdiv (Zpower beta.val (-k))

/-- Coq `Digits.Zdigit_scale`: `Zdigit (Zscale n k) k' = Zdigit n (k' - k)`
    for `0 ≤ k'`. -/
theorem Zdigit_scale (beta : Radix) (n k k' : Int) (hk' : 0 ≤ k') :
    Zdigit beta (Zscale beta n k) k' = Zdigit beta n (k' - k) := by
  unfold Zscale
  split
  · next hk => exact Zdigit_mul_pow beta n k' k hk
  · next hk =>
    rw [Zdigit_div_pow beta n k' (-k) hk' (by omega), sub_eq_add_neg]

/-- Coq `Digits.Zscale_0`: `Zscale 0 k = 0`. -/
theorem Zscale_0 (beta : Radix) (k : Int) : Zscale beta 0 k = 0 := by
  unfold Zscale
  split
  · rw [zero_mul]
  · rw [Int.zero_tdiv]

/-- Helper (not in Coq): `Zscale` is odd in `n`. -/
theorem Zscale_opp (beta : Radix) (n k : Int) :
    Zscale beta (-n) k = -Zscale beta n k := by
  unfold Zscale
  split
  · rw [neg_mul]
  · rw [Int.neg_tdiv]

/-- Helper (not in Coq): `Zscale` preserves nonnegativity of `n`. -/
theorem Zscale_nonneg (beta : Radix) (n k : Int) (hn : 0 ≤ n) :
    0 ≤ Zscale beta n k := by
  unfold Zscale
  split
  · exact mul_nonneg hn (Zpower_ge_0 beta k)
  · exact Int.tdiv_nonneg hn (Zpower_ge_0 beta (-k))

/-- Coq `Digits.Zsame_sign_scale`: `0 ≤ n * Zscale n k`. -/
theorem Zsame_sign_scale (beta : Radix) (n k : Int) : 0 ≤ n * Zscale beta n k := by
  rcases le_or_gt 0 n with hn | hn
  · exact mul_nonneg hn (Zscale_nonneg beta n k hn)
  · have h1 : 0 ≤ -Zscale beta n k := by
      rw [← Zscale_opp]
      exact Zscale_nonneg beta (-n) k (by omega)
    have h2 := mul_nonneg (neg_nonneg.mpr hn.le) h1
    rwa [neg_mul_neg] at h2

/-- Coq `Digits.Zscale_mul_pow`: `Zscale (n * beta^k) k' = Zscale n (k + k')`
    for `0 ≤ k`. -/
theorem Zscale_mul_pow (beta : Radix) (n k k' : Int) (hk : 0 ≤ k) :
    Zscale beta (n * Zpower beta.val k) k' = Zscale beta n (k + k') := by
  unfold Zscale
  rcases le_or_gt 0 k' with hk' | hk'
  · rw [if_pos hk', if_pos (by omega : 0 ≤ k + k'), mul_assoc,
      ← Zpower_plus beta.val k k' hk hk']
  · rw [if_neg (by omega)]
    rcases le_or_gt 0 (k + k') with hkk | hkk
    · rw [if_pos hkk]
      have hsplit : Zpower beta.val k
          = Zpower beta.val (k + k') * Zpower beta.val (-k') := by
        rw [← Zpower_plus beta.val (k + k') (-k') hkk (by omega)]
        congr 1
        ring
      rw [hsplit, ← mul_assoc,
        Int.mul_tdiv_cancel _ (ne_of_gt (Zpower_gt_0 beta (-k') (by omega)))]
    · rw [if_neg (by omega)]
      have hsplit : Zpower beta.val (-k')
          = Zpower beta.val k * Zpower beta.val (-(k + k')) := by
        rw [← Zpower_plus beta.val k (-(k + k')) hk (by omega)]
        congr 1
        ring
      rw [hsplit, mul_comm n (Zpower beta.val k),
        Int.mul_tdiv_mul_of_pos _ _ (Zpower_gt_0 beta k hk)]

/-- Coq `Digits.Zscale_scale`: `Zscale (Zscale n k) k' = Zscale n (k + k')`
    for `0 ≤ k`. -/
theorem Zscale_scale (beta : Radix) (n k k' : Int) (hk : 0 ≤ k) :
    Zscale beta (Zscale beta n k) k' = Zscale beta n (k + k') := by
  rw [show Zscale beta n k = n * Zpower beta.val k from if_pos hk,
    Zscale_mul_pow beta n k k' hk]

/-! ## Slices — Coq `Digits.v` `Zslice` -/

/-- Coq `Digits.Zslice`: the `k2` digits of `n` starting at rank `k1`, as an
    integer (`Z.rem (Zscale n (-k1)) (beta^k2)`; `0` for `k2 < 0`). -/
def Zslice (beta : Radix) (n k1 k2 : Int) : Int :=
  if 0 ≤ k2 then (Zscale beta n (-k1)).tmod (Zpower beta.val k2) else 0

/-- Helper (not in Coq): for `0 ≤ j`, `Zscale n (-j)` is the truncated
    quotient by `beta^j` (also at `j = 0`, where both are `n`). -/
theorem Zscale_neg (beta : Radix) (n j : Int) (hj : 0 ≤ j) :
    Zscale beta n (-j) = n.tdiv (Zpower beta.val j) := by
  unfold Zscale
  rcases eq_or_lt_of_le hj with h0 | hpos
  · have h1 : Zpower beta.val 0 = 1 := by
      rw [Zpower_of_nonneg _ le_rfl]
      simp
    rw [← h0, neg_zero, if_pos le_rfl, h1, mul_one, Int.tdiv_one]
  · rw [if_neg (by omega), neg_neg]

/-- Coq `Digits.Zdigit_slice`: `Zdigit (Zslice n k1 k2) k = Zdigit n (k1 + k)`
    for `0 ≤ k < k2`. -/
theorem Zdigit_slice (beta : Radix) (n k1 k2 k : Int) (hk : 0 ≤ k ∧ k < k2) :
    Zdigit beta (Zslice beta n k1 k2) k = Zdigit beta n (k1 + k) := by
  unfold Zslice
  rw [if_pos (by omega : 0 ≤ k2), Zdigit_mod_pow beta _ k k2 hk.2,
    Zdigit_scale beta n (-k1) k hk.1, sub_neg_eq_add, add_comm k k1]

/-- Coq `Digits.Zdigit_slice_out`: digits of `Zslice n k1 k2` vanish from rank
    `k2` on. -/
theorem Zdigit_slice_out (beta : Radix) (n k1 k2 k : Int) (hk : k2 ≤ k) :
    Zdigit beta (Zslice beta n k1 k2) k = 0 := by
  unfold Zslice
  split
  · next hk2 => exact Zdigit_mod_pow_out beta _ k k2 ⟨hk2, hk⟩
  · exact Zdigit_0 beta k

/-- Coq `Digits.Zslice_0`: `Zslice 0 k k' = 0`. -/
theorem Zslice_0 (beta : Radix) (k k' : Int) : Zslice beta 0 k k' = 0 := by
  unfold Zslice
  split
  · rw [Zscale_0, Int.zero_tmod]
  · rfl

/-- Coq `Digits.Zsame_sign_slice`: `0 ≤ n * Zslice n k k'`. -/
theorem Zsame_sign_slice (beta : Radix) (n k k' : Int) :
    0 ≤ n * Zslice beta n k k' := by
  unfold Zslice
  split
  · rcases le_or_gt 0 n with hn | hn
    · exact mul_nonneg hn (Int.tmod_nonneg _ (Zscale_nonneg beta n (-k) hn))
    · have h1 : 0 ≤ -(Zscale beta n (-k)).tmod (Zpower beta.val k') := by
        rw [← Int.neg_tmod, ← Zscale_opp]
        exact Int.tmod_nonneg _ (Zscale_nonneg beta (-n) (-k) (by omega))
      have h2 := mul_nonneg (neg_nonneg.mpr hn.le) h1
      rwa [neg_mul_neg] at h2
  · rw [mul_zero]

/-- Coq `Digits.Zslice_slice`: taking a slice of a slice starts at the sum of
    the two offsets and is bounded by both remaining lengths. -/
theorem Zslice_slice (beta : Radix) (n k1 k2 k1' k2' : Int)
    (hk1' : 0 ≤ k1' ∧ k1' ≤ k2) :
    Zslice beta (Zslice beta n k1 k2) k1' k2' =
      Zslice beta n (k1 + k1') (min (k2 - k1') k2') := by
  rcases le_or_gt 0 k2' with hk2' | hk2'
  · apply Zdigit_ext
    intro k hk
    rcases le_or_gt (min (k2 - k1') k2') k with hk' | hk'
    · rw [Zdigit_slice_out beta n (k1 + k1') (min (k2 - k1') k2') k hk']
      rcases le_or_gt k2' k with hk'' | hk''
      · exact Zdigit_slice_out beta (Zslice beta n k1 k2) k1' k2' k hk''
      · rw [Zdigit_slice beta (Zslice beta n k1 k2) k1' k2' k ⟨hk, hk''⟩]
        apply Zdigit_slice_out
        omega
    · rw [Zdigit_slice beta (Zslice beta n k1 k2) k1' k2' k
          ⟨hk, lt_of_lt_of_le hk' (min_le_right _ _)⟩,
        Zdigit_slice beta n (k1 + k1') (min (k2 - k1') k2') k ⟨hk, hk'⟩,
        Zdigit_slice beta n k1 k2 (k1' + k) (by omega)]
      congr 1
      ring
  · have hmin : min (k2 - k1') k2' < 0 := lt_of_le_of_lt (min_le_right _ _) hk2'
    simp [Zslice, show ¬0 ≤ k2' by omega, show ¬0 ≤ min (k2 - k1') k2' by omega]

/-- Coq `Digits.Zslice_mul_pow`: `Zslice (n * beta^k) k1 k2 = Zslice n (k1 - k) k2`
    for `0 ≤ k`. -/
theorem Zslice_mul_pow (beta : Radix) (n k k1 k2 : Int) (hk : 0 ≤ k) :
    Zslice beta (n * Zpower beta.val k) k1 k2 = Zslice beta n (k1 - k) k2 := by
  unfold Zslice
  split
  · rw [Zscale_mul_pow beta n k (-k1) hk, show k + -k1 = -(k1 - k) by ring]
  · rfl

/-- Coq `Digits.Zslice_div_pow`: `Zslice (Z.quot n (beta^k)) k1 k2 = Zslice n (k1 + k) k2`
    for `0 ≤ k`, `0 ≤ k1`. -/
theorem Zslice_div_pow (beta : Radix) (n k k1 k2 : Int) (hk : 0 ≤ k) (hk1 : 0 ≤ k1) :
    Zslice beta (n.tdiv (Zpower beta.val k)) k1 k2 = Zslice beta n (k1 + k) k2 := by
  unfold Zslice
  split
  · congr 1
    rw [Zscale_neg beta _ k1 hk1, Zscale_neg beta n (k1 + k) (by omega),
      Zquot_Zquot n _ _ (Zpower_ge_0 beta k),
      ← Zpower_plus beta.val k k1 hk hk1, add_comm k k1]
  · rfl

/-- Coq `Digits.Zslice_scale`: `Zslice (Zscale n k) k1 k2 = Zslice n (k1 - k) k2`
    for `0 ≤ k1`. -/
theorem Zslice_scale (beta : Radix) (n k k1 k2 : Int) (hk1 : 0 ≤ k1) :
    Zslice beta (Zscale beta n k) k1 k2 = Zslice beta n (k1 - k) k2 := by
  by_cases hk : 0 ≤ k
  · rw [show Zscale beta n k = n * Zpower beta.val k from if_pos hk,
      Zslice_mul_pow beta n k k1 k2 hk]
  · rw [show Zscale beta n k = n.tdiv (Zpower beta.val (-k)) from if_neg hk,
      Zslice_div_pow beta n (-k) k1 k2 (by omega) hk1, sub_eq_add_neg]

/-- Coq `Digits.Zslice_div_pow_scale`: slicing a quotient by `beta^k` is the
    same as right-shifting the corresponding longer slice. -/
theorem Zslice_div_pow_scale (beta : Radix) (n k k1 k2 : Int) (hk : 0 ≤ k) :
    Zslice beta (n.tdiv (Zpower beta.val k)) k1 k2 =
      Zscale beta (Zslice beta n k (k1 + k2)) (-k1) := by
  apply Zdigit_ext
  intro k' hk'
  rw [Zdigit_scale beta (Zslice beta n k (k1 + k2)) (-k1) k' hk',
    show k' - -k1 = k1 + k' by ring]
  rcases le_or_gt k2 k' with hk2 | hk2
  · rw [Zdigit_slice_out beta (n.tdiv (Zpower beta.val k)) k1 k2 k' hk2,
      Zdigit_slice_out beta n k (k1 + k2) (k1 + k') (by omega)]
  · rw [Zdigit_slice beta (n.tdiv (Zpower beta.val k)) k1 k2 k' ⟨hk', hk2⟩]
    rcases le_or_gt 0 (k1 + k') with hk1' | hk1'
    · rw [Zdigit_slice beta n k (k1 + k2) (k1 + k') ⟨hk1', by omega⟩,
        Zdigit_div_pow beta n (k1 + k') k hk1' hk]
      congr 1
      ring
    · rw [Zdigit_lt beta _ (k1 + k') hk1', Zdigit_lt beta _ (k1 + k') hk1']

/-- Coq `Digits.Zplus_slice`: two adjacent slices recombine after shifting the
    upper slice back to its original rank. -/
theorem Zplus_slice (beta : Radix) (n k l1 l2 : Int) (hl1 : 0 ≤ l1) (hl2 : 0 ≤ l2) :
    Zslice beta n k l1 + Zscale beta (Zslice beta n (k + l1) l2) l1 =
      Zslice beta n k (l1 + l2) := by
  have hsign :
      0 ≤ Zslice beta n k l1 * Zscale beta (Zslice beta n (k + l1) l2) l1 := by
    rw [show Zscale beta (Zslice beta n (k + l1) l2) l1 =
        Zslice beta n (k + l1) l2 * Zpower beta.val l1 from if_pos hl1,
      ← mul_assoc]
    rcases lt_trichotomy n 0 with hn | hn | hn
    · have hu : Zslice beta n k l1 ≤ 0 := by
        apply le_of_not_gt
        intro hu
        exact (not_lt_of_ge (Zsame_sign_slice beta n k l1))
          (mul_neg_of_neg_of_pos hn hu)
      have hv : Zslice beta n (k + l1) l2 ≤ 0 := by
        apply le_of_not_gt
        intro hv
        exact (not_lt_of_ge (Zsame_sign_slice beta n (k + l1) l2))
          (mul_neg_of_neg_of_pos hn hv)
      exact mul_nonneg (mul_nonneg_of_nonpos_of_nonpos hu hv) (Zpower_ge_0 beta l1)
    · subst n
      simp [Zslice_0]
    · have hu : 0 ≤ Zslice beta n k l1 := by
        apply le_of_not_gt
        intro hu
        exact (not_lt_of_ge (Zsame_sign_slice beta n k l1))
          (mul_neg_of_pos_of_neg hn hu)
      have hv : 0 ≤ Zslice beta n (k + l1) l2 := by
        apply le_of_not_gt
        intro hv
        exact (not_lt_of_ge (Zsame_sign_slice beta n (k + l1) l2))
          (mul_neg_of_pos_of_neg hn hv)
      exact mul_nonneg (mul_nonneg hu hv) (Zpower_ge_0 beta l1)
  have hdisjoint : ∀ j : Int, 0 ≤ j →
      Zdigit beta (Zslice beta n k l1) j = 0 ∨
        Zdigit beta (Zscale beta (Zslice beta n (k + l1) l2) l1) j = 0 := by
    intro j hj
    rw [Zdigit_scale beta (Zslice beta n (k + l1) l2) l1 j hj]
    rcases le_or_gt l1 j with hj1 | hj1
    · left
      exact Zdigit_slice_out beta n k l1 j hj1
    · right
      exact Zdigit_lt beta _ (j - l1) (by omega)
  apply Zdigit_ext
  intro j hj
  rw [Zdigit_plus beta _ _ hsign hdisjoint j,
    Zdigit_scale beta (Zslice beta n (k + l1) l2) l1 j hj]
  rcases le_or_gt (l1 + l2) j with hj2 | hj2
  · rw [Zdigit_slice_out beta n k (l1 + l2) j hj2,
      Zdigit_slice_out beta n k l1 j (by omega),
      Zdigit_slice_out beta n (k + l1) l2 (j - l1) (by omega), zero_add]
  · rw [Zdigit_slice beta n k (l1 + l2) j ⟨hj, hj2⟩]
    rcases le_or_gt l1 j with hj1 | hj1
    · rw [Zdigit_slice_out beta n k l1 j hj1,
        Zdigit_slice beta n (k + l1) l2 (j - l1) ⟨by omega, by omega⟩, zero_add]
      congr 1
      ring
    · rw [Zdigit_slice beta n k l1 j ⟨hj, hj1⟩,
        Zdigit_lt beta _ (j - l1) (by omega), add_zero]

/-! ## Number of digits — Coq `Digits.v` `Zdigits` -/

/-- Coq `Digits.Zdigits`: number of radix-`beta` digits of `|n|`; `0` for `0`.
    Deviation: Coq uses the fuel-based `Zdigits_aux` recursion; we define the
    value directly via Mathlib's `Nat.log` (cf. `mag` in Raux.lean).  Coq's
    characterization is recovered exactly by `Zdigits_correct` and pinned
    unique by `Zdigits_unique`, so all downstream statements are unchanged. -/
def Zdigits (beta : Radix) (n : Int) : Int :=
  if n = 0 then 0 else (Nat.log beta.val.toNat n.natAbs : Int) + 1

/-- Helper (Coq: first case of the `Zdigits` match): `Zdigits 0 = 0`. -/
theorem Zdigits_0 (beta : Radix) : Zdigits beta 0 = 0 := by
  unfold Zdigits
  rw [if_pos rfl]

/-- Coq `Digits.Zdigits_correct`:
    `beta^(Zdigits n - 1) ≤ |n| < beta^(Zdigits n)` (also at `n = 0`, where
    the left power is `beta^(-1) = 0` in Coq's `Zpower` convention). -/
theorem Zdigits_correct (beta : Radix) (n : Int) :
    Zpower beta.val (Zdigits beta n - 1) ≤ |n| ∧ |n| < Zpower beta.val (Zdigits beta n) := by
  by_cases hn : n = 0
  · subst hn
    rw [Zdigits_0]
    constructor
    · rw [Zpower_of_neg _ (by norm_num : (0:Int) - 1 < 0)]
      simp
    · rw [Zpower_of_nonneg _ le_rfl]
      simp
  · have hb := beta.prop
    have hb1 : 1 < beta.val.toNat := by omega
    have hna : n.natAbs ≠ 0 := by omega
    have low := Nat.pow_log_le_self beta.val.toNat hna
    have high := Nat.lt_pow_succ_log_self hb1 n.natAbs
    unfold Zdigits
    rw [if_neg hn]
    set L := Nat.log beta.val.toNat n.natAbs with hL
    have hcast : beta.val = (beta.val.toNat : Int) := by omega
    constructor
    · rw [Zpower_of_nonneg _ (by omega : (0:Int) ≤ (L : Int) + 1 - 1),
        show ((L : Int) + 1 - 1).toNat = L by omega, abs_eq_natAbs', hcast]
      exact_mod_cast low
    · rw [Zpower_of_nonneg _ (by omega : (0:Int) ≤ (L : Int) + 1),
        show ((L : Int) + 1).toNat = L + 1 by omega, abs_eq_natAbs', hcast]
      exact_mod_cast high

/-- Coq `Digits.Zdigits_unique`: the digit count is characterized by the
    power sandwich. -/
theorem Zdigits_unique (beta : Radix) (n d : Int)
    (h : Zpower beta.val (d - 1) ≤ |n| ∧ |n| < Zpower beta.val d) :
    Zdigits beta n = d := by
  have hc := Zdigits_correct beta n
  have h1 : Zdigits beta n ≤ d := Zpower_lt_Zpower beta _ _ (lt_of_le_of_lt hc.1 h.2)
  have h2 : d ≤ Zdigits beta n := Zpower_lt_Zpower beta _ _ (lt_of_le_of_lt h.1 hc.2)
  omega

/-- Helper (not in Coq, instance of `Zdigits_unique`): `Zdigits 1 = 1`. -/
theorem Zdigits_1 (beta : Radix) : Zdigits beta 1 = 1 := by
  apply Zdigits_unique
  constructor
  · rw [show (1:Int) - 1 = 0 by ring, Zpower_of_nonneg _ le_rfl]
    simp
  · rw [Zpower_1, abs_one]
    exact lt_of_lt_of_le one_lt_two beta.prop

/-- Coq `Digits.Zdigits_opp`: `Zdigits (-n) = Zdigits n`. -/
theorem Zdigits_opp (beta : Radix) (n : Int) : Zdigits beta (-n) = Zdigits beta n := by
  unfold Zdigits
  rw [Int.natAbs_neg]
  simp only [neg_eq_zero]

/-- Coq `Digits.Zdigits_abs`: `Zdigits |n| = Zdigits n`. -/
theorem Zdigits_abs (beta : Radix) (n : Int) : Zdigits beta |n| = Zdigits beta n := by
  rcases le_or_gt 0 n with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg h, Zdigits_opp]

/-- Coq `Digits.Zdigits_cond_Zopp`: `Zdigits (cond_Zopp s n) = Zdigits n`. -/
theorem Zdigits_cond_Zopp (beta : Radix) (s : Bool) (n : Int) :
    Zdigits beta (cond_Zopp s n) = Zdigits beta n := by
  cases s
  · simp [cond_Zopp]
  · simp [cond_Zopp, Zdigits_opp]

/-- Coq `Digits.Zdigits_gt_0`: nonzero numbers have at least one digit. -/
theorem Zdigits_gt_0 (beta : Radix) (n : Int) (hn : n ≠ 0) : 0 < Zdigits beta n := by
  unfold Zdigits
  rw [if_neg hn]
  omega

/-- Coq `Digits.Zdigits_ge_0`. -/
theorem Zdigits_ge_0 (beta : Radix) (n : Int) : 0 ≤ Zdigits beta n := by
  unfold Zdigits
  split <;> omega

/-- Coq `Digits.Zdigit_out`: digits vanish from rank `Zdigits n` on. -/
theorem Zdigit_out (beta : Radix) (n k : Int) (hk : Zdigits beta n ≤ k) :
    Zdigit beta n k = 0 :=
  Zdigit_ge_Zpower beta (Zdigits beta n) n (Zdigits_correct beta n).2 k hk

/-- Coq `Digits.Zdigit_digits`: the leading digit of `n ≠ 0` is nonzero. -/
theorem Zdigit_digits (beta : Radix) (n : Int) (hn : n ≠ 0) :
    Zdigit beta n (Zdigits beta n - 1) ≠ 0 := by
  have hd := Zdigits_gt_0 beta n hn
  have hc := Zdigits_correct beta n
  apply Zdigit_not_0 beta _ n (by omega)
  constructor
  · exact hc.1
  · rw [show Zdigits beta n - 1 + 1 = Zdigits beta n by ring]
    exact hc.2

/-- Coq `Digits.Zdigits_le`: `Zdigits` is monotone on nonnegative arguments. -/
theorem Zdigits_le (beta : Radix) (x y : Int) (hx : 0 ≤ x) (hxy : x ≤ y) :
    Zdigits beta x ≤ Zdigits beta y := by
  have hcx := Zdigits_correct beta x
  have hcy := Zdigits_correct beta y
  apply Zpower_lt_Zpower beta
  calc Zpower beta.val (Zdigits beta x - 1) ≤ |x| := hcx.1
  _ ≤ |y| := by
      rw [abs_of_nonneg hx]
      exact le_trans hxy (le_abs_self y)
  _ < Zpower beta.val (Zdigits beta y) := hcy.2

/-- Coq `Digits.lt_Zdigits`: fewer digits than a nonnegative `y` means smaller. -/
theorem lt_Zdigits (beta : Radix) (x y : Int) (hy : 0 ≤ y)
    (h : Zdigits beta x < Zdigits beta y) : x < y := by
  by_contra hle
  exact absurd (Zdigits_le beta y x hy (by omega)) (by omega)

/-- Coq `Digits.Zpower_le_Zdigits`: `e < Zdigits x → beta^e ≤ |x|`. -/
theorem Zpower_le_Zdigits (beta : Radix) (e x : Int) (h : e < Zdigits beta x) :
    Zpower beta.val e ≤ |x| :=
  le_trans (Zpower_le beta e (Zdigits beta x - 1) (by omega)) (Zdigits_correct beta x).1

/-- Coq `Digits.Zdigits_le_Zpower`: `|x| < beta^e → Zdigits x ≤ e`. -/
theorem Zdigits_le_Zpower (beta : Radix) (e x : Int) (h : |x| < Zpower beta.val e) :
    Zdigits beta x ≤ e := by
  by_contra hlt
  exact absurd h (not_lt.mpr (Zpower_le_Zdigits beta e x (by omega)))

/-- Coq `Digits.Zpower_gt_Zdigits`: `Zdigits x ≤ e → |x| < beta^e`. -/
theorem Zpower_gt_Zdigits (beta : Radix) (e x : Int) (h : Zdigits beta x ≤ e) :
    |x| < Zpower beta.val e :=
  lt_of_lt_of_le (Zdigits_correct beta x).2 (Zpower_le beta _ e h)

/-- Coq `Digits.Zdigits_gt_Zpower`: `beta^e ≤ |x| → e < Zdigits x`. -/
theorem Zdigits_gt_Zpower (beta : Radix) (e x : Int) (h : Zpower beta.val e ≤ |x|) :
    e < Zdigits beta x := by
  by_contra hle
  exact absurd h (not_le.mpr (Zpower_gt_Zdigits beta e x (by omega)))

/-- Coq `Digits.Zdigits_slice`: a `l`-digit slice has at most `l` digits. -/
theorem Zdigits_slice (beta : Radix) (n k l : Int) (hl : 0 ≤ l) :
    Zdigits beta (Zslice beta n k l) ≤ l := by
  apply Zdigits_le_Zpower
  unfold Zslice
  rw [if_pos hl]
  have hp : 0 < Zpower beta.val l := Zpower_gt_0 beta l hl
  have h1 := Int.natAbs_tmod (Zscale beta n (-k)) (Zpower beta.val l)
  have h2 : (Zscale beta n (-k)).natAbs % (Zpower beta.val l).natAbs
      < (Zpower beta.val l).natAbs := Nat.mod_lt _ (by omega)
  rw [abs_eq_natAbs']
  omega

/-- Coq `Digits.Zdigits_mult_Zpower`: `Zdigits (m * beta^e) = Zdigits m + e`
    for `m ≠ 0`, `0 ≤ e`. -/
theorem Zdigits_mult_Zpower (beta : Radix) (m e : Int) (hm : m ≠ 0) (he : 0 ≤ e) :
    Zdigits beta (m * Zpower beta.val e) = Zdigits beta m + e := by
  have hc := Zdigits_correct beta m
  have hd := Zdigits_gt_0 beta m hm
  have hpe : 0 < Zpower beta.val e := Zpower_gt_0 beta e he
  apply Zdigits_unique
  rw [abs_mul, abs_of_nonneg (Zpower_ge_0 beta e)]
  constructor
  · rw [show Zdigits beta m + e - 1 = Zdigits beta m - 1 + e by ring,
      Zpower_plus beta.val _ e (by omega) he]
    exact mul_le_mul_of_nonneg_right hc.1 hpe.le
  · rw [Zpower_plus beta.val _ e (by omega) he]
    exact mul_lt_mul_of_pos_right hc.2 hpe

/-- Coq `Digits.Zdigits_Zpower`: `Zdigits (beta^e) = e + 1` for `0 ≤ e`. -/
theorem Zdigits_Zpower (beta : Radix) (e : Int) (he : 0 ≤ e) :
    Zdigits beta (Zpower beta.val e) = e + 1 := by
  conv_lhs => rw [← one_mul (Zpower beta.val e)]
  rw [Zdigits_mult_Zpower beta 1 e one_ne_zero he, Zdigits_1, add_comm]

/-- Coq `Digits.Zdigits_mult_strong`: digit count of `x + y + x*y` is at most
    `Zdigits x + Zdigits y` (the strong product bound). -/
theorem Zdigits_mult_strong (beta : Radix) (x y : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Zdigits beta (x + y + x * y) ≤ Zdigits beta x + Zdigits beta y := by
  apply Zdigits_le_Zpower
  have hcx := Zdigits_correct beta x
  have hcy := Zdigits_correct beta y
  have hxy := mul_nonneg hx hy
  rw [abs_of_nonneg (by omega)]
  have h1 : x + 1 ≤ Zpower beta.val (Zdigits beta x) := by
    have h := hcx.2
    rw [abs_of_nonneg hx] at h
    omega
  have h2 : y + 1 ≤ Zpower beta.val (Zdigits beta y) := by
    have h := hcy.2
    rw [abs_of_nonneg hy] at h
    omega
  rw [Zpower_plus beta.val _ _ (Zdigits_ge_0 beta x) (Zdigits_ge_0 beta y)]
  have hprod : (x + 1) * (y + 1) = x * y + x + y + 1 := by ring
  calc x + y + x * y < (x + 1) * (y + 1) := by omega
  _ ≤ Zpower beta.val (Zdigits beta x) * Zpower beta.val (Zdigits beta y) :=
      mul_le_mul h1 h2 (by omega) (le_trans (by omega) h1)

/-- Coq `Digits.Zdigits_mult`: `Zdigits (x*y) ≤ Zdigits x + Zdigits y`. -/
theorem Zdigits_mult (beta : Radix) (x y : Int) :
    Zdigits beta (x * y) ≤ Zdigits beta x + Zdigits beta y := by
  rw [← Zdigits_abs beta (x * y), ← Zdigits_abs beta x, ← Zdigits_abs beta y, abs_mul]
  have hax := abs_nonneg x
  have hay := abs_nonneg y
  calc Zdigits beta (|x| * |y|)
      ≤ Zdigits beta (|x| + |y| + |x| * |y|) := by
        apply Zdigits_le beta _ _ (mul_nonneg hax hay)
        linarith
  _ ≤ Zdigits beta |x| + Zdigits beta |y| :=
      Zdigits_mult_strong beta |x| |y| hax hay

/-- Coq `Digits.Zdigits_mult_ge`:
    `Zdigits x + Zdigits y - 1 ≤ Zdigits (x*y)` for `x, y ≠ 0`. -/
theorem Zdigits_mult_ge (beta : Radix) (x y : Int) (hx : x ≠ 0) (hy : y ≠ 0) :
    Zdigits beta x + Zdigits beta y - 1 ≤ Zdigits beta (x * y) := by
  have hdx := Zdigits_gt_0 beta x hx
  have hdy := Zdigits_gt_0 beta y hy
  have key : Zdigits beta x - 1 + (Zdigits beta y - 1) < Zdigits beta (x * y) := by
    apply Zdigits_gt_Zpower
    rw [abs_mul, Zpower_plus beta.val _ _ (by omega) (by omega)]
    exact mul_le_mul (Zpower_le_Zdigits beta _ x (by omega))
      (Zpower_le_Zdigits beta _ y (by omega)) (Zpower_ge_0 beta _) (abs_nonneg x)
  omega

/-- Coq `Digits.Zdigits_div_Zpower`: `Zdigits (m / beta^e) = Zdigits m - e`
    for `0 ≤ m` and `0 ≤ e ≤ Zdigits m` (`/` is Coq `Z.div` = Lean `ediv`). -/
theorem Zdigits_div_Zpower (beta : Radix) (m e : Int) (hm : 0 ≤ m)
    (he : 0 ≤ e ∧ e ≤ Zdigits beta m) :
    Zdigits beta (m / Zpower beta.val e) = Zdigits beta m - e := by
  obtain ⟨he0, hed⟩ := he
  have hc := Zdigits_correct beta m
  rw [abs_of_nonneg hm] at hc
  have hpe : 0 < Zpower beta.val e := Zpower_gt_0 beta e he0
  rcases eq_or_lt_of_le hed with heq | hlt
  · -- e = Zdigits m: the quotient is 0
    rw [Int.ediv_eq_zero_of_lt hm (by rw [heq]; exact hc.2), Zdigits_0]
    omega
  · have hq : 0 ≤ m / Zpower beta.val e := Int.ediv_nonneg hm hpe.le
    apply Zdigits_unique
    rw [abs_of_nonneg hq]
    constructor
    · rw [Int.le_ediv_iff_mul_le hpe, ← Zpower_plus beta.val _ e (by omega) he0]
      calc Zpower beta.val (Zdigits beta m - e - 1 + e)
          = Zpower beta.val (Zdigits beta m - 1) := by
            congr 1
            ring
      _ ≤ m := hc.1
    · rw [Int.ediv_lt_iff_lt_mul hpe]
      calc m < Zpower beta.val (Zdigits beta m) := hc.2
      _ = Zpower beta.val (Zdigits beta m - e) * Zpower beta.val e := by
          rw [← Zpower_plus beta.val _ e (by omega) he0]
          congr 1
          ring

/-- Coq `Digits.Zdigits_succ_le`: `Zdigits (x+1) ≤ Zdigits x + 1` for `0 ≤ x`. -/
theorem Zdigits_succ_le (beta : Radix) (x : Int) (hx : 0 ≤ x) :
    Zdigits beta (x + 1) ≤ Zdigits beta x + 1 := by
  rcases eq_or_lt_of_le hx with h0 | hpos
  · rw [← h0, Zdigits_0]
    norm_num [Zdigits_1]
  · have hx0 : x ≠ 0 := by omega
    rw [show Zdigits beta x + 1 = Zdigits beta x + 1 from rfl,
      ← Zdigits_1 beta, Zdigits_1,
      ← Zdigits_mult_Zpower beta x 1 hx0 zero_le_one, Zpower_1]
    apply Zdigits_le beta _ _ (by omega)
    have hb := beta.prop
    have h2 : x * 2 ≤ x * beta.val := mul_le_mul_of_nonneg_left hb (by omega)
    linarith

/-! ## Radix-2 bridge to the computable kernel — Coq `Digits.v`, section `Zdigits2`

    The kernel counts mantissa bits with `Pos.digits2` (LCC/Flocq/Binary.lean,
    Coq `SpecFloat.digits2_pos`) and `Zdigits2` (LCC/Flocq/Round.lean, Coq
    `SpecFloat.Zdigits2`); the reals side uses the generic `Zdigits` above.
    These lemmas are the crossing the B2R wave needs to translate the kernel's
    `canonical_mantissa`/`bounded` (stated with `digits2`) into `Generic_fmt`'s
    `canonical` (stated with `cexp`/`mag`).  Coq's `Z_of_nat_S_digits2_Pnat`
    concerns `digits2_Pnat`, which has no Lean counterpart (see header). -/

/-- Coq `Digits.Zpos_digits2_pos`: `Zpos (digits2_pos m) = Zdigits radix2 (Zpos m)`.
    Here `Zpos` is `Pos.toNat` followed by the `Int` coercion. -/
theorem Zpos_digits2_pos (m : Pos) :
    ((m.digits2.toNat : Nat) : Int) = Zdigits radix2 ((m.toNat : Nat) : Int) := by
  symm
  apply Zdigits_unique
  obtain ⟨h1, h2⟩ := Pos.digits2_spec m
  have hd := Pos.toNat_pos m.digits2
  have hm := Pos.toNat_pos m
  have hval : radix2.val = (2 : Int) := rfl
  have habs : |((m.toNat : Nat) : Int)| = ((m.toNat : Nat) : Int) :=
    abs_of_nonneg (by omega)
  constructor
  · rw [habs, hval, Zpower_of_nonneg _ (by omega : (0:Int) ≤ (m.digits2.toNat : Int) - 1),
      show ((m.digits2.toNat : Int) - 1).toNat = m.digits2.toNat - 1 by omega]
    have hlow : (2 : Nat) ^ (m.digits2.toNat - 1) ≤ m.toNat := by
      have hpow : (2 : Nat) ^ m.digits2.toNat = 2 * 2 ^ (m.digits2.toNat - 1) := by
        conv_lhs => rw [show m.digits2.toNat = 1 + (m.digits2.toNat - 1) by omega]
        rw [pow_add, pow_one]
      omega
    exact_mod_cast hlow
  · rw [habs, hval, Zpower_of_nonneg _ (by omega : (0:Int) ≤ (m.digits2.toNat : Int)),
      show ((m.digits2.toNat : Int)).toNat = m.digits2.toNat by omega]
    exact_mod_cast h2

/-- Corollary (kernel-facing restatement of `Zpos_digits2_pos`, the exact
    shape `canonical_mantissa`/`nan_pl` produce): the generic radix-2 digit
    count of a positive mantissa `m : Pos` is the kernel's `digits2`. -/
theorem Zdigits_digits2 (m : Pos) :
    Zdigits radix2 ((m.toNat : Nat) : Int) = ((m.digits2.toNat : Nat) : Int) :=
  (Zpos_digits2_pos m).symm

/-- Coq `Digits.Zdigits2_Zdigits`: the kernel's `Zdigits2`
    (LCC/Flocq/Round.lean) agrees with the generic `Zdigits` at radix 2 on
    all of `Int`. -/
theorem Zdigits2_Zdigits (n : Int) : Zdigits2 n = Zdigits radix2 n := by
  by_cases hn : n = 0
  · subst hn
    rw [show Zdigits2 0 = 0 from if_pos rfl, Zdigits_0]
  · unfold Zdigits2
    rw [if_neg hn, Zpos_digits2_pos (Pos.ofNat2 n.natAbs),
      Pos.toNat_ofNat2 n.natAbs (by omega),
      show ((n.natAbs : Nat) : Int) = |n| from (abs_eq_natAbs' n).symm,
      Zdigits_abs]

/-- Corollary: the kernel's `Zdigits2` on a positive mantissa `m : Pos` is
    the kernel's `digits2` — the two computable digit counters agree through
    the generic theory. -/
theorem Zdigits2_pos_digits2 (m : Pos) :
    Zdigits2 ((m.toNat : Nat) : Int) = ((m.digits2.toNat : Nat) : Int) := by
  rw [Zdigits2_Zdigits, Zdigits_digits2]

end LCC.Flocq
