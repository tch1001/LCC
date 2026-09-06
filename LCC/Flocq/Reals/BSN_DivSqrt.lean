/-
  LCC — Lean C Compiler
  Port of Flocq's `IEEE754/BinarySingleNaN.v` (Flocq 4.2.2), wave 2 (part):
  the correctness of division and square root —
  `Bdiv_correct_aux`, `Bdiv_correct`, `Bsqrt_correct_aux`, `Bsqrt_correct`.

  Source of truth: /home/degen2/lcc/flocq/IEEE754/BinarySingleNaN.v
  (l.2209–2500) plus /home/degen2/lcc/flocq/IEEE754/Binary.v for the
  payload-carrying statements.

  This file builds on LCC/Flocq/Reals/BSN.lean (wave 1) and consumes exactly
  what docs/progress/Flocq-Calc.md §2 predicted: `Fdiv_core_correct` +
  `mag_div_F2R` (CalcDiv.lean) and `Fsqrt_core_correct` + `mag_sqrt_F2R`
  (CalcSqrt.lean), through the kernel-alignment bridges `Zpower_of_nonneg`,
  `Zdigits2_Zdigits` and `Bracket.new_location_of_loc_Exact`, and the
  definitional equality `(m.toNat.sqrt : Int) = Int.sqrt m`.

  ## Adaptations (on top of BSN.lean §2)

  - The kernel's `SFdiv_core_binary` / `SFsqrt_core_binary` are first
    identified with `Fdiv_core` / `Fsqrt_core` at the kernel's exponent
    choice (`SFdiv_core_binary_eq`, `SFsqrt_core_binary_eq`, Lean-only), so
    that the `_correct_aux` proofs consume `Fdiv_core_correct` /
    `Fsqrt_core_correct` verbatim — this is Coq's inline
    `assert (mx' = Zpos mx * Zpower radix2 …) as <-` + `replace
    (SpecFloat.new_location _ _) with (Bracket.new_location …)` block.
  - Coq's `let '(mz, ez, lz) := SFdiv_core_binary … in` is equation-passing
    style (`hcore : SFdiv_core_binary … = (mz, ez, lz)`), as everywhere in
    the Calc and BSN files.
  - Coq `Bdiv`/`Bsqrt` build the result with `SF2B _ (proj1 (…_correct_aux …))`;
    the kernel's `Bdiv`/`Bsqrt` (LCC/Flocq/Round.lean) take the architecture's
    NaN handler and re-check `bounded`.  So the payload-level theorems take
    the handler as an argument and transport the SF-level result through
    `B2R_SF2B` (BSN.lean) and the three `SF2B` transport lemmas proved here
    (Coq `is_finite_SF2B`, `Bsign_SF2B`, `B2SF_SF2B`).
  - **`relative_error_FLT_ex` (Prop/Relative.v) is ported in
    `Reals/Relative.lean`.**  `Bsqrt_correct_aux` retains the direct
    `round (sqrt x) ≤ bpow k` argument because it gives the exact no-overflow
    bound needed there, with `k = mag (sqrt x) = (Zdigits mx + ex + 1) / 2`
    (`mag_sqrt_F2R`), which is in the format (`generic_format_bpow`) and
    satisfies `k < emax` because `bounded` gives `Zdigits mx + ex ≤ emax`
    and `emax ≥ 2`.
  - `xorb` is `Bool.xor` (as in the kernel's `SFdiv`).
-/

import LCC.Flocq.Reals.BSN
import LCC.Flocq.Reals.CalcDiv
import LCC.Flocq.Reals.CalcSqrt
import LCC.Flocq.Reals.Relative

namespace LCC.Flocq

noncomputable section

open Bracket

/-! ## 1. Transport through `SF2B` — Coq `BinarySingleNaN.is_finite_SF2B`,
    `Bsign_SF2B`, `B2SF_SF2B` (and `Binary.B2R_build_nan`,
    `is_finite_build_nan`).  Adapted as `B2R_SF2B` in BSN.lean: the
    hypothesis is the decidable `valid_binary` check succeeding. -/

namespace BinaryFloat

variable {prec emax : Nat}

/-- Lean-only helper (Coq `Binary.B2R_build_nan`, stated for any NaN):
    a NaN has value `0`. -/
theorem B2R_of_is_nan (x : BinaryFloat prec emax) (h : x.is_nan = true) : x.B2R = 0 := by
  cases x <;> first | rfl | exact absurd h (by simp [is_nan])

/-- Coq `Binary.B2R_build_nan`. -/
theorem B2R_build_nan (nan : { x : BinaryFloat prec emax // x.is_nan = true }) :
    (build_nan nan).B2R = 0 :=
  B2R_of_is_nan _ (is_nan_build_nan nan)

/-- Lean-only helper: `B2SF` of a NaN is `S754_nan`. -/
theorem B2SF_of_is_nan (x : BinaryFloat prec emax) (h : x.is_nan = true) :
    x.B2SF = .S754_nan := by
  cases x <;> first | rfl | exact absurd h (by simp [is_nan])

/-- Coq `BinarySingleNaN.is_finite_SF2B` (adapted as `B2R_SF2B`). -/
theorem is_finite_SF2B (nan : { x : BinaryFloat prec emax // x.is_nan = true })
    (x : SpecFloat) (h : SpecFloat.valid_binary prec emax x = true) :
    (SF2B nan x).is_finite = x.is_finite := by
  cases x with
  | S754_zero s => rfl
  | S754_infinity s => rfl
  | S754_nan => exact is_finite_build_nan nan
  | S754_finite s m e =>
      simp only [SpecFloat.valid_binary] at h
      simp only [SF2B, h, dite_true]
      rfl

/-- Coq `BinarySingleNaN.is_nan_SF2B` (adapted as `B2R_SF2B`). -/
theorem is_nan_SF2B (nan : { x : BinaryFloat prec emax // x.is_nan = true })
    (x : SpecFloat) (h : SpecFloat.valid_binary prec emax x = true) :
    (SF2B nan x).is_nan = x.is_nan := by
  cases x with
  | S754_zero s => rfl
  | S754_infinity s => rfl
  | S754_nan => exact is_nan_build_nan nan
  | S754_finite s m e =>
      simp only [SpecFloat.valid_binary] at h
      simp only [SF2B, h, dite_true]
      rfl

/-- Coq `BinarySingleNaN.Bsign_SF2B` (adapted as `B2R_SF2B`; the
    payload-carrying `B754_nan` has a sign, `S754_nan` does not — hence the
    extra hypothesis, exactly as in BSN.lean's `sign_B2SF`). -/
theorem Bsign_SF2B (nan : { x : BinaryFloat prec emax // x.is_nan = true })
    (x : SpecFloat) (h : SpecFloat.valid_binary prec emax x = true)
    (hn : x.is_nan = false) :
    (SF2B nan x).Bsign = x.sign := by
  cases x with
  | S754_zero s => rfl
  | S754_infinity s => rfl
  | S754_nan => exact absurd hn (by simp [SpecFloat.is_nan])
  | S754_finite s m e =>
      simp only [SpecFloat.valid_binary] at h
      simp only [SF2B, h, dite_true]
      rfl

/-- Coq `BinarySingleNaN.B2SF_SF2B` (adapted as `B2R_SF2B`). -/
theorem B2SF_SF2B (nan : { x : BinaryFloat prec emax // x.is_nan = true })
    (x : SpecFloat) (h : SpecFloat.valid_binary prec emax x = true) :
    (SF2B nan x).B2SF = x := by
  cases x with
  | S754_zero s => rfl
  | S754_infinity s => rfl
  | S754_nan => exact B2SF_of_is_nan _ (is_nan_build_nan nan)
  | S754_finite s m e =>
      simp only [SpecFloat.valid_binary] at h
      simp only [SF2B, h, dite_true]
      rfl

end BinaryFloat

/-! ## 2. Division — Coq `BinarySingleNaN.v` "Division"
    (`Bdiv_correct_aux` l.2209, `Bdiv_correct` l.2322). -/

/-- Lean-only helper: the kernel's `SFdiv_core_binary` is `Calc/Div.v`'s
    `Fdiv_core` at the exponent `min (fexp (d1 + e1 - (d2 + e2))) (e1 - e2)`.
    This packages the two inline steps of Coq's `Bdiv_correct_aux`:
    `rewrite 2!Zdigits2_Zdigits` + `Zle_bool_true … (Z.le_min_r …)` + the
    `Z.shiftl_mul_pow2` assertion for the scaled mantissa (Flocq-Calc.md §4.1),
    and the `replace (SpecFloat.new_location …) with (Bracket.new_location …)`
    step (Flocq-Calc.md §4.3). -/
theorem SFdiv_core_binary_eq (prec emax : Nat) (m1 e1 m2 e2 : Int) :
    SFdiv_core_binary prec emax m1 e1 m2 e2 =
      ((Fdiv_core radix2 m1 e1 m2 e2
          (min (fexp prec emax (Zdigits radix2 m1 + e1 - (Zdigits radix2 m2 + e2))) (e1 - e2))).1,
       min (fexp prec emax (Zdigits radix2 m1 + e1 - (Zdigits radix2 m2 + e2))) (e1 - e2),
       (Fdiv_core radix2 m1 e1 m2 e2
          (min (fexp prec emax (Zdigits radix2 m1 + e1 - (Zdigits radix2 m2 + e2))) (e1 - e2))).2) := by
  unfold SFdiv_core_binary Fdiv_core
  simp only [Zdigits2_Zdigits]
  generalize hE : min (fexp prec emax (Zdigits radix2 m1 + e1 - (Zdigits radix2 m2 + e2)))
      (e1 - e2) = e'
  have hle : e' ≤ e1 - e2 := by omega
  have hs : 0 ≤ e1 - e2 - e' := by omega
  simp only [if_pos hle, Bracket.new_location_of_loc_Exact]
  rw [Zpower_of_nonneg _ hs]
  split_ifs with h1 h2
  · rfl
  · rw [beq_iff_eq] at h2
    rw [h2]
    simp
  · rw [beq_iff_eq] at h2
    omega

/-- Coq `BinarySingleNaN.Bdiv_correct_aux` (l.2209), equation-passing style
    for Coq's `let '(mz, ez, lz) := SFdiv_core_binary … in`.  Coq's `Zpos mx`
    is `((mx.toNat : Nat) : Int)`; `xorb` is `Bool.xor`. -/
theorem Bdiv_correct_aux (prec emax : Nat) [PrecGt0 prec] [PrecLtEmax prec emax]
    (m : Mode) (sx : Bool) (mx : Pos) (ex : Int) (sy : Bool) (my : Pos) (ey : Int)
    (mz ez : Int) (lz : Location)
    (hcore : SFdiv_core_binary prec emax ((mx.toNat : Nat) : Int) ex ((my.toNat : Nat) : Int) ey
      = (mz, ez, lz)) :
    SpecFloat.valid_binary prec emax
        (binary_round_aux prec emax m (Bool.xor sx sy) mz ez lz) = true ∧
      (if Rlt_bool |round radix2 (fexp prec emax) (round_mode m)
            (F2R (⟨cond_Zopp sx ((mx.toNat : Nat) : Int), ex⟩ : FlocqFloat radix2) /
             F2R (⟨cond_Zopp sy ((my.toNat : Nat) : Int), ey⟩ : FlocqFloat radix2))|
          (bpow radix2 (emax : Int)) then
        SF2R (binary_round_aux prec emax m (Bool.xor sx sy) mz ez lz)
            = round radix2 (fexp prec emax) (round_mode m)
                (F2R (⟨cond_Zopp sx ((mx.toNat : Nat) : Int), ex⟩ : FlocqFloat radix2) /
                 F2R (⟨cond_Zopp sy ((my.toNat : Nat) : Int), ey⟩ : FlocqFloat radix2)) ∧
          (binary_round_aux prec emax m (Bool.xor sx sy) mz ez lz).is_finite = true ∧
          (binary_round_aux prec emax m (Bool.xor sx sy) mz ez lz).sign = Bool.xor sx sy
      else
        binary_round_aux prec emax m (Bool.xor sx sy) mz ez lz
            = binary_overflow prec emax m (Bool.xor sx sy)) := by
  have hmx := Pos.toNat_pos mx
  have hmy := Pos.toNat_pos my
  -- name the two operands and their absolute values
  obtain ⟨x, hx⟩ : ∃ x : ℝ,
      x = F2R (⟨cond_Zopp sx ((mx.toNat : Nat) : Int), ex⟩ : FlocqFloat radix2) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ℝ,
      y = F2R (⟨cond_Zopp sy ((my.toNat : Nat) : Int), ey⟩ : FlocqFloat radix2) := ⟨_, rfl⟩
  rw [← hx, ← hy]
  have hXpos : (0 : ℝ) < F2R (⟨((mx.toNat : Nat) : Int), ex⟩ : FlocqFloat radix2) :=
    F2R_gt_0 radix2 _ (by simpa using (by omega : (0:Int) < ((mx.toNat : Nat) : Int)))
  have hYpos : (0 : ℝ) < F2R (⟨((my.toNat : Nat) : Int), ey⟩ : FlocqFloat radix2) :=
    F2R_gt_0 radix2 _ (by simpa using (by omega : (0:Int) < ((my.toNat : Nat) : Int)))
  have habsx : |x| = F2R (⟨((mx.toNat : Nat) : Int), ex⟩ : FlocqFloat radix2) := by
    rw [hx, ← F2R_Zabs, abs_cond_Zopp,
      abs_of_nonneg (by omega : (0 : Int) ≤ ((mx.toNat : Nat) : Int))]
  have habsy : |y| = F2R (⟨((my.toNat : Nat) : Int), ey⟩ : FlocqFloat radix2) := by
    rw [hy, ← F2R_Zabs, abs_cond_Zopp,
      abs_of_nonneg (by omega : (0 : Int) ≤ ((my.toNat : Nat) : Int))]
  have hxne : x ≠ 0 := by
    intro h; rw [h, abs_zero] at habsx; linarith
  have hyne : y ≠ 0 := by
    intro h; rw [h, abs_zero] at habsy; linarith
  -- the sign of the quotient (Coq's `assert (xorb sx sy = Rlt_bool (x * / y) 0)`)
  have hxs : x = cond_Ropp sx (F2R (⟨((mx.toNat : Nat) : Int), ex⟩ : FlocqFloat radix2)) := by
    rw [hx, F2R_cond_Zopp]
  have hys : y = cond_Ropp sy (F2R (⟨((my.toNat : Nat) : Int), ey⟩ : FlocqFloat radix2)) := by
    rw [hy, F2R_cond_Zopp]
  have hsign : Rlt_bool (x / y) 0 = Bool.xor sx sy := by
    rw [hxs, hys]
    cases sx <;> cases sy
    · show Rlt_bool (F2R (⟨((mx.toNat : Nat) : Int), ex⟩ : FlocqFloat radix2) /
          F2R (⟨((my.toNat : Nat) : Int), ey⟩ : FlocqFloat radix2)) 0 = false
      exact Rlt_bool_false (div_pos hXpos hYpos).le
    · show Rlt_bool (F2R (⟨((mx.toNat : Nat) : Int), ex⟩ : FlocqFloat radix2) /
          -F2R (⟨((my.toNat : Nat) : Int), ey⟩ : FlocqFloat radix2)) 0 = true
      exact Rlt_bool_true (div_neg_of_pos_of_neg hXpos (neg_lt_zero.mpr hYpos))
    · show Rlt_bool (-F2R (⟨((mx.toNat : Nat) : Int), ex⟩ : FlocqFloat radix2) /
          F2R (⟨((my.toNat : Nat) : Int), ey⟩ : FlocqFloat radix2)) 0 = true
      exact Rlt_bool_true (div_neg_of_neg_of_pos (neg_lt_zero.mpr hXpos) hYpos)
    · show Rlt_bool (-F2R (⟨((mx.toNat : Nat) : Int), ex⟩ : FlocqFloat radix2) /
          -F2R (⟨((my.toNat : Nat) : Int), ey⟩ : FlocqFloat radix2)) 0 = false
      rw [neg_div_neg_eq]
      exact Rlt_bool_false (div_pos hXpos hYpos).le
  -- the kernel core is `Fdiv_core` at the kernel's exponent
  rw [SFdiv_core_binary_eq] at hcore
  simp only [Prod.mk.injEq] at hcore
  obtain ⟨hmz, hez, hlz⟩ := hcore
  rw [hez] at hmz hlz
  have Bz := Fdiv_core_correct radix2 ((mx.toNat : Nat) : Int) ex ((my.toNat : Nat) : Int) ey ez
    (by omega) (by omega) mz lz (Prod.ext hmz hlz)
  have Bx : Bracket.inbetween_float radix2 mz ez |x / y| lz := by
    rw [abs_div, habsx, habsy]
    exact Bz
  -- the exponent is below the canonical exponent of the quotient
  have Ex : ez ≤ cexp radix2 (fexp prec emax) (x / y) := by
    rw [← cexp_abs, abs_div, habsx, habsy]
    unfold cexp
    have hmag := (mag_div_F2R radix2 ((mx.toNat : Nat) : Int) ex ((my.toNat : Nat) : Int) ey
      (by omega) (by omega)).1
    have hmono := Monotone_exp.monotone_exp (fexp := fexp prec emax) _ _ hmag
    rw [← hez]
    exact le_trans (min_le_left _ _) hmono
  have hres := binary_round_aux_correct' prec emax m (x / y) mz ez lz
    (div_ne_zero hxne hyne) Bx Ex
  rw [hsign] at hres
  exact hres

namespace BinaryFloat

variable {prec emax : Nat}

/-- Coq `BinarySingleNaN.Bdiv_correct` (l.2322) / `Binary.Bdiv_correct`.
    Adaptation: the kernel's `Bdiv` takes the architecture's NaN handler
    `div_nan`; Coq's overflow branch `B2FF (Bdiv …) = binary_overflow …`
    is stated with `B2SF` (as for `BofZ_correct` in BSN.lean). -/
theorem Bdiv_correct [PrecGt0 prec] [PrecLtEmax prec emax]
    (div_nan : BinaryFloat prec emax → BinaryFloat prec emax →
      { x : BinaryFloat prec emax // x.is_nan = true })
    (m : Mode) (x y : BinaryFloat prec emax) (Zy : y.B2R ≠ 0) :
    (if Rlt_bool |round radix2 (fexp prec emax) (round_mode m) (x.B2R / y.B2R)|
          (bpow radix2 (emax : Int)) then
      (Bdiv div_nan m x y).B2R = round radix2 (fexp prec emax) (round_mode m) (x.B2R / y.B2R) ∧
        (Bdiv div_nan m x y).is_finite = x.is_finite ∧
        ((Bdiv div_nan m x y).is_nan = false →
          (Bdiv div_nan m x y).Bsign = Bool.xor x.Bsign y.Bsign)
    else
      (Bdiv div_nan m x y).B2SF = binary_overflow prec emax m (Bool.xor x.Bsign y.Bsign)) := by
  cases y with
  | B754_zero sy => exact absurd rfl Zy
  | B754_infinity sy => exact absurd rfl Zy
  | B754_nan sy pl hp => exact absurd rfl Zy
  | B754_finite sy my ey hy =>
    have hbp : (0 : ℝ) < bpow radix2 (emax : Int) := bpow_gt_0 radix2 _
    cases x with
    | B754_zero sx =>
      rw [B2R_zero, zero_div, round_0, abs_zero, if_pos (Rlt_bool_true hbp)]
      exact ⟨rfl, rfl, fun _ => rfl⟩
    | B754_infinity sx =>
      rw [B2R_infinity, zero_div, round_0, abs_zero, if_pos (Rlt_bool_true hbp)]
      exact ⟨rfl, rfl, fun _ => rfl⟩
    | B754_nan sx pl hp =>
      rw [B2R_nan, zero_div, round_0, abs_zero, if_pos (Rlt_bool_true hbp)]
      refine ⟨B2R_build_nan _, is_finite_build_nan _, fun h => ?_⟩
      change (build_nan (div_nan (B754_nan sx pl hp) (B754_finite sy my ey hy))).is_nan
        = false at h
      rw [is_nan_build_nan] at h
      exact Bool.noConfusion h
    | B754_finite sx mx ex hx =>
      rcases hcore : SFdiv_core_binary prec emax ((mx.toNat : Nat) : Int) ex
          ((my.toNat : Nat) : Int) ey with ⟨mz, ez, lz⟩
      have hB : Bdiv div_nan m (B754_finite sx mx ex hx) (B754_finite sy my ey hy)
          = SF2B (div_nan (B754_finite sx mx ex hx) (B754_finite sy my ey hy))
              (binary_round_aux prec emax m (Bool.xor sx sy) mz ez lz) := by
        simp only [Bdiv, B2SF, SFdiv, hcore]
      obtain ⟨H1, H2⟩ := Bdiv_correct_aux prec emax m sx mx ex sy my ey mz ez lz hcore
      rw [hB, B2R_finite, B2R_finite]
      split at H2
      · rename_i hcond
        rw [if_pos hcond]
        refine ⟨?_, ?_, ?_⟩
        · rw [B2R_SF2B _ _ H1]; exact H2.1
        · rw [is_finite_SF2B _ _ H1, H2.2.1]; rfl
        · intro _
          rw [Bsign_SF2B _ _ H1 (SpecFloat.not_nan_of_is_finite H2.2.1), H2.2.2]
          rfl
      · rename_i hcond
        rw [if_neg hcond, B2SF_SF2B _ _ H1]
        exact H2

end BinaryFloat

/-! ## 3. Square root — Coq `BinarySingleNaN.v` "Square root"
    (`Bsqrt_correct_aux` l.2355, `Bsqrt_correct` l.2477). -/

/-- Lean-only helper: the kernel's `SFsqrt_core_binary` is `Calc/Sqrt.v`'s
    `Fsqrt_core` at the exponent `min (fexp ((d + e + 1) / 2)) (e / 2)`.
    Packages Coq's `rewrite Zdigits2_Zdigits` + the `Z.shiftl_mul_pow2`
    assertion (Flocq-Calc.md §4.4: `(m'.toNat.sqrt : Int)` is
    definitionally `Int.sqrt m'`, and the location `if`s coincide up to
    `beq_iff_eq`). -/
theorem SFsqrt_core_binary_eq (prec emax : Nat) (m e : Int) :
    SFsqrt_core_binary prec emax m e =
      ((Fsqrt_core radix2 m e (min (fexp prec emax ((Zdigits radix2 m + e + 1) / 2)) (e / 2))).1,
       min (fexp prec emax ((Zdigits radix2 m + e + 1) / 2)) (e / 2),
       (Fsqrt_core radix2 m e (min (fexp prec emax ((Zdigits radix2 m + e + 1) / 2)) (e / 2))).2) := by
  unfold SFsqrt_core_binary Fsqrt_core
  simp only [Zdigits2_Zdigits]
  generalize hE : min (fexp prec emax ((Zdigits radix2 m + e + 1) / 2)) (e / 2) = e'
  have hs : 0 ≤ e - 2 * e' := by omega
  have hm' : (if 0 < e - 2 * e' then m * 2 ^ (e - 2 * e').toNat
      else if (e - 2 * e' == 0) = true then m else 0) = m * Zpower radix2.val (e - 2 * e') := by
    rw [Zpower_of_nonneg _ hs]
    split_ifs with h1 h2
    · rfl
    · rw [beq_iff_eq] at h2
      rw [h2]
      simp
    · rw [beq_iff_eq] at h2
      omega
  rw [hm']
  simp only [beq_iff_eq]
  rfl

/-- Coq `BinarySingleNaN.Bsqrt_correct_aux` (l.2355), equation-passing style
    for Coq's `let '(mz, ez, lz) := SFsqrt_core_binary … in`.
    Adaptation: the no-overflow bound is proved via `mag_sqrt_F2R` +
    `round_le_generic` on `bpow ((Zdigits mx + ex + 1) / 2)`; the now-ported
    `relative_error_FLT_ex` is stronger than the local bound needed here. -/
theorem Bsqrt_correct_aux (prec emax : Nat) [PrecGt0 prec] [PrecLtEmax prec emax]
    (m : Mode) (mx : Pos) (ex : Int) (Hx : bounded prec emax mx ex = true)
    (mz ez : Int) (lz : Location)
    (hcore : SFsqrt_core_binary prec emax ((mx.toNat : Nat) : Int) ex = (mz, ez, lz)) :
    SpecFloat.valid_binary prec emax (binary_round_aux prec emax m false mz ez lz) = true ∧
      SF2R (binary_round_aux prec emax m false mz ez lz)
          = round radix2 (fexp prec emax) (round_mode m)
              (Real.sqrt (F2R (⟨((mx.toNat : Nat) : Int), ex⟩ : FlocqFloat radix2))) ∧
      (binary_round_aux prec emax m false mz ez lz).is_finite = true ∧
      (binary_round_aux prec emax m false mz ez lz).sign = false := by
  have hmx := Pos.toNat_pos mx
  have hp := PrecGt0.out (prec := prec)
  have hpe := PrecLtEmax.out (prec := prec) (emax := emax)
  -- the kernel core is `Fsqrt_core` at the kernel's exponent
  rw [SFsqrt_core_binary_eq] at hcore
  simp only [Prod.mk.injEq] at hcore
  obtain ⟨hmz, hez, hlz⟩ := hcore
  rw [hez] at hmz hlz
  have He : 2 * ez ≤ ex := by omega
  have Bz := Fsqrt_core_correct radix2 ((mx.toNat : Nat) : Int) ex ez (by omega) He mz lz
    (Prod.ext hmz hlz)
  have hXpos : (0 : ℝ) < F2R (⟨((mx.toNat : Nat) : Int), ex⟩ : FlocqFloat radix2) :=
    F2R_gt_0 radix2 _ (by simpa using (by omega : (0:Int) < ((mx.toNat : Nat) : Int)))
  have hsq_pos : 0 < Real.sqrt (F2R (⟨((mx.toNat : Nat) : Int), ex⟩ : FlocqFloat radix2)) :=
    Real.sqrt_pos.mpr hXpos
  have hsq_nn : 0 ≤ Real.sqrt (F2R (⟨((mx.toNat : Nat) : Int), ex⟩ : FlocqFloat radix2)) :=
    Real.sqrt_nonneg _
  have Bx : Bracket.inbetween_float radix2 mz ez
      |Real.sqrt (F2R (⟨((mx.toNat : Nat) : Int), ex⟩ : FlocqFloat radix2))| lz := by
    rw [abs_of_nonneg hsq_nn]
    exact Bz
  have hmag : mag radix2 (Real.sqrt (F2R (⟨((mx.toNat : Nat) : Int), ex⟩ : FlocqFloat radix2)))
      = (Zdigits radix2 ((mx.toNat : Nat) : Int) + ex + 1) / 2 :=
    mag_sqrt_F2R radix2 _ _ (by omega)
  have Ex : ez ≤ cexp radix2 (fexp prec emax)
      (Real.sqrt (F2R (⟨((mx.toNat : Nat) : Int), ex⟩ : FlocqFloat radix2))) := by
    unfold cexp
    rw [hmag, ← hez]
    exact min_le_left _ _
  have hres := binary_round_aux_correct' prec emax m
    (Real.sqrt (F2R (⟨((mx.toNat : Nat) : Int), ex⟩ : FlocqFloat radix2))) mz ez lz
    hsq_pos.ne' Bx Ex
  rw [Rlt_bool_false hsq_nn] at hres
  -- the rounded square root is nonnegative …
  have hr0 : 0 ≤ round radix2 (fexp prec emax) (round_mode m)
      (Real.sqrt (F2R (⟨((mx.toNat : Nat) : Int), ex⟩ : FlocqFloat radix2))) :=
    round_ge_generic radix2 (fexp prec emax) (round_mode m) 0 _
      (generic_format_0 radix2 _) hsq_nn
  -- … and below `bpow emax` (replacing Coq's `relative_error_FLT_ex` argument)
  have hrlt : round radix2 (fexp prec emax) (round_mode m)
      (Real.sqrt (F2R (⟨((mx.toNat : Nat) : Int), ex⟩ : FlocqFloat radix2)))
      < bpow radix2 (emax : Int) := by
    obtain ⟨hb1, hb2⟩ := (BinaryFloat.bounded_iff prec emax mx ex).mp Hx
    have hd := Pos.toNat_pos mx.digits2
    rw [Zdigits_digits2] at hmag
    have hk_lt : (((mx.digits2.toNat : Nat) : Int) + ex + 1) / 2 < (emax : Int) := by
      unfold fexp emin at hb1
      omega
    have hk_fmt : generic_format radix2 (fexp prec emax)
        (bpow radix2 ((((mx.digits2.toNat : Nat) : Int) + ex + 1) / 2)) := by
      apply generic_format_bpow
      unfold fexp emin at hb1 ⊢
      omega
    have hlt : Real.sqrt (F2R (⟨((mx.toNat : Nat) : Int), ex⟩ : FlocqFloat radix2))
        < bpow radix2 ((((mx.digits2.toNat : Nat) : Int) + ex + 1) / 2) := by
      have := bpow_mag_gt radix2
        (Real.sqrt (F2R (⟨((mx.toNat : Nat) : Int), ex⟩ : FlocqFloat radix2)))
      rwa [abs_of_nonneg hsq_nn, hmag] at this
    calc round radix2 (fexp prec emax) (round_mode m)
          (Real.sqrt (F2R (⟨((mx.toNat : Nat) : Int), ex⟩ : FlocqFloat radix2)))
        ≤ bpow radix2 ((((mx.digits2.toNat : Nat) : Int) + ex + 1) / 2) :=
          round_le_generic radix2 (fexp prec emax) (round_mode m) _ _ hk_fmt hlt.le
      _ < bpow radix2 (emax : Int) := bpow_lt radix2 hk_lt
  rw [if_pos (Rlt_bool_true (by rw [abs_of_nonneg hr0]; exact hrlt))] at hres
  exact ⟨hres.1, hres.2.1, hres.2.2.1, hres.2.2.2⟩

namespace BinaryFloat

variable {prec emax : Nat}

/-- Coq `BinarySingleNaN.Bsqrt_correct` (l.2477) / `Binary.Bsqrt_correct`.
    Adaptation: the kernel's `Bsqrt` takes the architecture's NaN handler
    `sqrt_nan`. -/
theorem Bsqrt_correct [PrecGt0 prec] [PrecLtEmax prec emax]
    (sqrt_nan : BinaryFloat prec emax → { x : BinaryFloat prec emax // x.is_nan = true })
    (m : Mode) (x : BinaryFloat prec emax) :
    (Bsqrt sqrt_nan m x).B2R
        = round radix2 (fexp prec emax) (round_mode m) (Real.sqrt x.B2R) ∧
      (Bsqrt sqrt_nan m x).is_finite
        = (match x with
           | .B754_zero _ => true
           | .B754_finite false _ _ _ => true
           | _ => false) ∧
      ((Bsqrt sqrt_nan m x).is_nan = false → (Bsqrt sqrt_nan m x).Bsign = x.Bsign) := by
  cases x with
  | B754_nan sx pl hp =>
    refine ⟨?_, ?_, ?_⟩
    · rw [B2R_nan, Real.sqrt_zero, round_0]
      exact B2R_build_nan _
    · exact is_finite_build_nan _
    · intro h
      change (build_nan (sqrt_nan (B754_nan sx pl hp))).is_nan = false at h
      rw [is_nan_build_nan] at h
      exact Bool.noConfusion h
  | B754_infinity sx =>
    cases sx with
    | false =>
      refine ⟨?_, rfl, fun _ => rfl⟩
      show (0 : ℝ) = _
      rw [B2R_infinity, Real.sqrt_zero, round_0]
    | true =>
      refine ⟨?_, ?_, ?_⟩
      · rw [B2R_infinity, Real.sqrt_zero, round_0]
        exact B2R_build_nan _
      · exact is_finite_build_nan _
      · intro h
        change (build_nan (sqrt_nan (B754_infinity true))).is_nan = false at h
        rw [is_nan_build_nan] at h
        exact Bool.noConfusion h
  | B754_zero sx =>
    refine ⟨?_, rfl, fun _ => rfl⟩
    show (0 : ℝ) = _
    rw [B2R_zero, Real.sqrt_zero, round_0]
  | B754_finite sx mx ex hx =>
    cases sx with
    | true =>
      have hmx := Pos.toNat_pos mx
      have hneg : (B754_finite true mx ex hx : BinaryFloat prec emax).B2R < 0 := by
        rw [B2R_finite]
        exact F2R_lt_0 radix2 _ (by
          show cond_Zopp true ((mx.toNat : Nat) : Int) < 0
          simp [cond_Zopp]; omega)
      refine ⟨?_, ?_, ?_⟩
      · rw [Real.sqrt_eq_zero'.mpr hneg.le, round_0]
        exact B2R_build_nan _
      · exact is_finite_build_nan _
      · intro h
        change (build_nan (sqrt_nan (B754_finite true mx ex hx))).is_nan = false at h
        rw [is_nan_build_nan] at h
        exact Bool.noConfusion h
    | false =>
      rcases hcore : SFsqrt_core_binary prec emax ((mx.toNat : Nat) : Int) ex with ⟨mz, ez, lz⟩
      have hB : Bsqrt sqrt_nan m (B754_finite false mx ex hx)
          = SF2B (sqrt_nan (B754_finite false mx ex hx))
              (binary_round_aux prec emax m false mz ez lz) := by
        simp only [Bsqrt, B2SF, SFsqrt, hcore]
      obtain ⟨H1, H2, H3, H4⟩ := Bsqrt_correct_aux prec emax m mx ex hx mz ez lz hcore
      rw [hB]
      refine ⟨?_, ?_, ?_⟩
      · rw [B2R_SF2B _ _ H1, H2, B2R_finite]
        rfl
      · rw [is_finite_SF2B _ _ H1, H3]
      · intro _
        rw [Bsign_SF2B _ _ H1 (SpecFloat.not_nan_of_is_finite H3), H4]
        rfl

end BinaryFloat

end

end LCC.Flocq
