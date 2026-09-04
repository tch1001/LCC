/-
  LCC — Lean C Compiler
  Port of Flocq's `IEEE754/BinarySingleNaN.v` (Flocq 4.2.2), wave 2, part
  "non-rounding operations": the real-valued facts about `Bopp`, `Babs`,
  `Bcompare` (and the derived `Beqb`/`Bltb`/`Bleb`), `Bfma`, and the
  constants `Bone` / `Bmax_float` / `Bnormfr_mantissa`.

  Source of truth: /home/degen2/lcc/flocq/IEEE754/BinarySingleNaN.v
  (plus /home/degen2/lcc/flocq/IEEE754/Binary.v for the payload-carrying
  variants of the same statements).

  Builds on LCC/Flocq/Reals/BSN.lean (wave 1) and follows its adaptations:
  every theorem is stated against the payload-carrying kernel
  (`LCC.Flocq.BinaryFloat`, LCC/Flocq/Binary.lean / Round.lean), with
  `BinaryFloat.B2R` for arguments and `SF2R` / `B2SF` for pipeline results;
  `Zpos m` is `((m.toNat : Nat) : Int)`; the section hypotheses are the
  classes `PrecGt0` / `PrecLtEmax`.

  Not ported (not needed by CompCert): `Bnearbyint*`, `Btrunc`, `Bldexp*`,
  `Bfrexp*`, `Bulp*`, `Bsucc*`, `Bpred*`, and `erase`/`erase_correct`
  (the kernel has no `erase`; it exists in Coq only to normalize the
  `bounded` proof term, which Lean's proof irrelevance makes moot).
-/

import LCC.Flocq.Reals.BSN
import LCC.Flocq.Reals.Operations
import LCC.Flocq.Reals.BSN_DivSqrt  -- shared SF2B-transport lemmas (B2R_build_nan, B2SF_SF2B, …)

namespace LCC.Flocq

noncomputable section

/-! ## 0. Kernel-side bridges (proved here; kernel files stay Mathlib-free) -/

/-- Coq `Pos.compare_cont_spec`, in the kernel's `toNat` semantics:
    `Pos.compareCont r p q` compares `p.toNat` and `q.toNat`, returning `r`
    on a tie. -/
theorem _root_.LCC.Pos.compareCont_toNat (p : Pos) :
    ∀ (q : Pos) (r : Ordering),
      Pos.compareCont r p q =
        (if p.toNat < q.toNat then .lt else if p.toNat = q.toNat then r else .gt) := by
  induction p with
  | xH =>
    intro q r
    cases q with
    | xH => rfl
    | xO q => have := Pos.toNat_pos q; simp only [Pos.compareCont, Pos.toNat]; split_ifs <;> first | rfl | omega
    | xI q => have := Pos.toNat_pos q; simp only [Pos.compareCont, Pos.toNat]; split_ifs <;> first | rfl | omega
  | xO p ih =>
    intro q r
    cases q with
    | xH => have := Pos.toNat_pos p; simp only [Pos.compareCont, Pos.toNat]; split_ifs <;> first | rfl | omega
    | xO q => simp only [Pos.compareCont, Pos.toNat]; rw [ih]; split_ifs <;> first | rfl | omega
    | xI q => simp only [Pos.compareCont, Pos.toNat]; rw [ih]; split_ifs <;> first | rfl | omega
  | xI p ih =>
    intro q r
    cases q with
    | xH => have := Pos.toNat_pos p; simp only [Pos.compareCont, Pos.toNat]; split_ifs <;> first | rfl | omega
    | xO q => simp only [Pos.compareCont, Pos.toNat]; rw [ih]; split_ifs <;> first | rfl | omega
    | xI q => simp only [Pos.compareCont, Pos.toNat]; rw [ih]; split_ifs <;> first | rfl | omega

/-- Coq `Pos.compare` is `Z.compare` on the injected values
    (`Pos2Z.inj_compare`): the kernel's `Pos.compareCont .eq` agrees with
    the kernel's `Zcompare` on `Zpos`. -/
theorem Pos_compareCont_eq_Zcompare (p q : Pos) :
    Pos.compareCont .eq p q = Zcompare ((p.toNat : Nat) : Int) ((q.toNat : Nat) : Int) := by
  rw [Pos.compareCont_toNat]
  unfold Zcompare
  by_cases h1 : p.toNat < q.toNat
  · rw [if_pos h1, if_pos (by exact_mod_cast h1)]
  · have h1' : ¬ ((p.toNat : Nat) : Int) < ((q.toNat : Nat) : Int) := by exact_mod_cast h1
    rw [if_neg h1, if_neg h1']
    by_cases h2 : p.toNat = q.toNat
    · have h2' : ((p.toNat : Nat) : Int) = ((q.toNat : Nat) : Int) := by exact_mod_cast h2
      rw [if_pos h2, if_pos h2']
    · have h2' : ¬ ((p.toNat : Nat) : Int) = ((q.toNat : Nat) : Int) := by exact_mod_cast h2
      rw [if_neg h2, if_neg h2']

namespace BinaryFloat

variable {prec emax : Nat}

/-- `build_nan` is not finite-strict (companion of the kernel's
    `is_finite_build_nan`). -/
theorem is_finite_strict_build_nan (n : { x : BinaryFloat prec emax // x.is_nan = true }) :
    (build_nan n).is_finite_strict = false := by
  obtain ⟨v, hv⟩ := n
  cases v with
  | B754_nan s pl hp => rfl
  | B754_zero _ => exact Bool.noConfusion hv
  | B754_infinity _ => exact Bool.noConfusion hv
  | B754_finite _ _ _ _ => exact Bool.noConfusion hv

/-- A finite float is not a NaN (Coq: `is_finite x = true → is_nan x = false`,
    used inline everywhere). -/
theorem not_nan_of_is_finite {x : BinaryFloat prec emax} (h : x.is_finite = true) :
    x.is_nan = false := by
  cases x <;> first | rfl | exact absurd h (by simp [is_finite])

/-! ## 1. Opposite and absolute value — Coq `BinarySingleNaN.v` l.450–530
    (`B2R_Bopp`, `is_finite_strict_Bopp`, `B2R_Babs`, `is_nan_Babs`,
    `is_finite_strict_Babs`).  The kernel (LCC/Flocq/Binary.lean) already
    has `Bopp_involutive`, `Bsign_Bopp`, `is_finite_Bopp`, `is_nan_Bopp`,
    `Bsign_Babs`, `is_finite_Babs`, `Babs_idempotent`, `Babs_Bopp`. -/

/-- Coq `BinarySingleNaN.B2R_Bopp` (l.460). -/
theorem B2R_Bopp (opp_nan) (x : BinaryFloat prec emax) :
    (Bopp opp_nan x).B2R = -x.B2R := by
  cases x with
  | B754_nan s pl hp => rw [B2R_nan, neg_zero]; exact B2R_build_nan _
  | B754_zero s => simp [Bopp]
  | B754_infinity s => simp [Bopp]
  | B754_finite s m e hb =>
    simp only [Bopp, B2R_finite]
    cases s
    · show F2R (⟨-((m.toNat : Nat) : Int), e⟩ : FlocqFloat radix2) = -F2R ⟨((m.toNat : Nat) : Int), e⟩
      exact F2R_Zopp radix2 _ e
    · show F2R (⟨((m.toNat : Nat) : Int), e⟩ : FlocqFloat radix2) = -F2R ⟨-((m.toNat : Nat) : Int), e⟩
      rw [F2R_Zopp, neg_neg]

/-- Coq `BinarySingleNaN.is_finite_strict_Bopp` (l.483). -/
theorem is_finite_strict_Bopp (opp_nan) (x : BinaryFloat prec emax) :
    (Bopp opp_nan x).is_finite_strict = x.is_finite_strict := by
  cases x with
  | B754_nan s pl hp => exact is_finite_strict_build_nan (opp_nan (.B754_nan s pl hp))
  | B754_zero s => rfl
  | B754_infinity s => rfl
  | B754_finite s m e hb => rfl

/-- Coq `BinarySingleNaN.B2R_Babs` (l.505). -/
theorem B2R_Babs (abs_nan) (x : BinaryFloat prec emax) :
    (Babs abs_nan x).B2R = |x.B2R| := by
  cases x with
  | B754_nan s pl hp => rw [B2R_nan, abs_zero]; exact B2R_build_nan _
  | B754_zero s => simp [Babs]
  | B754_infinity s => simp [Babs]
  | B754_finite s m e hb =>
    simp only [Babs, B2R_finite]
    rw [← F2R_Zabs, abs_cond_Zopp,
      abs_of_nonneg (by have := Pos.toNat_pos m; omega : (0:Int) ≤ ((m.toNat : Nat) : Int))]
    rfl

/-- Coq `BinarySingleNaN.is_nan_Babs` (l.513). -/
theorem is_nan_Babs (abs_nan) (x : BinaryFloat prec emax) :
    (Babs abs_nan x).is_nan = x.is_nan := by
  cases x with
  | B754_nan s pl hp => exact is_nan_build_nan (abs_nan (.B754_nan s pl hp))
  | B754_zero s => rfl
  | B754_infinity s => rfl
  | B754_finite s m e hb => rfl

/-- Coq `BinarySingleNaN.is_finite_strict_Babs` (l.527). -/
theorem is_finite_strict_Babs (abs_nan) (x : BinaryFloat prec emax) :
    (Babs abs_nan x).is_finite_strict = x.is_finite_strict := by
  cases x with
  | B754_nan s pl hp => exact is_finite_strict_build_nan (abs_nan (.B754_nan s pl hp))
  | B754_zero s => rfl
  | B754_infinity s => rfl
  | B754_finite s m e hb => rfl

/-! ## 2. Comparison — Coq `BinarySingleNaN.v` l.555–680 -/

/-- The `Hb` assertion inside Coq's `Bcompare_correct`: among bounded
    (hence canonical) positive floats, a smaller exponent means a smaller
    value. -/
theorem F2R_lt_of_bounded_exp_lt (m1 : Pos) (e1 : Int) (m2 : Pos) (e2 : Int)
    (B1 : bounded prec emax m1 e1 = true) (B2 : bounded prec emax m2 e2 = true)
    (He : e1 < e2) :
    F2R (⟨((m1.toNat : Nat) : Int), e1⟩ : FlocqFloat radix2)
      < F2R (⟨((m2.toNat : Nat) : Int), e2⟩ : FlocqFloat radix2) := by
  have hm2 := Pos.toNat_pos m2
  apply lt_cexp_pos radix2 (fexp prec emax)
  · exact F2R_gt_0 radix2 _ (by simpa using (by omega : (0:Int) < ((m2.toNat : Nat) : Int)))
  · have hc1 : e1 = cexp radix2 (fexp prec emax)
        (F2R (⟨((m1.toNat : Nat) : Int), e1⟩ : FlocqFloat radix2)) :=
      canonical_bounded prec emax false m1 e1 B1
    have hc2 : e2 = cexp radix2 (fexp prec emax)
        (F2R (⟨((m2.toNat : Nat) : Int), e2⟩ : FlocqFloat radix2)) :=
      canonical_bounded prec emax false m2 e2 B2
    rw [← hc1, ← hc2]
    exact He

/-- The `Hc` assertion inside Coq's `Bcompare_correct`: comparing two
    bounded positive floats compares exponents first, then mantissas. -/
theorem Rcompare_F2R_bounded (m1 : Pos) (e1 : Int) (m2 : Pos) (e2 : Int)
    (B1 : bounded prec emax m1 e1 = true) (B2 : bounded prec emax m2 e2 = true) :
    Rcompare (F2R (⟨((m1.toNat : Nat) : Int), e1⟩ : FlocqFloat radix2))
        (F2R (⟨((m2.toNat : Nat) : Int), e2⟩ : FlocqFloat radix2)) =
      (match Zcompare e1 e2 with
       | .eq => Zcompare ((m1.toNat : Nat) : Int) ((m2.toNat : Nat) : Int)
       | .lt => .lt
       | .gt => .gt) := by
  rcases lt_trichotomy e1 e2 with h | h | h
  · rw [Zcompare_eq_lt.mpr h]
    exact Rcompare_Lt (F2R_lt_of_bounded_exp_lt m1 e1 m2 e2 B1 B2 h)
  · subst h
    rw [Zcompare_refl, Rcompare_F2R]
  · rw [Zcompare_eq_gt.mpr h]
    exact Rcompare_Gt (F2R_lt_of_bounded_exp_lt m2 e2 m1 e1 B2 B1 h)

/-- Coq `BinarySingleNaN.Bcompare_correct` (l.562) / `Binary.Bcompare_correct`. -/
theorem Bcompare_correct (f1 f2 : BinaryFloat prec emax)
    (h1 : f1.is_finite = true) (h2 : f2.is_finite = true) :
    Bcompare f1 f2 = some (Rcompare f1.B2R f2.B2R) := by
  cases f1 with
  | B754_nan _ _ _ => exact absurd h1 (by simp [is_finite])
  | B754_infinity _ => exact absurd h1 (by simp [is_finite])
  | B754_zero s1 =>
    cases f2 with
    | B754_nan _ _ _ => exact absurd h2 (by simp [is_finite])
    | B754_infinity _ => exact absurd h2 (by simp [is_finite])
    | B754_zero s2 =>
      rw [B2R_zero, B2R_zero, Rcompare_Eq rfl]
      rfl
    | B754_finite s2 m2 e2 hb2 =>
      have hm2 := Pos.toNat_pos m2
      rw [B2R_zero, B2R_finite]
      cases s2
      · rw [Rcompare_Lt (F2R_gt_0 radix2 _
          (by simpa [cond_Zopp] using (by omega : (0:Int) < ((m2.toNat : Nat) : Int))))]
        rfl
      · rw [Rcompare_Gt (F2R_lt_0 radix2 _
          (by simpa [cond_Zopp] using (by omega : (0:Int) < ((m2.toNat : Nat) : Int))))]
        rfl
  | B754_finite s1 m1 e1 hb1 =>
    have hm1 := Pos.toNat_pos m1
    cases f2 with
    | B754_nan _ _ _ => exact absurd h2 (by simp [is_finite])
    | B754_infinity _ => exact absurd h2 (by simp [is_finite])
    | B754_zero s2 =>
      rw [B2R_zero, B2R_finite]
      cases s1
      · rw [Rcompare_Gt (F2R_gt_0 radix2 _
          (by simpa [cond_Zopp] using (by omega : (0:Int) < ((m1.toNat : Nat) : Int))))]
        rfl
      · rw [Rcompare_Lt (F2R_lt_0 radix2 _
          (by simpa [cond_Zopp] using (by omega : (0:Int) < ((m1.toNat : Nat) : Int))))]
        rfl
    | B754_finite s2 m2 e2 hb2 =>
      have hm2 := Pos.toNat_pos m2
      rw [B2R_finite, B2R_finite]
      simp only [Bcompare]
      cases s1 <;> cases s2
      · -- both positive
        simp only [cond_Zopp, Bool.false_eq_true, ↓reduceIte]
        rw [Rcompare_F2R_bounded m1 e1 m2 e2 hb1 hb2, Pos_compareCont_eq_Zcompare]
        cases Zcompare e1 e2 <;> rfl
      · -- x positive, y negative
        rw [Rcompare_Gt]
        exact lt_trans
          (F2R_lt_0 radix2 _ (by simpa [cond_Zopp] using (by omega : (0:Int) < ((m2.toNat : Nat) : Int))))
          (F2R_gt_0 radix2 _ (by simpa [cond_Zopp] using (by omega : (0:Int) < ((m1.toNat : Nat) : Int))))
      · -- x negative, y positive
        rw [Rcompare_Lt]
        exact lt_trans
          (F2R_lt_0 radix2 _ (by simpa [cond_Zopp] using (by omega : (0:Int) < ((m1.toNat : Nat) : Int))))
          (F2R_gt_0 radix2 _ (by simpa [cond_Zopp] using (by omega : (0:Int) < ((m2.toNat : Nat) : Int))))
      · -- both negative
        rw [F2R_cond_Zopp, F2R_cond_Zopp]
        simp only [cond_Ropp, ↓reduceIte]
        rw [Rcompare_opp, Rcompare_F2R_bounded m2 e2 m1 e1 hb2 hb1, Pos_compareCont_eq_Zcompare,
          Zcompare_antisym e1 e2, Zcompare_antisym ((m1.toNat : Nat) : Int)]
        cases Zcompare e1 e2 <;> rfl

/-- Coq `BinarySingleNaN.Bcompare_swap` (l.614) is already in the kernel as
    `LCC.Flocq.BinaryFloat.Bcompare_swap` (LCC/Flocq/Binary.lean), stated with
    `Option.map Ordering.swap` for Coq's `match … with Some c => Some (CompOpp c)`.
    Restated here in Coq's shape for reference. -/
theorem Bcompare_swap' (x y : BinaryFloat prec emax) :
    Bcompare y x = (match Bcompare x y with
      | some c => some c.swap
      | none => none) := by
  rw [Bcompare_swap]
  cases Bcompare x y <;> rfl

/-- Coq stdlib `SpecFloat.SFeqb` lifted to `binary_float`:
    Coq `BinarySingleNaN.Beqb` (l.628) / `Binary.Beqb`. -/
def Beqb (f1 f2 : BinaryFloat prec emax) : Bool :=
  match Bcompare f1 f2 with
  | some .eq => true
  | _ => false

/-- Coq `BinarySingleNaN.Bltb` (l.652) / `Binary.Bltb` (stdlib `SFltb`). -/
def Bltb (f1 f2 : BinaryFloat prec emax) : Bool :=
  match Bcompare f1 f2 with
  | some .lt => true
  | _ => false

/-- Coq `BinarySingleNaN.Bleb` (l.666) / `Binary.Bleb` (stdlib `SFleb`). -/
def Bleb (f1 f2 : BinaryFloat prec emax) : Bool :=
  match Bcompare f1 f2 with
  | some .lt => true
  | some .eq => true
  | _ => false

/-- Coq `BinarySingleNaN.Beqb_correct` (l.630). -/
theorem Beqb_correct (f1 f2 : BinaryFloat prec emax)
    (h1 : f1.is_finite = true) (h2 : f2.is_finite = true) :
    Beqb f1 f2 = Req_bool f1.B2R f2.B2R := by
  unfold Beqb
  rw [Bcompare_correct f1 f2 h1 h2]
  rcases lt_trichotomy f1.B2R f2.B2R with h | h | h
  · rw [Rcompare_Lt h, Req_bool_false (ne_of_lt h)]
  · rw [Rcompare_Eq h, Req_bool_true h]
  · rw [Rcompare_Gt h, Req_bool_false (ne_of_gt h)]

/-- Coq `BinarySingleNaN.Beqb_refl` (l.641). -/
theorem Beqb_refl (f : BinaryFloat prec emax) : Beqb f f = !f.is_nan := by
  cases hn : f.is_nan
  · unfold Beqb
    rw [Bcompare_refl f hn]
    rfl
  · cases f with
    | B754_nan _ _ _ => rfl
    | B754_zero _ => exact absurd hn (by simp [is_nan])
    | B754_infinity _ => exact absurd hn (by simp [is_nan])
    | B754_finite _ _ _ _ => exact absurd hn (by simp [is_nan])

/-- Coq `BinarySingleNaN.Bltb_correct` (l.654). -/
theorem Bltb_correct (f1 f2 : BinaryFloat prec emax)
    (h1 : f1.is_finite = true) (h2 : f2.is_finite = true) :
    Bltb f1 f2 = Rlt_bool f1.B2R f2.B2R := by
  unfold Bltb
  rw [Bcompare_correct f1 f2 h1 h2]
  rcases lt_trichotomy f1.B2R f2.B2R with h | h | h
  · rw [Rcompare_Lt h, Rlt_bool_true h]
  · rw [Rcompare_Eq h, Rlt_bool_false (le_of_eq h.symm)]
  · rw [Rcompare_Gt h, Rlt_bool_false (le_of_lt h)]

/-- Coq `BinarySingleNaN.Bleb_correct` (l.668). -/
theorem Bleb_correct (f1 f2 : BinaryFloat prec emax)
    (h1 : f1.is_finite = true) (h2 : f2.is_finite = true) :
    Bleb f1 f2 = Rle_bool f1.B2R f2.B2R := by
  unfold Bleb
  rw [Bcompare_correct f1 f2 h1 h2]
  rcases lt_trichotomy f1.B2R f2.B2R with h | h | h
  · rw [Rcompare_Lt h, Rle_bool_true (le_of_lt h)]
  · rw [Rcompare_Eq h, Rle_bool_true (le_of_eq h)]
  · rw [Rcompare_Gt h, Rle_bool_false h]

/-! ## 3. Fused multiply-add — Coq `BinarySingleNaN.v` l.2088–2205 /
    `Binary.v` l.1123–1157.

    The kernel's `Bfma fma_nan m x y z` is
    `SF2B (fma_nan x y z) (SFfma prec emax m x.B2SF y.B2SF z.B2SF)` — exactly
    Coq `Binary.Bfma := BSN2B (fma_nan x y z) (Bfma m (B2BSN x) (B2BSN y) (B2BSN z))`
    — and `SFfma` is Coq `BinarySingleNaN.Bfma` with proofs erased. -/

/-- Coq `Binary.Bfma_szero` (l.1123): the zero-sign of the payload-level
    `Bfma`, via the erasure `B2SF` (Coq `B2BSN`). -/
def Bfma_szero (m : Mode) (x y z : BinaryFloat prec emax) : Bool :=
  SFfma_szero m x.B2SF y.B2SF z.B2SF

/-- The kernel's radix-2 `Fplus` on `Int × Int` (LCC/Flocq/Round.lean) is
    Flocq `Operations.Fplus` at `radix2` (LCC/Flocq/Reals/Operations.lean):
    `2 ^ (e2 - e1).toNat` is `Zpower radix2 (e2 - e1)` when `e1 ≤ e2`. -/
theorem Fplus_eq_Operations (f1 f2 : Int × Int) :
    Flocq.Fplus f1 f2 =
      ((Operations.Fplus radix2 ⟨f1.1, f1.2⟩ ⟨f2.1, f2.2⟩).Fnum,
       (Operations.Fplus radix2 ⟨f1.1, f1.2⟩ ⟨f2.1, f2.2⟩).Fexp) := by
  obtain ⟨m1, e1⟩ := f1
  obtain ⟨m2, e2⟩ := f2
  simp only [Flocq.Fplus, Flocq.Falign, Operations.Fplus, Operations.Falign]
  by_cases h : e1 ≤ e2
  · rw [if_pos h, if_pos h, Zpower_of_nonneg _ (by omega)]
    rfl
  · rw [if_neg h, if_neg h, Zpower_of_nonneg _ (by omega)]
    rfl

/-- Value of the kernel's exact `Fplus (Fmult X Y) Z` (Coq: `F2R_plus`,
    `F2R_mult` applied inside `Bfma_correct`). -/
theorem F2R_Fplus_Fmult (X Y Z : Int × Int) :
    F2R (⟨(Flocq.Fplus (Flocq.Fmult X Y) Z).1, (Flocq.Fplus (Flocq.Fmult X Y) Z).2⟩ :
        FlocqFloat radix2)
      = F2R (⟨X.1, X.2⟩ : FlocqFloat radix2) * F2R (⟨Y.1, Y.2⟩ : FlocqFloat radix2)
        + F2R (⟨Z.1, Z.2⟩ : FlocqFloat radix2) := by
  rw [Fplus_eq_Operations]
  simp only
  rw [show (⟨(Operations.Fplus radix2 ⟨(Flocq.Fmult X Y).1, (Flocq.Fmult X Y).2⟩ ⟨Z.1, Z.2⟩).Fnum,
        (Operations.Fplus radix2 ⟨(Flocq.Fmult X Y).1, (Flocq.Fmult X Y).2⟩ ⟨Z.1, Z.2⟩).Fexp⟩ :
        FlocqFloat radix2)
      = Operations.Fplus radix2 ⟨(Flocq.Fmult X Y).1, (Flocq.Fmult X Y).2⟩ ⟨Z.1, Z.2⟩ from rfl,
    Operations.F2R_plus]
  congr 1
  exact Operations.F2R_mult radix2 ⟨X.1, X.2⟩ ⟨Y.1, Y.2⟩

/-- Value of the kernel's exact `Fmult X Y` (Coq `F2R_mult`). -/
theorem F2R_Fmult (X Y : Int × Int) :
    F2R (⟨(Flocq.Fmult X Y).1, (Flocq.Fmult X Y).2⟩ : FlocqFloat radix2)
      = F2R (⟨X.1, X.2⟩ : FlocqFloat radix2) * F2R (⟨Y.1, Y.2⟩ : FlocqFloat radix2) :=
  Operations.F2R_mult radix2 ⟨X.1, X.2⟩ ⟨Y.1, Y.2⟩

/-- Re-attaching proofs to the SF-level `binary_normalize` through `SF2B`
    gives the payload-level `BinaryFloat.binary_normalize`: both fall back
    only on the unreachable NaN / non-`bounded` branches (Coq's `BSN2B'`
    needs no NaN handler for the same reason, `is_nan_binary_normalize`). -/
theorem SF2B_binary_normalize [PrecGt0 prec] [PrecLtEmax prec emax]
    (nan : { x : BinaryFloat prec emax // x.is_nan = true })
    (m : Mode) (mz e : Int) (szero : Bool) :
    SF2B nan (Flocq.binary_normalize prec emax m mz e szero)
      = BinaryFloat.binary_normalize (prec := prec) (emax := emax) m mz e szero := by
  have hv := (Flocq.binary_normalize_correct prec emax m mz e szero).1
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
    simp only [SF2B, dif_pos hv]

/-- The `BINORM` assertion of Coq's `Bfma_correct`: the property to be
    proved holds of `binary_normalize m mr er szero` whenever
    `F2R (mr, er)` is the exact result.  (Stated once, used three times.) -/
theorem Bfma_correct_binorm [PrecGt0 prec] [PrecLtEmax prec emax]
    (nan : { x : BinaryFloat prec emax // x.is_nan = true })
    (m : Mode) (res : ℝ) (szero : Bool) (mr er : Int)
    (E : F2R (⟨mr, er⟩ : FlocqFloat radix2) = res) :
    (if Rlt_bool |round radix2 (fexp prec emax) (round_mode m) res| (bpow radix2 (emax : Int)) then
      (SF2B nan (Flocq.binary_normalize prec emax m mr er szero)).B2R
          = round radix2 (fexp prec emax) (round_mode m) res ∧
        (SF2B nan (Flocq.binary_normalize prec emax m mr er szero)).is_finite = true ∧
        (SF2B nan (Flocq.binary_normalize prec emax m mr er szero)).Bsign =
          (match Rcompare res 0 with
           | .eq => szero | .lt => true | .gt => false)
    else
      (SF2B nan (Flocq.binary_normalize prec emax m mr er szero)).B2SF
          = binary_overflow prec emax m (Rlt_bool res 0)) := by
  rw [SF2B_binary_normalize]
  have h := BinaryFloat.binary_normalize_correct prec emax m mr er szero
  rw [E] at h
  exact h

/-- Coq `Binary.Bfma_correct` (l.1129) = `BinarySingleNaN.Bfma_correct`
    (l.2139) transported through `BSN2B`.  Adaptation: as for `BofZ_correct`
    (BSN.lean §11), the overflow branch is stated with `B2SF` instead of
    Coq's `B2FF`; Coq's `let res := …` is inlined. -/
theorem Bfma_correct [PrecGt0 prec] [PrecLtEmax prec emax]
    (fma_nan : BinaryFloat prec emax → BinaryFloat prec emax → BinaryFloat prec emax →
      { x : BinaryFloat prec emax // x.is_nan = true })
    (m : Mode) (x y z : BinaryFloat prec emax)
    (Fx : x.is_finite = true) (Fy : y.is_finite = true) (Fz : z.is_finite = true) :
    (if Rlt_bool |round radix2 (fexp prec emax) (round_mode m) (x.B2R * y.B2R + z.B2R)|
          (bpow radix2 (emax : Int)) then
      (Bfma fma_nan m x y z).B2R
          = round radix2 (fexp prec emax) (round_mode m) (x.B2R * y.B2R + z.B2R) ∧
        (Bfma fma_nan m x y z).is_finite = true ∧
        (Bfma fma_nan m x y z).Bsign =
          (match Rcompare (x.B2R * y.B2R + z.B2R) 0 with
           | .eq => Bfma_szero m x y z | .lt => true | .gt => false)
    else
      (Bfma fma_nan m x y z).B2SF
          = binary_overflow prec emax m (Rlt_bool (x.B2R * y.B2R + z.B2R) 0)) := by
  -- the `ADDZERO` assertion: one factor is zero, so the result is `z`
  -- (with the zero-sign rule when `z` is itself a zero)
  have ADDZERO : ∀ (v : BinaryFloat prec emax),
      (v = (match z with
        | .B754_zero _ => .B754_zero (Bfma_szero m x y z)
        | _ => z)) →
      x.B2R * y.B2R = 0 →
      (if Rlt_bool |round radix2 (fexp prec emax) (round_mode m) (x.B2R * y.B2R + z.B2R)|
            (bpow radix2 (emax : Int)) then
        v.B2R = round radix2 (fexp prec emax) (round_mode m) (x.B2R * y.B2R + z.B2R) ∧
          v.is_finite = true ∧
          v.Bsign =
            (match Rcompare (x.B2R * y.B2R + z.B2R) 0 with
             | .eq => Bfma_szero m x y z | .lt => true | .gt => false)
      else
        v.B2SF = binary_overflow prec emax m (Rlt_bool (x.B2R * y.B2R + z.B2R) 0)) := by
    intro v hv hxy
    rw [hxy, zero_add]
    cases z with
    | B754_nan _ _ _ => exact absurd Fz (by simp [is_finite])
    | B754_infinity _ => exact absurd Fz (by simp [is_finite])
    | B754_zero sz =>
      subst hv
      rw [B2R_zero, round_0, abs_zero,
        if_pos (by rw [Rlt_bool, decide_eq_true_eq]; exact bpow_gt_0 radix2 _),
        Rcompare_Eq rfl]
      exact ⟨rfl, rfl, rfl⟩
    | B754_finite sz mz ez hbz =>
      subst hv
      have hmz := Pos.toNat_pos mz
      rw [round_generic radix2 (fexp prec emax) (round_mode m) _ (generic_format_B2R _),
        if_pos (by rw [Rlt_bool, decide_eq_true_eq]; exact abs_B2R_lt_emax _)]
      refine ⟨rfl, rfl, ?_⟩
      rw [B2R_finite]
      cases sz
      · rw [Rcompare_Gt (F2R_gt_0 radix2 _
          (by simpa [cond_Zopp] using (by omega : (0:Int) < ((mz.toNat : Nat) : Int))))]
        rfl
      · rw [Rcompare_Lt (F2R_lt_0 radix2 _
          (by simpa [cond_Zopp] using (by omega : (0:Int) < ((mz.toNat : Nat) : Int))))]
        rfl
  cases x with
  | B754_nan _ _ _ => exact absurd Fx (by simp [is_finite])
  | B754_infinity _ => exact absurd Fx (by simp [is_finite])
  | B754_zero sx =>
    cases y with
    | B754_nan _ _ _ => exact absurd Fy (by simp [is_finite])
    | B754_infinity _ => exact absurd Fy (by simp [is_finite])
    | B754_zero sy =>
      refine ADDZERO _ ?_ (by rw [B2R_zero, zero_mul])
      cases z with
      | B754_nan _ _ _ => exact absurd Fz (by simp [is_finite])
      | B754_infinity _ => exact absurd Fz (by simp [is_finite])
      | B754_zero sz => rfl
      | B754_finite sz mz ez hbz => exact SF2B_B2SF _ (.B754_finite sz mz ez hbz) rfl
    | B754_finite sy my ey hby =>
      refine ADDZERO _ ?_ (by rw [B2R_zero, zero_mul])
      cases z with
      | B754_nan _ _ _ => exact absurd Fz (by simp [is_finite])
      | B754_infinity _ => exact absurd Fz (by simp [is_finite])
      | B754_zero sz => rfl
      | B754_finite sz mz ez hbz => exact SF2B_B2SF _ (.B754_finite sz mz ez hbz) rfl
  | B754_finite sx mx ex hbx =>
    cases y with
    | B754_nan _ _ _ => exact absurd Fy (by simp [is_finite])
    | B754_infinity _ => exact absurd Fy (by simp [is_finite])
    | B754_zero sy =>
      refine ADDZERO _ ?_ (by rw [B2R_zero, mul_zero])
      cases z with
      | B754_nan _ _ _ => exact absurd Fz (by simp [is_finite])
      | B754_infinity _ => exact absurd Fz (by simp [is_finite])
      | B754_zero sz => rfl
      | B754_finite sz mz ez hbz => exact SF2B_B2SF _ (.B754_finite sz mz ez hbz) rfl
    | B754_finite sy my ey hby =>
      cases z with
      | B754_nan _ _ _ => exact absurd Fz (by simp [is_finite])
      | B754_infinity _ => exact absurd Fz (by simp [is_finite])
      | B754_zero sz =>
        -- exact product, then one rounding
        have hsf : Bfma fma_nan m (.B754_finite sx mx ex hbx) (.B754_finite sy my ey hby)
              (.B754_zero sz)
            = SF2B (fma_nan _ _ _) (Flocq.binary_normalize prec emax m
                (Flocq.Fmult (cond_Zopp sx ((mx.toNat : Nat) : Int), ex)
                  (cond_Zopp sy ((my.toNat : Nat) : Int), ey)).1
                (Flocq.Fmult (cond_Zopp sx ((mx.toNat : Nat) : Int), ex)
                  (cond_Zopp sy ((my.toNat : Nat) : Int), ey)).2
                (Bfma_szero m (.B754_finite sx mx ex hbx) (.B754_finite sy my ey hby)
                  (.B754_zero sz))) := rfl
        rw [hsf, B2R_finite, B2R_finite, B2R_zero]
        apply Bfma_correct_binorm
        rw [F2R_Fmult, add_zero]
      | B754_finite sz mz ez hbz =>
        -- exact product and sum, then one rounding
        have hsf : Bfma fma_nan m (.B754_finite sx mx ex hbx) (.B754_finite sy my ey hby)
              (.B754_finite sz mz ez hbz)
            = SF2B (fma_nan _ _ _) (Flocq.binary_normalize prec emax m
                (Flocq.Fplus (Flocq.Fmult (cond_Zopp sx ((mx.toNat : Nat) : Int), ex)
                    (cond_Zopp sy ((my.toNat : Nat) : Int), ey))
                  (cond_Zopp sz ((mz.toNat : Nat) : Int), ez)).1
                (Flocq.Fplus (Flocq.Fmult (cond_Zopp sx ((mx.toNat : Nat) : Int), ex)
                    (cond_Zopp sy ((my.toNat : Nat) : Int), ey))
                  (cond_Zopp sz ((mz.toNat : Nat) : Int), ez)).2
                (Bfma_szero m (.B754_finite sx mx ex hbx) (.B754_finite sy my ey hby)
                  (.B754_finite sz mz ez hbz))) := rfl
        rw [hsf, B2R_finite, B2R_finite, B2R_finite]
        apply Bfma_correct_binorm
        rw [F2R_Fplus_Fmult]

/-! ## 4. A few values — Coq `BinarySingleNaN.v` l.2721–2830 -/

/-- Coq `BinarySingleNaN.Bone` (l.2723):
    `SF2B _ (proj1 (binary_round_correct mode_NE false 1 0))`.
    The kernel's `BofZ 1` is `binary_normalize mode_NE 1 0 false`, whose
    positive branch is exactly `binary_round mode_NE false 1 0` re-attached
    with its proof (`SF2B_binary_normalize`); so `Bone := BofZ 1`. -/
def Bone : BinaryFloat prec emax := BofZ 1

/-- `Bone` is Coq's `Bone` on the nose: its erasure is
    `binary_round mode_NE false 1 0` (Coq's `SF2B _ (proj1 (binary_round_correct …))`). -/
theorem B2SF_Bone [PrecGt0 prec] [PrecLtEmax prec emax] :
    (Bone : BinaryFloat prec emax).B2SF = binary_round prec emax .mode_NE false .xH 0 := by
  unfold Bone BofZ
  rw [B2SF_binary_normalize]
  unfold Flocq.binary_normalize
  rw [if_neg (by norm_num), if_pos (by norm_num)]
  have h1 : Pos.ofNat2 (1 : Int).toNat = .xH := by
    rw [show (1 : Int).toNat = 1 from rfl]
    unfold Pos.ofNat2
    rfl
  rw [h1]

/-- `1` is representable (Coq: the `generic_format_F2R` side goal inside
    `Bone_correct`). -/
theorem generic_format_1 [PrecGt0 prec] [PrecLtEmax prec emax] :
    generic_format radix2 (fexp prec emax) 1 := by
  have hp := PrecGt0.out (prec := prec)
  have hpe := PrecLtEmax.out (prec := prec) (emax := emax)
  have h := generic_format_bpow radix2 (fexp prec emax) 0 (by
    unfold fexp emin
    omega)
  rwa [show bpow radix2 (0 : Int) = 1 from zpow_zero _] at h

/-- Coq `BinarySingleNaN.Bone_correct` (l.2725) — together with the
    finiteness and sign facts that CompCert's `BofZ_correct` shape gives at
    the same time. -/
theorem Bone_spec [PrecGt0 prec] [PrecLtEmax prec emax] :
    (Bone : BinaryFloat prec emax).B2R = 1 ∧
      (Bone : BinaryFloat prec emax).is_finite = true ∧
      (Bone : BinaryFloat prec emax).Bsign = false := by
  have hp := PrecGt0.out (prec := prec)
  have hpe := PrecLtEmax.out (prec := prec) (emax := emax)
  have h := BofZ_correct prec emax 1
  rw [show (((1 : Int) : ℝ)) = 1 from Int.cast_one,
    round_generic radix2 (fexp prec emax) (round_mode .mode_NE) 1 generic_format_1,
    abs_one] at h
  rw [if_pos (by
    rw [Rlt_bool, decide_eq_true_eq, show (1 : ℝ) = bpow radix2 0 from (zpow_zero _).symm]
    exact bpow_lt radix2 (by omega))] at h
  unfold Bone
  exact ⟨h.1, h.2.1, by rw [h.2.2]; decide⟩

/-- Coq `BinarySingleNaN.Bone_correct` (l.2725). -/
theorem Bone_correct [PrecGt0 prec] [PrecLtEmax prec emax] :
    (Bone : BinaryFloat prec emax).B2R = 1 :=
  Bone_spec.1

/-- Coq `BinarySingleNaN.is_finite_strict_Bone` (l.2745). -/
theorem is_finite_strict_Bone [PrecGt0 prec] [PrecLtEmax prec emax] :
    (Bone : BinaryFloat prec emax).is_finite_strict = true :=
  is_finite_strict_B2R _ (by rw [Bone_correct]; exact one_ne_zero)

/-- Coq `BinarySingleNaN.is_nan_Bone` (l.2753). -/
theorem is_nan_Bone [PrecGt0 prec] [PrecLtEmax prec emax] :
    (Bone : BinaryFloat prec emax).is_nan = false :=
  not_nan_of_is_finite Bone_spec.2.1

/-- Coq `BinarySingleNaN.is_finite_Bone` (l.2761). -/
theorem is_finite_Bone [PrecGt0 prec] [PrecLtEmax prec emax] :
    (Bone : BinaryFloat prec emax).is_finite = true :=
  Bone_spec.2.1

/-- Coq `BinarySingleNaN.Bsign_Bone` (l.2768). -/
theorem Bsign_Bone [PrecGt0 prec] [PrecLtEmax prec emax] :
    (Bone : BinaryFloat prec emax).Bsign = false :=
  Bone_spec.2.2

/-- Coq `BinarySingleNaN.Bmax_float_proof` (l.2782).  Adaptation: Coq's
    mantissa `shift_pos (Z.to_pos prec) 1 - 1` is the kernel's
    `Pos.ofNat2 (2 ^ prec - 1)` (as in `binary_overflow`), and the proof is
    exactly the finite branch of wave 1's `binary_overflow_correct`. -/
theorem Bmax_float_proof [PrecGt0 prec] [PrecLtEmax prec emax] :
    bounded prec emax (Pos.ofNat2 (2 ^ prec - 1)) ((emax : Int) - (prec : Int)) = true := by
  have h := binary_overflow_correct prec emax .mode_ZR false
  simpa [binary_overflow, overflow_to_inf, SpecFloat.valid_binary] using h

/-- Coq `BinarySingleNaN.Bmax_float` (l.2816) / `Binary.Bmax_float`: the
    largest finite float, `(2^prec - 1) · 2^(emax - prec)`. -/
def Bmax_float [PrecGt0 prec] [PrecLtEmax prec emax] : BinaryFloat prec emax :=
  .B754_finite false (Pos.ofNat2 (2 ^ prec - 1)) ((emax : Int) - (prec : Int)) Bmax_float_proof

/-- `Bmax_float` is the finite overflow value of every mode that does not
    overflow to infinity (Lean-only sanity check tying it to `binary_overflow`). -/
theorem B2SF_Bmax_float [PrecGt0 prec] [PrecLtEmax prec emax] :
    (Bmax_float : BinaryFloat prec emax).B2SF = binary_overflow prec emax .mode_ZR false := rfl

/-- Coq `BinarySingleNaN.Bnormfr_mantissa` (l.2822) via stdlib
    `SFnormfr_mantissa`: the mantissa of a float in `[1/2, 1)`, or `0`.
    Adaptation: Coq returns an `N` (`N.pos m` / `N0`); here a `Nat`
    (`m.toNat` / `0`). -/
def Bnormfr_mantissa (x : BinaryFloat prec emax) : Nat :=
  match x with
  | .B754_finite _ m e _ => if e = -(prec : Int) then m.toNat else 0
  | _ => 0

/-- Coq `BinarySingleNaN.Bnormfr_mantissa_correct` (l.2824). -/
theorem Bnormfr_mantissa_correct [PrecGt0 prec] [PrecLtEmax prec emax]
    (x : BinaryFloat prec emax) (Hx : (1 : ℝ) / 2 ≤ |x.B2R| ∧ |x.B2R| < 1) :
    (match x with
     | .B754_finite _ m e _ =>
        Bnormfr_mantissa x = m.toNat ∧
          ((m.digits2.toNat : Nat) : Int) = (prec : Int) ∧ e = -(prec : Int)
     | _ => False) := by
  have hp := PrecGt0.out (prec := prec)
  have hpe := PrecLtEmax.out (prec := prec) (emax := emax)
  cases x with
  | B754_zero s => rw [B2R_zero, abs_zero] at Hx; linarith [Hx.1]
  | B754_infinity s => rw [B2R_infinity, abs_zero] at Hx; linarith [Hx.1]
  | B754_nan s pl hp => rw [B2R_nan, abs_zero] at Hx; linarith [Hx.1]
  | B754_finite s m e hb =>
    have hm := Pos.toNat_pos m
    have hd := Pos.toNat_pos m.digits2
    rw [B2R_finite, ← F2R_Zabs, abs_cond_Zopp,
      abs_of_nonneg (by omega : (0:Int) ≤ ((m.toNat : Nat) : Int))] at Hx
    -- `mag` of the value is `0`
    have hmag : mag radix2 (F2R (⟨((m.toNat : Nat) : Int), e⟩ : FlocqFloat radix2)) = 0 := by
      apply mag_unique_pos
      rw [show bpow radix2 ((0 : Int) - 1) = 1 / 2 by
            show ((2 : ℝ)) ^ ((0 : Int) - 1) = 1 / 2
            norm_num,
        show bpow radix2 (0 : Int) = 1 from zpow_zero _]
      exact Hx
    rw [mag_F2R_digits2] at hmag
    obtain ⟨hc, _⟩ := (bounded_iff prec emax m e).mp hb
    unfold fexp emin at hc
    have he : e = -(prec : Int) := by omega
    refine ⟨?_, by omega, he⟩
    simp only [Bnormfr_mantissa, he, if_true]

end BinaryFloat

end

end LCC.Flocq
