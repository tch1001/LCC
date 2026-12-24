/- Conversions from double precision to 64-bit integers. Numbers out of range
   have no value in CompCert, so that nothing is said about them. -/
import LCC.ARM.Machine.LongDivision
import LCC.ARM.Machine.Conversions
import LCC.ARM.Machine.Truncation
import LCC.Flocq.Reals.BSN_Compare

namespace LCC.ARM.A32
open LCC.Flocq LCC.Flocq.BinaryFloat

variable {t : Target} {l : List Item} {s : MState} {Q : MState → Prop}

theorem getS_two : s.getS 2#5 = low (s.d 1#4) := by
  rw [MState.getS, show parts 4 1 2#5 = (1, 0) by decide]; rfl

theorem holds_mi (f : Flags) : holds 4#4 f = f.n := by
  simp only [holds]; rfl

/-- 2^-32 -/
theorem inverse : (dbl (join 0x3DF00000#32 0#32)).B2R = (2 : ℝ) ^ (-32 : Int) ∧ (dbl (join 0x3DF00000#32 0#32)).is_finite = true := by
  let x : Float := .B754_finite false (Pos.iterXO 52 .xH) (-84) (by decide)
  have : Float.to_bits x = join 0x3DF00000#32 0#32 := by decide +kernel
  rw [dbl, ← this, Float.of_to_bits]
  refine ⟨?_, rfl⟩
  show F2R (⟨cond_Zopp false (((Pos.iterXO 52 .xH).toNat : Nat) : Int), -84⟩ : FlocqFloat radix2) = _
  rw [F2R, show (((Pos.iterXO 52 .xH).toNat : Nat) : Int) = 2 ^ 52 by decide +kernel]
  show (((2 : Int) ^ 52 : Int) : ℝ) * ((2 : Int) : ℝ) ^ (-84 : Int) = _
  norm_num

theorem intu_of {w : BitVec 64} {n : Int} (h : ZofB (dbl w) = some n) (n0 : 0 ≤ n) (n1 : n < 4294967296) :
    intOfDouble true w = BitVec.ofInt 32 n := by
  have : Float.to_intu (dbl w) = some (BitVec.ofInt 32 n) := by
    rw [Float.to_intu, ZofB_range_intro _ 0 I32.max_unsigned _ h n0 (by show _ ≤ (4294967295 : Int); omega)]; rfl
  simp only [intOfDouble, if_true, this, Option.getD_some]

theorem join_parts {z : Int} (h : 0 ≤ z) (h' : z < 18446744073709551616) :
    join (BitVec.ofInt 32 (z / 4294967296)) (BitVec.ofInt 32 (z % 4294967296)) = I64.repr z := by
  apply BitVec.eq_of_toNat_eq
  rw [join_toNat, I64.repr, BitVec.toNat_ofInt, BitVec.toNat_ofInt, BitVec.toNat_ofInt]
  omega

theorem times32 {q : Int} (h : 0 ≤ q) (h' : q < 4294967296) :
    Target.fp64.mul t (dbl (Float.to_bits (Float.of_intu (BitVec.ofInt 32 q)))) (dbl (join 0x41F00000#32 0#32)) = BofZ (q * 4294967296) := by
  have value : I32.unsigned (BitVec.ofInt 32 q) = q := by rw [I32.unsigned, BitVec.toNat_ofInt]; omega
  rw [dbl, Float.of_to_bits, two32, Float.of_intu, value, Target.Format.mul]
  exact BofZ_mult _ _ _ (Flocq.integer_representable_n 53 1024 _ ⟨by norm_num; omega, by norm_num; omega⟩)
    (integer_representable_2p 53 1024 32 (by norm_num)) (by norm_num)

theorem range_bounds {x : Float} {a b z : Int} (h : ZofB_range x a b = some z) : a ≤ z ∧ z ≤ b := by
  unfold ZofB_range at h
  split at h
  · cases h
  · split at h <;> cases h
    rename_i ok
    simpa using ok

/-- The integer part of a number in D0 that is not negative. -/
theorem truncate_after (h : ∀ s', (∀ r : Reg, r ∈ [2, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14] → s'.x r = s.x r) → (∀ r : Reg, 8 ≤ r.toNat → s'.d r = s.d r) →
      (∀ z, ZofB_range (dbl (s.d 0)) 0 18446744073709551615 = some z → join (s'.x 1) (s'.x 0) = I64.repr z) → After t l s' Q) :
    After t (truncate ++ l) s Q := by
  unfold truncate
  simp only [List.cons_append, List.nil_append]
  execute [putS_two, getS_two, getS_zero, MState.setS, fp1, fp2Double]
  refine h _ (fun r hr => ?_) (fun r hr => ?_) fun z hz => ?_
  · have : r ≠ 0#4 ∧ r ≠ 1#4 ∧ r ≠ 3#4 ∧ r ≠ 12#4 := by revert r; decide
    simp only [upd_at, this.1, this.2.1, this.2.2.1, this.2.2.2, if_false]
  · have : r ≠ 0#4 ∧ r ≠ 1#4 ∧ r ≠ 2#4 := ⟨by rintro rfl; contradiction, by rintro rfl; contradiction, by rintro rfl; contradiction⟩
    simp only [upd_at, this.1, this.2.1, this.2.2, if_false]
  · obtain ⟨z0, z1⟩ := range_bounds hz
    have hi : intOfDouble true (Float.to_bits (Target.fp64.mul t (dbl (s.d 0#4)) (dbl (join 0x3DF00000#32 0#32)))) = BitVec.ofInt 32 (z / 4294967296) :=
      intu_of (by rw [dbl, Float.of_to_bits]; exact truncate_high _ hz inverse.1 inverse.2) (by omega) (by omega)
    have lo : intOfDouble true (Float.to_bits (Target.fp64.sub t (dbl (s.d 0#4)) (BofZ (z / 4294967296 * 4294967296)))) =
        BitVec.ofInt 32 (z % 4294967296) :=
      intu_of (by rw [dbl, Float.of_to_bits]; exact truncate_low _ hz) (by omega) (by omega)
    rw [hi, times32 (by omega) (by omega), show ∀ x : Float, dbl (Float.to_bits x) = x from Float.of_to_bits, lo]
    exact join_parts z0 (by omega)

theorem magnitudeOf_after (h : ∀ s', (∀ r : Reg, r ∈ [4, 5, 6, 7, 8, 9, 10, 11, 13, 14] → s'.x r = s.x r) → (∀ r : Reg, 8 ≤ r.toNat → s'.d r = s.d r) →
      dbl (s'.d 0) = Float.abs (dbl (s.d 0)) → (s'.x 2).msb = (Float.compare (dbl (s.d 0)) Float.zero == some .lt) → After t l s' Q) :
    After t (magnitudeOf ++ l) s Q := by
  unfold magnitudeOf
  simp only [List.cons_append, List.nil_append]
  execute [fp1, holds_mi]
  refine h _ (fun r hr => ?_) (fun r hr => ?_) ?_ ?_
  · have : r ≠ 2#4 ∧ r ≠ 12#4 := by revert r; decide
    simp only [upd_at, this.1, this.2, if_false]
  · have : r ≠ 0#4 := by rintro rfl; contradiction
    simp only [upd_at, this, if_false]
  · exact Float.of_to_bits (Float.abs (dbl (s.d 0)))
  · change (if (compareFlags (Float.compare (dbl (s.d 0#4)) Float.zero)).n = true then 0x80000000#32 else 0#32).msb =
      (Float.compare (dbl (s.d 0#4)) Float.zero == some .lt)
    generalize Float.compare (dbl (s.d 0#4)) Float.zero = c
    rcases c with _ | _ | _ | _ <;> rfl

theorem abs_range {x : Float} {z : Int} (h : ZofB_range x (-9223372036854775808) 9223372036854775807 = some z) :
    ZofB_range (Float.abs x) 0 18446744073709551615 = some |z| ∧ ((Float.compare x Float.zero == some .lt) = true → z ≤ 0) ∧
      ((Float.compare x Float.zero == some .lt) = false → 0 ≤ z) := by
  haveI : PrecGt0 53 := ⟨by decide⟩
  haveI : PrecLtEmax 53 1024 := ⟨by decide⟩
  rw [ZofB_range_correct] at h
  split at h <;> cases h
  rename_i ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨fx, z0⟩, z1⟩ := ok
  have cmp : Float.compare x Float.zero = some (Rcompare x.B2R 0) := by
    have := Bcompare_correct x Float.zero fx rfl
    rw [show Float.zero.B2R = 0 from rfl] at this
    exact this
  refine ⟨?_, fun h => ?_, fun h => ?_⟩
  · rw [Float.abs, ZofB_range_correct, is_finite_Babs, B2R_Babs, Ztrunc_abs, fx]
    have a0 := abs_nonneg (Ztrunc x.B2R)
    have a1 : |Ztrunc x.B2R| ≤ 18446744073709551615 := by rw [abs_le]; omega
    simp [a0, a1]
  all_goals rw [cmp] at h; unfold Rcompare at h
  · split at h
    · rename_i lt
      have := Ztrunc_le lt.le
      rwa [show (0 : ℝ) = ((0 : Int) : ℝ) by norm_num, Ztrunc_IZR] at this
    · split at h <;> cases h
  · split at h
    · cases h
    · rename_i ge
      have := Ztrunc_le (not_lt.mp ge)
      rwa [show (0 : ℝ) = ((0 : Int) : ℝ) by norm_num, Ztrunc_IZR] at this

theorem doubleToLong_does (soft signed : Bool) : Does t (doubleToLong soft signed ++ [ret]) ((doubleToLong soft signed).length + 1) fun s s' =>
    ∀ x w, (if soft then join (s.x 1) (s.x 0) else s.d 0) = Float.to_bits x → (if signed then Float.to_long x else Float.to_longu x) = some w →
      join (s'.x 1) (s'.x 0) = w := by
  refine Does.straight (by cases soft <;> cases signed <;> decide) fun s => ?_
  have start : ∀ {Q : MState → Prop} {l}, (∀ s', s'.x = s.x → (∀ r : Reg, 8 ≤ r.toNat → s'.d r = s.d r) →
        s'.d 0 = (if soft then join (s.x 1) (s.x 0) else s.d 0) → After t l s' Q) →
      After t ((if soft then [always (.core2 false 0 1 0)] else []) ++ l) s Q := by
    intro Q l h
    cases soft
    · exact h _ rfl (fun _ _ => rfl) rfl
    · simp only [if_true, List.cons_append, List.nil_append]
      execute [After.nil]
      refine h _ rfl (fun r hr => ?_) rfl
      exact if_neg (by rintro rfl; contradiction)
  unfold doubleToLong
  refine start fun s₁ x₁ d₁ e₁ => ?_
  cases signed
  · rw [← List.append_nil (if false = true then _ else truncate)]
    refine truncate_after fun s' x' d' value => After.nil.mpr ⟨?_, fun r hr => ?_, fun r hr => ?_, fun pc x w hx hw => ?_⟩
    · rw [x' _ (by decide), x₁]
    · rw [x' r (by revert r; decide), x₁]
    · rw [d' r hr, d₁ r hr]
    · obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp hw
      exact value z (by rw [e₁, hx, dbl, Float.of_to_bits]; exact hz)
  · simp only [if_true, List.append_assoc]
    refine magnitudeOf_after fun s₂ x₂ d₂ e₂ sign => truncate_after fun s₃ x₃ d₃ value => negate_result.imp fun s' ⟨v, d', x'⟩ => ⟨?_, fun r hr => ?_, fun r hr => ?_,
      fun pc x w hx hw => ?_⟩
    · rw [x' _ (by decide), x₃ _ (by decide), x₂ _ (by decide), x₁]
    · rw [x' r (by revert r; decide), x₃ r (by revert r; decide), x₂ r (by revert r; decide), x₁]
    · rw [d', d₃ r hr, d₂ r hr, d₁ r hr]
    · obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp hw
      have same : dbl (s₁.d 0) = x := by rw [e₁, hx, dbl, Float.of_to_bits]
      obtain ⟨range, neg, pos⟩ := abs_range hz
      have value := value _ (by rw [e₂, same]; exact range)
      change join (s'.x 1) (s'.x 0) = I64.repr z
      rw [v, x₃ 2 (by decide), sign, same, value]
      cases c : Float.compare x Float.zero == some .lt
      · simp only [Bool.false_eq_true, if_false]
        rw [abs_of_nonneg (pos c)]
      · simp only [if_true]
        rw [abs_of_nonpos (neg c), I64.repr, I64.repr, BitVec.ofInt_neg, BitVec.neg_neg]

end LCC.ARM.A32
