/- Conversions from 64-bit integers to floating point. Both halves are
   converted exactly to double precision. The sum is rounded once.

   A second rounding, to single precision, could give a wrong result. As in
   CompCert's runtime library, integers of more than 53 bits first get their
   low 11 bits replaced by one that is set if any of them was. -/
import LCC.ARM.Machine.Products
import LCC.ARM.Machine.Shifts
import LCC.Lib.Floats_reals

namespace LCC.ARM.A32
open LCC.Flocq LCC.Flocq.BinaryFloat

variable {t : Target} {l : List Item} {s : MState} {Q : MState → Prop}

/-! ## The sum of the halves -/

/-- The value of a 64-bit integer in double precision. -/
def doubleOf (signed : Bool) (n : Int64) : Float := if signed then Float.of_long n else Float.of_longu n

theorem two32 : dbl (join 0x41F00000#32 0#32) = BofZ (2 ^ 32) := by
  have : Float.to_bits (BofZ (2 ^ 32)) = join 0x41F00000#32 0#32 := by decide +kernel
  rw [dbl, ← this, Float.of_to_bits]

theorem halves (signed : Bool) (h l : BitVec 32) :
    Target.fp64.add t (Target.fp64.mul t (if signed then Float.of_int h else Float.of_intu h) (BofZ (2 ^ 32))) (Float.of_intu l) =
      doubleOf signed (join h l) := by
  have e₁ : I64.hiword (join h l) = h := high_join h l
  have e₂ : I64.loword (join h l) = l := low_join h l
  have hl := I32.unsigned_range l
  have p53 : (2 : Int) ^ 53 = 9007199254740992 := by norm_num
  have p32 : (2 : Int) ^ 32 = 4294967296 := by norm_num
  simp only [I32.modulus] at hl
  have rl : integer_representable 53 1024 (I32.unsigned l) := Flocq.integer_representable_n 53 1024 _ ⟨by rw [p53]; omega, by rw [p53]; omega⟩
  cases signed
  · have hh := I32.unsigned_range h
    simp only [I32.modulus] at hh
    have value := I64.ofwords_add' (I64.loword (join h l)) (I64.hiword (join h l))
    rw [I64.ofwords_recompose, e₁, e₂] at value
    simp only [Bool.false_eq_true, if_false, doubleOf, Float.of_longu, Float.of_intu, Target.Format.add, Target.Format.mul]
    rw [BofZ_mult _ _ _ (Flocq.integer_representable_n 53 1024 _ ⟨by rw [p53]; omega, by rw [p53]; omega⟩)
        (integer_representable_2p 53 1024 32 (by norm_num)) (by norm_num),
      BofZ_plus _ _ _ (integer_representable_n2p 53 1024 _ 32 ⟨by rw [p53]; omega, by rw [p53]; omega⟩ (by norm_num)) rl, value]
  · have hh := I32.signed_range h
    simp only [I32.min_signed, I32.max_signed] at hh
    have value := I64.ofwords_add'' (join h l)
    rw [e₁, e₂] at value
    simp only [if_true, doubleOf, Float.of_long, Float.of_int, Float.of_intu, Target.Format.add, Target.Format.mul]
    rw [BofZ_mult _ _ _ (Flocq.integer_representable_n 53 1024 _ ⟨by rw [p53]; omega, by rw [p53]; omega⟩)
        (integer_representable_2p 53 1024 32 (by norm_num)) (by norm_num),
      BofZ_plus _ _ _ (integer_representable_n2p 53 1024 _ 32 ⟨by rw [p53]; omega, by rw [p53]; omega⟩ (by norm_num)) rl, value]

theorem putS_zero (v : BitVec 32) : s.putS 0#5 v = s.setS 0#4 v := by
  rw [MState.putS, show parts 4 1 0#5 = (0, 0) by decide]; rfl
theorem putS_two (v : BitVec 32) : s.putS 2#5 v = s.setS 1#4 v := by
  rw [MState.putS, show parts 4 1 2#5 = (1, 0) by decide]; rfl
theorem getS_zero : s.getS 0#5 = low (s.d 0#4) := by
  rw [MState.getS, show parts 4 1 0#5 = (0, 0) by decide]; rfl

theorem toDouble_after {signed : Bool} (h : ∀ s', (∀ r : Reg, r ≠ 3#4 → r ≠ 12#4 → s'.x r = s.x r) → (∀ r : Reg, 8 ≤ r.toNat → s'.d r = s.d r) →
      s'.d 0 = Float.to_bits (doubleOf signed (join (s.x 1) (s.x 0))) → After t l s' Q) :
    After t (toDouble signed ++ l) s Q := by
  have sum := halves (t := t) signed (s.x 1) (s.x 0)
  unfold toDouble
  simp only [List.cons_append, List.nil_append]
  cases signed <;>
  · simp only [Bool.false_eq_true, if_false, if_true] at sum ⊢
    execute [putS_zero, putS_two, MState.setS, fp1, fp2Double]
    refine h _ (fun r h₃ h₁₂ => ?_) (fun r hr => ?_) ?_
    · simp only [upd_at, h₃, h₁₂, if_false]
    · have : r ≠ 0#4 ∧ r ≠ 1#4 ∧ r ≠ 2#4 := ⟨by rintro rfl; contradiction, by rintro rfl; contradiction, by rintro rfl; contradiction⟩
      simp only [upd_at, this.1, this.2.1, this.2.2, if_false]
    · rw [← sum, ← two32]
      simp only [upd_at, dbl, Float.of_to_bits]
      exact if_pos rfl

/-! ## Rounding once -/

/-- The integer with its low 11 bits replaced. -/
def nudged (n : Int64) : Int64 := I64.and (I64.or n (I64.add (I64.and n (I64.repr 2047)) (I64.repr 2047))) (I64.repr (-2048))

private theorem ones (n i : Nat) (h : i < n) : (BitVec.ofNat n 2047).getLsbD i = decide (i < 11) := by
  rw [BitVec.getLsbD_ofNat, show (2047 : Nat) = 2 ^ 11 - 1 from rfl, Nat.testBit_two_pow_sub_one]
  simp [h]

theorem nudged_words (h l : BitVec 32) : join h ((l ||| (l <<< 21 >>> 21 + 2048 - 1)) >>> 11 <<< 11) = nudged (join h l) := by
  have small : l <<< 21 >>> 21 = l &&& 2047 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and]
    rw [show (2047 : BitVec 32) = BitVec.ofNat 32 2047 from rfl, ones 32 i hi]
    by_cases h : i < 11
    · simp [h, show 21 + i < 32 by omega, show ¬ 21 + i < 21 by omega]
    · simp [h, show ¬ 21 + i < 32 by omega]
  have clear : ∀ w : BitVec 32, w >>> 11 <<< 11 = w &&& 0xFFFFF800 := by
    intro w
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [show (0xFFFFF800 : BitVec 32) = ~~~ (BitVec.ofNat 32 2047) by decide]
    simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and, BitVec.getLsbD_not, ones 32 i hi]
    by_cases h : i < 11
    · simp [h]
    · simp [h, hi, show 11 + (i - 11) = i by omega]
  have pieces : ∀ (a b c d : BitVec 32), join a b &&& join c d = join (a &&& c) (b &&& d) ∧ join a b ||| join c d = join (a ||| c) (b ||| d) := by
    intro a b c d
    constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro i _ <;> simp only [join_bit, BitVec.getLsbD_and, BitVec.getLsbD_or] <;> split <;> rfl
  have add : I64.add (join 0 (l &&& 2047)) (join 0 2047) = join 0 ((l &&& 2047) + 2047) := by
    have : (l &&& 2047).toNat ≤ 2047 := by rw [BitVec.toNat_and]; exact Nat.and_le_right
    have e : (2047 : BitVec 32).toNat = 2047 := rfl
    apply BitVec.eq_of_toNat_eq
    rw [I64.add, BitVec.toNat_add, join_toNat, join_toNat, join_toNat, BitVec.toNat_add, e]
    simp only [BitVec.ofNat_eq_ofNat, BitVec.toNat_ofNat] at *
    omega
  rw [nudged, show I64.repr 2047 = join 0 2047 by decide, show I64.repr (-2048) = join 0xFFFFFFFF 0xFFFFF800 by decide]
  simp only [I64.and, I64.or]
  rw [(pieces _ _ _ _).1, show h &&& 0 = 0 by simp, add, (pieces _ _ _ _).2, (pieces _ _ _ _).1, clear, small]
  have top : (h ||| 0) &&& 0xFFFFFFFF = h := by
    rw [show (0xFFFFFFFF : BitVec 32) = BitVec.allOnes 32 by decide, BitVec.and_allOnes]; exact BitVec.or_zero
  have amount : (l &&& 2047) + 2048 - 1 = (l &&& 2047) + 2047 := by rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
  rw [top, amount]

theorem to_single_target {x : Float} (h : x.is_nan = false) : t.to_single x = Float32'.of_double x := by
  cases x <;> first | rfl | contradiction

theorem doubleOf_number (signed : Bool) (n : Int64) : (doubleOf signed n).is_nan = false := by
  have number : ∀ z : Int, (BofZ (prec := 53) (emax := 1024) z).is_nan = false := by
    intro z
    have h := BofZ_correct 53 1024 z
    split at h
    · exact is_nan_eq_false_of_is_finite _ h.2.1
    · cases e : BofZ (prec := 53) (emax := 1024) z with
      | B754_nan => rw [e] at h; cases h
      | _ => rfl
  cases signed <;> exact number _

/-- The value of a 64-bit integer in single precision. -/
def singleOf (signed : Bool) (n : Int64) : Float32' := if signed then Float32'.of_long n else Float32'.of_longu n

/-- Whether an integer needs more than 53 bits, from its high word. -/
def long (signed : Bool) (h : BitVec 32) : Bool :=
  if signed then decide (2 ≤ (h.sshiftRight 21 + 1).toNat) else decide (1 ≤ (h >>> 21).toNat)

theorem singleOf_long (signed : Bool) (h l : BitVec 32) :
    t.to_single (doubleOf signed (if long signed h then nudged (join h l) else join h l)) = singleOf signed (join h l) := by
  rw [to_single_target (doubleOf_number _ _)]
  have hl := l.isLt
  have hh := h.isLt
  cases signed
  · have value : I64.unsigned (join h l) = h.toNat * 4294967296 + l.toNat := by rw [I64.unsigned, join_toNat]; push_cast; rfl
    have shifted : (h >>> 21).toNat = h.toNat / 2097152 := by rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    simp only [long, singleOf, doubleOf, Bool.false_eq_true, if_false, shifted, decide_eq_true_eq]
    split
    · exact (Float32'.of_longu_double_2 _ (by rw [value]; norm_num; omega)).symm
    · exact (Float32'.of_longu_double_1 _ (by rw [value]; norm_num; omega)).symm
  · have value := I64.ofwords_add'' (join h l)
    rw [show I64.hiword (join h l) = h from high_join h l, show I64.loword (join h l) = l from low_join h l] at value
    have shifted : (h.sshiftRight 21).toInt = h.toInt / 2097152 := by rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]; rfl
    have range := I32.signed_range h
    simp only [I32.min_signed, I32.max_signed, I32.signed] at range
    simp only [I32.signed, I32.unsigned] at value
    have plus : ((h.sshiftRight 21 + 1).toNat : Int) = (h.toInt / 2097152 + 1) % 4294967296 := by
      rw [← shifted, BitVec.toNat_add, BitVec.toInt_eq_toNat_cond]
      have := (h.sshiftRight 21).isLt
      simp only [BitVec.ofNat_eq_ofNat, BitVec.toNat_ofNat]
      split <;> omega
    have big : 2 ≤ (h.sshiftRight 21 + 1).toNat ↔ (1 ≤ h.toInt / 2097152 ∨ h.toInt / 2097152 ≤ -2) := by omega
    simp only [long, singleOf, doubleOf, if_true, big, decide_eq_true_eq]
    split
    · exact (Float32'.of_long_double_2 _ (by rw [value]; rw [le_abs]; norm_num; omega)).symm
    · exact (Float32'.of_long_double_1 _ (by rw [value]; rw [abs_le]; norm_num; omega)).symm

theorem nudge_after {signed : Bool} (h : ∀ s', (∀ r : Reg, r ≠ 0#4 → r ≠ 2#4 → r ≠ 3#4 → s'.x r = s.x r) → s'.d = s.d →
      join (s'.x 1) (s'.x 0) = (if long signed (s.x 1) then nudged (join (s.x 1) (s.x 0)) else join (s.x 1) (s.x 0)) → After t l s' Q) :
    After t (nudge signed ++ l) s Q := by
  have words := nudged_words (s.x 1) (s.x 0)
  unfold nudge
  simp only [List.cons_append, List.nil_append]
  cases signed <;>
  · simp only [Bool.false_eq_true, if_false, if_true] at *
    execute [After.move]
    refine h _ (fun r h₀ h₂ h₃ => ?_) rfl ?_
    · simp only [upd_at, h₀, h₂, h₃, if_false]
    · change join (s.x 1) (if _ then ((s.x 0 ||| s.x 0 <<< 21 >>> 21 + 2048 - 1) >>> 11 <<< 11) else s.x 0) = _
      rw [apply_ite (join (s.x 1) ·), words]
      simp [long]

/-! ## The functions -/

theorem longToDouble_does (signed : Bool) : Does t (longToDouble signed ++ [ret]) ((longToDouble signed).length + 1) fun s s' =>
    s'.d 0 = Float.to_bits (doubleOf signed (join (s.x 1) (s.x 0))) ∧ join (s'.x 1) (s'.x 0) = Float.to_bits (doubleOf signed (join (s.x 1) (s.x 0))) := by
  refine Does.straight (by cases signed <;> decide) fun s => ?_
  rw [longToDouble]
  refine toDouble_after fun s' hx hd h₀ => ?_
  execute [After.nil]
  refine ⟨hx _ (by decide) (by decide), ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hd, h₀, ?_⟩
  case refine_10 => rw [join_halves]; exact h₀
  all_goals exact hx _ (by decide) (by decide)

theorem longToSingle_does (signed : Bool) : Does t (longToSingle signed ++ [ret]) ((longToSingle signed).length + 1) fun s s' =>
    low (s'.d 0) = Float32'.to_bits (singleOf signed (join (s.x 1) (s.x 0))) ∧ s'.x 0 = Float32'.to_bits (singleOf signed (join (s.x 1) (s.x 0))) := by
  refine Does.straight (by cases signed <;> decide) fun s => ?_
  rw [longToSingle, List.append_assoc]
  refine nudge_after fun s₁ hx₁ hd₁ value => toDouble_after fun s' hx hd h₀ => ?_
  rw [show s₁.x 1 = s.x 1 from hx₁ _ (by decide) (by decide) (by decide)] at value h₀
  rw [value] at h₀
  have single : (fp1 t .cvt true 0 0 s') = s'.setS 0 (Float32'.to_bits (singleOf signed (join (s.x 1) (s.x 0)))) := by
    rw [fp1, ← singleOf_long (t := t), h₀, dbl, Float.of_to_bits]; rfl
  have x' : ∀ r : Reg, r ∈ [4, 5, 6, 7, 8, 9, 10, 11, 13, 14] → s'.x r = s.x r := by
    intro r hr
    rw [hx r (by rintro rfl; revert hr; decide) (by rintro rfl; revert hr; decide),
      hx₁ r (by rintro rfl; revert hr; decide) (by rintro rfl; revert hr; decide) (by rintro rfl; revert hr; decide)]
  rw [After.always]
  refine ⟨_, congrArg some (congrArg MState.next single), ?_⟩
  execute [getS_zero, MState.setS]
  refine ⟨x' _ (by decide), ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun r hr => ?_⟩
  case refine_10 =>
    rw [if_neg (by rintro rfl; revert hr; decide), hd r hr, hd₁]
  all_goals exact x' _ (by decide)

end LCC.ARM.A32
