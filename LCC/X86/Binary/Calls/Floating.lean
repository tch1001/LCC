/- The scalar SSE2 operations of the machine compute the results of Asm on
   registers which hold the IEEE encodings of the operands. -/
import LCC.X86.Binary.Calls.Arith

namespace LCC.Binary.Calls

open Asm

@[simp] theorem Rel.float {w f x} : Rel w (.Vfloat f) x ↔ x = Float.to_bits f := Iff.rfl
@[simp] theorem Rel.single {w f x} : Rel w (.Vsingle f) x ↔ low x = Float32'.to_bits f := Iff.rfl

theorem low_single (x : Word) (v : Int32) : low (Calls.single x v) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [low, Calls.single, BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  simp [hi, show i < 64 by omega]

/-! ## The sign bit -/

private theorem sign_bit {n r : Nat} (hr : r < 2^n) :
    BitVec.ofNat (n+1) (2^n + r) = BitVec.ofNat (n+1) r ^^^ BitVec.ofNat (n+1) (2^n) := by
  have two : 2^(n+1) = 2 * 2^n := Nat.pow_succ'
  have pos : 0 < 2^n := Nat.two_pow_pos n
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_xor, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, Nat.testBit_two_pow]
  rcases Nat.lt_trichotomy i n with h | h | h
  · rw [Nat.testBit_two_pow_add_gt h, decide_eq_false (by omega), Bool.xor_false]
  · subst i
    rw [Nat.testBit_two_pow_add_eq, decide_eq_true rfl, Bool.xor_true]
  · have le : 2^(n+1) ≤ 2^i := Nat.pow_le_pow_right (by decide) h
    rw [Nat.testBit_lt_two_pow (show 2^n + r < 2^i by omega), Nat.testBit_lt_two_pow (show r < 2^i by omega),
      decide_eq_false (by omega)]
    rfl

private theorem clear_bit {n r : Nat} (hr : r < 2^n) :
    BitVec.ofNat (n+1) (2^n + r) &&& BitVec.ofNat (n+1) (2^n-1) = BitVec.ofNat (n+1) r ∧
      BitVec.ofNat (n+1) r &&& BitVec.ofNat (n+1) (2^n-1) = BitVec.ofNat (n+1) r := by
  have two : 2^(n+1) = 2 * 2^n := Nat.pow_succ'
  constructor <;> apply BitVec.eq_of_toNat_eq <;> simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
  · rw [Nat.mod_eq_of_lt (show 2^n + r < _ by omega), Nat.mod_eq_of_lt (show 2^n-1 < _ by omega),
      Nat.mod_eq_of_lt (show r < _ by omega), Nat.and_two_pow_sub_one_eq_mod, Nat.add_mod_left, Nat.mod_eq_of_lt hr]
  · rw [Nat.mod_eq_of_lt (show 2^n-1 < _ by omega), Nat.mod_eq_of_lt (show r < _ by omega),
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hr]

open Flocq in
/-- A number with a given sign: only the first bit depends on it. -/
private structure Signed (mw ew : Nat) (g : Bool → BinaryFloat (mw+1) (2^(ew-1))) (r : Nat) : Prop where
  small : r < 2^(mw+ew)
  bits : ∀ s, bits_of_binary_float mw ew (g s) = (((if s then 2^(mw+ew) else 0) + r : Nat) : Int)

open Flocq in
private theorem signed_of {mw ew : Nat} (hm : 0 < mw) (he : 0 < ew) {g : Bool → BinaryFloat (mw+1) (2^(ew-1))}
    {t : Int} (h : ∀ s, bits_of_binary_float mw ew (g s) = (if s then (2:Int)^ew else 0) * 2^mw + t) :
    ∃ r, Signed mw ew g r := by
  have h0 := (bits_of_binary_float_range mw ew hm he (g false)).1
  have h1 := (bits_of_binary_float_range mw ew hm he (g true)).2
  rw [h] at h0 h1
  simp only [if_true, if_false, Bool.false_eq_true, Int.zero_mul, Int.zero_add] at h0 h1
  obtain ⟨r,rfl⟩ := Int.eq_ofNat_of_zero_le h0
  have e : (2:Int)^ew * 2^mw = ((2^(mw+ew) : Nat) : Int) := by
    rw [Int.mul_comm, ← Int.pow_add, Int.natCast_pow]
    rfl
  have e' : (2:Int)^(mw+ew+1) = 2 * ((2^(mw+ew) : Nat) : Int) := by
    rw [Int.pow_succ, Int.mul_comm, Int.natCast_pow]
    rfl
  rw [e, e'] at h1
  refine ⟨r,by omega,fun s => ?_⟩
  rw [h]
  cases s
  · simp
  · simp only [if_true, e]
    omega

open Flocq in
private theorem join_signed {mw ew : Nat} {m e : Int} (s : Bool) :
    join_bits mw ew s m e = (if s then (2:Int)^ew else 0) * 2^mw + (e * 2^mw + m) := by
  unfold join_bits
  rw [Int.add_mul, Int.add_assoc]

private theorem float_signed (f : Float) : ∃ g s r, Signed 52 11 g r ∧ f = g s ∧ Float.neg f = g (!s) ∧
    Float.abs f = g false := by
  cases f with
  | B754_zero s =>
    obtain ⟨r,h⟩ := signed_of (mw := 52) (ew := 11) (g := .B754_zero) (by decide) (by decide) fun s => join_signed s
    exact ⟨_,s,r,h,rfl,rfl,rfl⟩
  | B754_infinity s =>
    obtain ⟨r,h⟩ := signed_of (mw := 52) (ew := 11) (g := .B754_infinity) (by decide) (by decide) fun s => join_signed s
    exact ⟨_,s,r,h,rfl,rfl,rfl⟩
  | B754_nan s p hp =>
    obtain ⟨r,h⟩ := signed_of (mw := 52) (ew := 11) (g := fun s => .B754_nan s p hp) (by decide) (by decide)
      fun s => join_signed s
    exact ⟨_,s,r,h,rfl,rfl,rfl⟩
  | B754_finite s m e he =>
    have : ∃ t : Int, ∀ s, Flocq.bits_of_binary_float 52 11 (.B754_finite s m e he) =
        (if s then (2:Int)^11 else 0) * 2^52 + t := by
      by_cases hm : 0 ≤ (m.toNat : Int) - (2 : Int) ^ 52
      · exact ⟨_,fun s => (if_pos hm).trans (join_signed s)⟩
      · exact ⟨_,fun s => (if_neg hm).trans (join_signed s)⟩
    obtain ⟨t,ht⟩ := this
    obtain ⟨r,h⟩ := signed_of (mw := 52) (ew := 11) (g := fun s => .B754_finite s m e he) (by decide) (by decide) ht
    exact ⟨_,s,r,h,rfl,rfl,rfl⟩

private theorem single_signed (f : Float32') : ∃ g s r, Signed 23 8 g r ∧ f = g s ∧ Float32'.neg f = g (!s) ∧
    Float32'.abs f = g false := by
  cases f with
  | B754_zero s =>
    obtain ⟨r,h⟩ := signed_of (mw := 23) (ew := 8) (g := .B754_zero) (by decide) (by decide) fun s => join_signed s
    exact ⟨_,s,r,h,rfl,rfl,rfl⟩
  | B754_infinity s =>
    obtain ⟨r,h⟩ := signed_of (mw := 23) (ew := 8) (g := .B754_infinity) (by decide) (by decide) fun s => join_signed s
    exact ⟨_,s,r,h,rfl,rfl,rfl⟩
  | B754_nan s p hp =>
    obtain ⟨r,h⟩ := signed_of (mw := 23) (ew := 8) (g := fun s => .B754_nan s p hp) (by decide) (by decide)
      fun s => join_signed s
    exact ⟨_,s,r,h,rfl,rfl,rfl⟩
  | B754_finite s m e he =>
    have : ∃ t : Int, ∀ s, Flocq.bits_of_binary_float 23 8 (.B754_finite s m e he) =
        (if s then (2:Int)^8 else 0) * 2^23 + t := by
      by_cases hm : 0 ≤ (m.toNat : Int) - (2 : Int) ^ 23
      · exact ⟨_,fun s => (if_pos hm).trans (join_signed s)⟩
      · exact ⟨_,fun s => (if_neg hm).trans (join_signed s)⟩
    obtain ⟨t,ht⟩ := this
    obtain ⟨r,h⟩ := signed_of (mw := 23) (ew := 8) (g := fun s => .B754_finite s m e he) (by decide) (by decide) ht
    exact ⟨_,s,r,h,rfl,rfl,rfl⟩

theorem to_bits_neg (f : Float) : Float.to_bits (Float.neg f) = Float.to_bits f ^^^ 0x8000000000000000 := by
  obtain ⟨g,s,r,h,hf,hn,_⟩ := float_signed f
  have hb : ∀ s, Float.to_bits (g s) = BitVec.ofNat 64 ((if s then 2^63 else 0) + r) := fun s => by
    unfold Float.to_bits Flocq.bits_of_b64
    rw [h.bits]
    exact BitVec.ofInt_natCast ..
  have hs := sign_bit h.small
  rw [hn, hf, hb, hb]
  cases s
  · rw [show (if false = true then 2^63 else 0) + r = r from Nat.zero_add r]
    exact hs
  · rw [show (if (!true) = true then 2^63 else 0) + r = r from Nat.zero_add r]
    refine Eq.trans ?_ (congrArg (· ^^^ (0x8000000000000000 : Word)) hs.symm)
    exact (BitVec.xor_assoc _ _ _).trans ((congrArg _ BitVec.xor_self).trans BitVec.xor_zero) |>.symm

theorem to_bits_abs (f : Float) : Float.to_bits (Float.abs f) = Float.to_bits f &&& 0x7fffffffffffffff := by
  obtain ⟨g,s,r,h,hf,_,hn⟩ := float_signed f
  have hb : ∀ s, Float.to_bits (g s) = BitVec.ofNat 64 ((if s then 2^63 else 0) + r) := fun s => by
    unfold Float.to_bits Flocq.bits_of_b64
    rw [h.bits]
    exact BitVec.ofInt_natCast ..
  have hs := clear_bit h.small
  rw [hn, hf, hb, hb]
  rw [show (if false = true then 2^63 else 0) + r = r from Nat.zero_add r]
  cases s
  · rw [show (if false = true then 2^63 else 0) + r = r from Nat.zero_add r]
    exact hs.2.symm
  · exact hs.1.symm

theorem to_bits_negs (f : Float32') : Float32'.to_bits (Float32'.neg f) = Float32'.to_bits f ^^^ 0x80000000 := by
  obtain ⟨g,s,r,h,hf,hn,_⟩ := single_signed f
  have hb : ∀ s, Float32'.to_bits (g s) = BitVec.ofNat 32 ((if s then 2^31 else 0) + r) := fun s => by
    unfold Float32'.to_bits Flocq.bits_of_b32
    rw [h.bits]
    exact BitVec.ofInt_natCast ..
  have hs := sign_bit h.small
  rw [hn, hf, hb, hb]
  cases s
  · rw [show (if false = true then 2^31 else 0) + r = r from Nat.zero_add r]
    exact hs
  · rw [show (if (!true) = true then 2^31 else 0) + r = r from Nat.zero_add r]
    refine Eq.trans ?_ (congrArg (· ^^^ (0x80000000 : Int32)) hs.symm)
    exact (BitVec.xor_assoc _ _ _).trans ((congrArg _ BitVec.xor_self).trans BitVec.xor_zero) |>.symm

theorem to_bits_abss (f : Float32') : Float32'.to_bits (Float32'.abs f) = Float32'.to_bits f &&& 0x7fffffff := by
  obtain ⟨g,s,r,h,hf,_,hn⟩ := single_signed f
  have hb : ∀ s, Float32'.to_bits (g s) = BitVec.ofNat 32 ((if s then 2^31 else 0) + r) := fun s => by
    unfold Float32'.to_bits Flocq.bits_of_b32
    rw [h.bits]
    exact BitVec.ofInt_natCast ..
  have hs := clear_bit h.small
  rw [hn, hf, hb, hb]
  rw [show (if false = true then 2^31 else 0) + r = r from Nat.zero_add r]
  cases s
  · rw [show (if false = true then 2^31 else 0) + r = r from Nat.zero_add r]
    exact hs.2.symm
  · exact hs.1.symm

/-- The operation on values of Asm. -/
def Calc.value (k : Calc) : Val → Val → Val
  | .Vfloat f, .Vfloat g => .Vfloat (k.double f g)
  | _, _ => .Vundef

def Calc.values (k : Calc) : Val → Val → Val
  | .Vsingle f, .Vsingle g => .Vsingle (k.single f g)
  | _, _ => .Vundef

theorem fits_int {w : World} {o : Option Int32} : Rel w (Val.maketotal (o.map Val.Vint)) ((fits o).setWidth 64) := by
  cases o with
  | none => trivial
  | some n => exact .int32

theorem fits_long {w : World} {o : Option LCC.Int64} : Rel w (Val.maketotal (o.map Val.Vlong)) (fits o) := by
  cases o with
  | none => trivial
  | some n => exact rfl

theorem Rel.of_eq {w : World} {v v' x} (e : v = v') (h : Rel w v' x) : Rel w v x := e ▸ h

theorem addf_value {a b : Val} : Val.addf a b = Calc.value .add a b := by cases a <;> cases b <;> rfl
theorem subf_value {a b : Val} : Val.subf a b = Calc.value .sub a b := by cases a <;> cases b <;> rfl
theorem mulf_value {a b : Val} : Val.mulf a b = Calc.value .mul a b := by cases a <;> cases b <;> rfl
theorem divf_value {a b : Val} : Val.divf a b = Calc.value .div a b := by cases a <;> cases b <;> rfl
theorem addfs_value {a b : Val} : Val.addfs a b = Calc.values .add a b := by cases a <;> cases b <;> rfl
theorem subfs_value {a b : Val} : Val.subfs a b = Calc.values .sub a b := by cases a <;> cases b <;> rfl
theorem mulfs_value {a b : Val} : Val.mulfs a b = Calc.values .mul a b := by cases a <;> cases b <;> rfl
theorem divfs_value {a b : Val} : Val.divfs a b = Calc.values .div a b := by cases a <;> cases b <;> rfl

section Values
variable {w : World} {a b : Val} {x y : Word}

theorem Rel.arith {k : Calc} (ha : Rel w a x) (hb : Rel w b y) :
    Rel w (k.value a b) (Float.to_bits (k.double (Float.of_bits x) (Float.of_bits y))) := by
  cases a <;> cases b <;> try trivial
  rw [Rel.float.mp ha, Rel.float.mp hb, Float.of_to_bits, Float.of_to_bits]
  exact rfl

theorem Rel.ariths {k : Calc} {z : Word} (ha : Rel w a x) (hb : Rel w b y) : Rel w (k.values a b)
    (Calls.single z (Float32'.to_bits (k.single (Float32'.of_bits (low x)) (Float32'.of_bits (low y))))) := by
  cases a <;> cases b <;> try trivial
  rw [Rel.single.mp ha, Rel.single.mp hb, Float32'.of_to_bits, Float32'.of_to_bits]
  exact low_single _ _

theorem Rel.sqrt (ha : Rel w a x) : Rel w (AsmexpandProof.sqrt64 a) (Float.to_bits (Float.sqrt (Float.of_bits x))) := by
  cases a <;> try trivial
  rw [Rel.float.mp ha, Float.of_to_bits]
  exact rfl

theorem Rel.toSingle {z : Word} (ha : Rel w a x) :
    Rel w (Val.singleoffloat a) (Calls.single z (Float32'.to_bits (Float.to_single (Float.of_bits x)))) := by
  cases a <;> try trivial
  rw [Rel.float.mp ha, Float.of_to_bits]
  exact low_single _ _

theorem Rel.toDouble (ha : Rel w a x) :
    Rel w (Val.floatofsingle a) (Float.to_bits (Float.of_single (Float32'.of_bits (low x)))) := by
  cases a <;> try trivial
  rw [Rel.single.mp ha, Float32'.of_to_bits]
  exact rfl

theorem Rel.floatofint (ha : Rel w a x) :
    Rel w (Val.maketotal (Val.floatofint a)) (Float.to_bits (Float.of_int (low x))) := by
  cases a <;> try trivial
  rw [Rel.int.mp ha]
  exact rfl

theorem Rel.floatoflong (ha : Rel w a x) :
    Rel w (Val.maketotal (Val.floatoflong a)) (Float.to_bits (Float.of_long x)) := by
  cases a <;> try trivial
  rw [Rel.long.mp ha]
  exact rfl

theorem Rel.singleofint {z : Word} (ha : Rel w a x) :
    Rel w (Val.maketotal (Val.singleofint a)) (Calls.single z (Float32'.to_bits (Float32'.of_int (low x)))) := by
  cases a <;> try trivial
  rw [Rel.int.mp ha]
  exact low_single _ _

theorem Rel.singleoflong {z : Word} (ha : Rel w a x) :
    Rel w (Val.maketotal (Val.singleoflong a)) (Calls.single z (Float32'.to_bits (Float32'.of_long x))) := by
  cases a <;> try trivial
  rw [Rel.long.mp ha]
  exact low_single _ _

theorem Rel.intoffloat (ha : Rel w a x) :
    Rel w (Val.maketotal (Val.intoffloat a)) ((fits (Float.to_int (Float.of_bits x))).setWidth 64) := by
  cases a <;> try trivial
  rw [Rel.float.mp ha, Float.of_to_bits]
  exact fits_int

theorem Rel.longoffloat (ha : Rel w a x) :
    Rel w (Val.maketotal (Val.longoffloat a)) (fits (Float.to_long (Float.of_bits x))) := by
  cases a <;> try trivial
  rw [Rel.float.mp ha, Float.of_to_bits]
  exact fits_long

theorem Rel.intofsingle (ha : Rel w a x) :
    Rel w (Val.maketotal (Val.intofsingle a)) ((fits (Float32'.to_int (Float32'.of_bits (low x)))).setWidth 64) := by
  cases a <;> try trivial
  rw [Rel.single.mp ha, Float32'.of_to_bits]
  exact fits_int

theorem Rel.longofsingle (ha : Rel w a x) :
    Rel w (Val.maketotal (Val.longofsingle a)) (fits (Float32'.to_long (Float32'.of_bits (low x)))) := by
  cases a <;> try trivial
  rw [Rel.single.mp ha, Float32'.of_to_bits]
  exact fits_long

theorem flag_bool {b c : Bool} {n : Int32} (h : Val.of_bool b = .Vint n) (e : c = b) : n = Machine.flagValue c := by
  subst e
  cases c <;> cases h <;> decide

theorem compare_floats_rel {rs : regset} (ha : Rel w a x) (hb : Rel w b y) :
    FlagRel (compare_floats a b rs) (orderFlags (Float.cmp .Ceq (Float.of_bits x) (Float.of_bits y))
      (Float.cmp .Cge (Float.of_bits x) (Float.of_bits y)) (Float.ordered (Float.of_bits x) (Float.of_bits y))) := by
  intro c n h
  cases a <;> cases b <;> try (cases c <;> cases h)
  rw [Rel.float.mp ha, Rel.float.mp hb, Float.of_to_bits, Float.of_to_bits]
  cases c <;> first | exact flag_bool h rfl | cases h

theorem compare_floats32_rel {rs : regset} (ha : Rel w a x) (hb : Rel w b y) :
    FlagRel (compare_floats32 a b rs)
      (orderFlags (Float32'.cmp .Ceq (Float32'.of_bits (low x)) (Float32'.of_bits (low y)))
        (Float32'.cmp .Cge (Float32'.of_bits (low x)) (Float32'.of_bits (low y)))
        (Float32'.ordered (Float32'.of_bits (low x)) (Float32'.of_bits (low y)))) := by
  intro c n h
  cases a <;> cases b <;> try (cases c <;> cases h)
  rw [Rel.single.mp ha, Rel.single.mp hb, Float32'.of_to_bits, Float32'.of_to_bits]
  cases c <;> first | exact flag_bool h rfl | cases h

/-- Comparisons change only the flags. -/
theorem floats_other {rs : regset} {a b : Val} {r : preg}
    (h : (match r with | .CR _ => false | _ => true) = true) : compare_floats a b rs r = rs r := by
  cases r with
  | CR => cases h
  | _ => cases a <;> cases b <;> rfl

theorem floats32_other {rs : regset} {a b : Val} {r : preg}
    (h : (match r with | .CR _ => false | _ => true) = true) : compare_floats32 a b rs r = rs r := by
  cases r with
  | CR => cases h
  | _ => cases a <;> cases b <;> rfl

theorem Rel.shld {n : Int32} {z : Word} (ha : Rel w a x) (hb : Rel w b y)
    (hz : low z = if n.toNat % 32 = 0 then low x else low x <<< (n.toNat % 32) ||| low y >>> (32 - n.toNat % 32)) :
    Rel w (Val.or (Val.shl a (.Vint n)) (Val.shru b (.Vint (I32.sub I32.iwordsize n)))) z := by
  cases a <;> cases b <;> try trivial
  · simp only [Val.shl]
    split <;> trivial
  all_goals try (simp only [Val.shl, Val.shru]; split <;> trivial)
  next p q =>
  simp only [Val.shl, Val.shru]
  split
  case isFalse => trivial
  next h1 =>
  split
  case isFalse => trivial
  next h2 =>
  have h1 : n.toNat < 32 := of_decide_eq_true h1
  have h2 : (32#32 - n).toNat < 32 := of_decide_eq_true h2
  have e : (32#32 - n).toNat = 32 - n.toNat ∧ n.toNat ≠ 0 := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat] at h2 ⊢
    omega
  rw [Rel.int.mp ha, Rel.int.mp hb, Nat.mod_eq_of_lt h1, if_neg e.2, ← e.1] at hz
  exact hz

end Values

end LCC.Binary.Calls
