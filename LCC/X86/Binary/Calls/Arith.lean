/- Every integer operation of the Asm value domain is matched by the
   machine operation on words. A result which Asm leaves undefined
   matches anything, so only defined operands need an argument. -/
import LCC.X86.Binary.Calls.Memory
import LCC.X86.Binary.LoopFlags

namespace LCC.Binary.Calls

open Asm

/-- The value is not an address, hence arithmetic on it is on integers. -/
def Scalar (v : Val) : Prop := ∀ b o, v ≠ .Vptr b o

theorem Scalar.int {n} : Scalar (.Vint n) := by intro _ _ h; cases h
theorem Scalar.long {n} : Scalar (.Vlong n) := by intro _ _ h; cases h
theorem Scalar.undef : Scalar .Vundef := by intro _ _ h; cases h

theorem low_ofInt (n : Int) : low (BitVec.ofInt 64 n) = BitVec.ofInt 32 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [low, BitVec.toNat_setWidth, BitVec.toNat_ofInt]
  omega

theorem low_add (x y : Word) : low (x + y) = low x + low y := by
  simp [low, BitVec.setWidth_add]

section Relations
variable {w : World} {a b : Val} {x y z : Word}

theorem Rel.wide {n v : Int32} (h : v = n) : Rel w (.Vint n) (v.setWidth 64) := by
  rw [Rel.int, low_wide, h]

theorem Rel.imm32 (n : Int32) : Rel w (.Vint n) (BitVec.ofInt 64 (I32.signed n)) := by
  rw [Rel.int, low_ofInt]
  exact BitVec.ofInt_toInt

theorem Rel.imm64 (n : LCC.Int64) : Rel w (.Vlong n) (BitVec.ofInt 64 (I64.signed n)) :=
  BitVec.ofInt_toInt

/-! ## 32-bit results -/

theorem Rel.add (hz : low z = low x + low y) (ha : Rel w a x) (hb : Rel w b y) :
    Rel w (Val.add a b) z := by
  cases a <;> cases b <;> first
    | trivial
    | exact hz.trans (by rw [show low x = _ from ha, show low y = _ from hb]; rfl)

theorem Rel.sub (hz : low z = low x - low y) (ha : Rel w a x) (hb : Rel w b y) :
    Rel w (Val.sub a b) z := by
  cases a <;> cases b <;> first
    | trivial
    | exact hz.trans (by rw [show low x = _ from ha, show low y = _ from hb]; rfl)

theorem Rel.mul (hz : low z = low x * low y) (ha : Rel w a x) (hb : Rel w b y) :
    Rel w (Val.mul a b) z := by
  cases a <;> cases b <;> first
    | trivial
    | exact hz.trans (by rw [show low x = _ from ha, show low y = _ from hb]; rfl)

theorem Rel.and (hz : low z = low x &&& low y) (ha : Rel w a x) (hb : Rel w b y) :
    Rel w (Val.and a b) z := by
  cases a <;> cases b <;> first
    | trivial
    | exact hz.trans (by rw [show low x = _ from ha, show low y = _ from hb]; rfl)

theorem Rel.or (hz : low z = low x ||| low y) (ha : Rel w a x) (hb : Rel w b y) :
    Rel w (Val.or a b) z := by
  cases a <;> cases b <;> first
    | trivial
    | exact hz.trans (by rw [show low x = _ from ha, show low y = _ from hb]; rfl)

theorem Rel.xor (hz : low z = low x ^^^ low y) (ha : Rel w a x) (hb : Rel w b y) :
    Rel w (Val.xor a b) z := by
  cases a <;> cases b <;> first
    | trivial
    | exact hz.trans (by rw [show low x = _ from ha, show low y = _ from hb]; rfl)

theorem Rel.neg (hz : low z = -low x) (ha : Rel w a x) : Rel w (Val.neg a) z := by
  cases a <;> first
    | trivial
    | exact hz.trans (by rw [show low x = _ from ha]; rfl)

theorem Rel.not (hz : low z = ~~~low x) (ha : Rel w a x) : Rel w (Val.notint a) z := by
  cases a <;> first
    | trivial
    | (refine hz.trans ?_
       rw [show low x = _ from ha]
       exact (BitVec.xor_allOnes).symm)

private theorem reversed_bytes (n x : Nat) :
    int_of_bytes (bytes_of_int n (x : Int)).reverse = (unsigned (digits n x).reverse : Int) := by
  have key : ∀ (n x : Nat), (bytes_of_int n (x : Int)).map BitVec.toNat = digits n x := by
    intro n
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih =>
      intro x
      rw [bytes_of_int, digits, List.map_cons, show ((x : Int) / 256) = ((x/256 : Nat) : Int) by simp, ih,
        BitVec.ofInt_natCast]
      congr 1
  rw [int_of_bytes_eq, List.map_reverse, key]

private theorem swap32_value (n : LCC.Int32) : AsmexpandProof.swap32 (.Vint n) = .Vint (reversed n) := by
  have h := reversed_bytes 4 n.toNat
  have hr : reversed n = BitVec.ofNat 32 (unsigned (digits 4 n.toNat).reverse) := rfl
  rw [hr, ← BitVec.ofInt_natCast, ← h]
  rfl

private theorem swap64_value (n : LCC.Int64) : AsmexpandProof.swap64 (.Vlong n) = .Vlong (reversed n) := by
  have h := reversed_bytes 8 n.toNat
  have hr : reversed n = BitVec.ofNat 64 (unsigned (digits 8 n.toNat).reverse) := rfl
  rw [hr, ← BitVec.ofInt_natCast, ← h]
  rfl

theorem Rel.swap32 (hz : low z = reversed (low x)) (ha : Rel w a x) : Rel w (AsmexpandProof.swap32 a) z := by
  cases a with
  | Vint n => rw [swap32_value]; exact hz.trans (congrArg reversed ha)
  | _ => trivial

theorem Rel.swap64 (hz : z = reversed x) (ha : Rel w a x) : Rel w (AsmexpandProof.swap64 a) z := by
  cases a with
  | Vlong n => rw [swap64_value]; exact hz.trans (congrArg reversed ha)
  | _ => trivial

theorem Rel.zero_ext {n : Nat} (hz : low z = ((low x).setWidth n).setWidth 32) (ha : Rel w a x) :
    Rel w (Val.zero_ext n a) z := by
  cases a <;> first
    | trivial
    | exact hz.trans (by rw [show low x = _ from ha]; rfl)

theorem Rel.sign_ext {n : Nat} (hz : low z = ((low x).setWidth n).signExtend 32) (ha : Rel w a x) :
    Rel w (Val.sign_ext n a) z := by
  cases a <;> first
    | trivial
    | exact hz.trans (by rw [show low x = _ from ha]; rfl)

theorem low_part {n : Nat} (hn : n ≤ 32) (x : Word) : (low x).setWidth n = BitVec.ofNat n x.toNat := by
  apply BitVec.eq_of_toNat_eq
  rw [low, BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hn)

theorem Rel.loword (ha : Rel w a x) : Rel w (Val.loword a) x := by
  cases a <;> first
    | trivial
    | exact congrArg low (show x = _ from ha)

/-! ## 64-bit results -/

theorem Rel.addl (hz : z = x + y) (ha : Rel w a x) (hb : Rel w b y) : Rel w (Val.addl a b) z := by
  subst hz
  cases a <;> cases b <;> first
    | trivial
    | (rw [show x = _ from ha, show y = _ from hb]; rfl)
    | (intro c hc
       simp only [Rel] at ha hb
       first
         | (rw [ha c hc, hb]
            simp only [POfs.add, POfs.of_int64, POfs.repr, I64.add, I64.repr, I64.unsigned,
              BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
            ac_rfl)
         | (rw [hb c hc, ha]
            simp only [POfs.add, POfs.of_int64, POfs.repr, I64.add, I64.repr, I64.unsigned,
              BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
            ac_rfl))

theorem Scalar.spot {v : Val} (h : Scalar v) : Spot w v := by
  cases v with
  | Vptr b o => exact (h b o rfl).elim
  | _ => trivial

/-- The difference of two addresses in one block is that of their offsets. -/
theorem Rel.differ {b b' : LCC.Block} {o o' : Ptrofs} (hs : Spot w (.Vptr b' o'))
    (ha : Rel w (.Vptr b o) x) (hb : Rel w (.Vptr b' o') y) (e : b = b') :
    x - y = POfs.to_int64 (POfs.sub o o') := by
  subst e
  have he : POfs.to_int64 (POfs.sub o o') = o - o' :=
    (BitVec.ofInt_natCast ..).trans ((BitVec.ofNat_toNat ..).trans (BitVec.setWidth_eq _))
  rw [he]
  have ho : ∃ c, w.origin b = some c := by
    unfold World.origin
    rcases hs with hs | ⟨rfl,_⟩
    · split
      · exact ⟨_,rfl⟩
      · obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp hs
        exact ⟨_,by rw [hv]; rfl⟩
    · exact ⟨_,if_pos rfl⟩
  obtain ⟨c,hc⟩ := ho
  rw [ha c hc, hb c hc]
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
  rw [show c + o + (-c + -o') = (c + -c) + (o + -o') by ac_rfl, BitVec.add_right_neg]
  exact BitVec.zero_add _

theorem Rel.subl (hz : z = x - y) (hs : Spot w b) (ha : Rel w a x) (hb : Rel w b y) :
    Rel w (Val.subl a b) z := by
  subst hz
  cases a <;> cases b <;> first
    | trivial
    | (rename_i b o b' o'
       by_cases e : b = b'
       · rw [show Val.subl (.Vptr b o) (.Vptr b' o') = .Vlong (POfs.to_int64 (POfs.sub o o')) from if_pos e]
         exact Rel.differ hs ha hb e
       · rw [show Val.subl (.Vptr b o) (.Vptr b' o') = .Vundef from if_neg e]
         trivial)
    | (rw [show x = _ from ha, show y = _ from hb]; rfl)
    | (intro c hc
       simp only [Rel] at ha hb
       rw [ha c hc, hb]
       simp only [POfs.sub, POfs.of_int64, POfs.repr, I64.sub, I64.repr, I64.unsigned,
         BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.sub_eq_add_neg]
       ac_rfl)

theorem Rel.mull (hz : z = x * y) (ha : Rel w a x) (hb : Rel w b y) : Rel w (Val.mull a b) z := by
  subst hz
  cases a <;> cases b <;> first
    | trivial
    | (rw [show x = _ from ha, show y = _ from hb]; rfl)

theorem Rel.andl (hz : z = x &&& y) (ha : Rel w a x) (hb : Rel w b y) : Rel w (Val.andl a b) z := by
  subst hz
  cases a <;> cases b <;> first
    | trivial
    | (rw [show x = _ from ha, show y = _ from hb]; rfl)

theorem Rel.orl (hz : z = x ||| y) (ha : Rel w a x) (hb : Rel w b y) : Rel w (Val.orl a b) z := by
  subst hz
  cases a <;> cases b <;> first
    | trivial
    | (rw [show x = _ from ha, show y = _ from hb]; rfl)

theorem Rel.xorl (hz : z = x ^^^ y) (ha : Rel w a x) (hb : Rel w b y) : Rel w (Val.xorl a b) z := by
  subst hz
  cases a <;> cases b <;> first
    | trivial
    | (rw [show x = _ from ha, show y = _ from hb]; rfl)

theorem Rel.negl (hz : z = -x) (ha : Rel w a x) : Rel w (Val.negl a) z := by
  subst hz
  cases a <;> first
    | trivial
    | (rw [show x = _ from ha]; rfl)

theorem Rel.notl (hz : z = ~~~x) (ha : Rel w a x) : Rel w (Val.notl a) z := by
  subst hz
  cases a <;> first
    | trivial
    | (rw [show x = _ from ha]; exact (BitVec.xor_allOnes).symm)

theorem Rel.longofint (hz : z = (low x).signExtend 64) (ha : Rel w a x) :
    Rel w (Val.longofint a) z := by
  subst hz
  cases a <;> first
    | trivial
    | (rw [show low x = _ from ha]; rfl)

theorem Rel.longofintu (hz : z = (low x).setWidth 64) (ha : Rel w a x) :
    Rel w (Val.longofintu a) z := by
  subst hz
  cases a <;> first
    | trivial
    | (rw [show low x = _ from ha]
       change _ = BitVec.ofInt 64 (Int.ofNat _)
       rw [show ∀ n : Nat, (Int.ofNat n) = (n : Int) from fun _ => rfl, BitVec.ofInt_natCast,
         BitVec.ofNat_toNat])

/-! ## Shifts

The machine masks its count. Asm leaves the result undefined for a count
that the mask would change. -/

/-- `n` is the count seen by the machine before masking. -/
def Counts (b : Val) (n : Nat) : Prop := ∀ c : Int32, b = .Vint c → c.toNat < 64 → n % 64 = c.toNat

theorem Counts.imm (n : Int32) : Counts (.Vint n) n.toNat := by
  intro c h hc
  cases h
  omega

theorem Counts.cl (h : Rel w b y) : Counts b (y.toNat % 256) := by
  intro c hb hc
  subst hb
  have : y.toNat % 2^32 = c.toNat := by
    rw [← show low y = c from h, low, BitVec.toNat_setWidth]
  omega

private theorem small32 {c : Int32} (h : I32.ltu c I32.iwordsize = true) : c.toNat < 32 := by
  rw [I32.ltu, BitVec.ult_eq_decide, decide_eq_true_eq] at h
  exact h

private theorem small64 {c : Int32} (h : I32.ltu c I64.iwordsize' = true) : c.toNat < 64 := by
  rw [I32.ltu, BitVec.ult_eq_decide, decide_eq_true_eq] at h
  exact h

private theorem mask32 {c : Int32} {n : Nat} (h : Counts (.Vint c) n) (hc : c.toNat < 32) :
    n % 32 = c.toNat := by
  have := h c rfl (by omega)
  omega

private theorem count64 {c : Int32} : (I64.repr (I32.unsigned c)).toNat = c.toNat := by
  simp only [I64.repr, I32.unsigned, BitVec.ofInt_natCast, BitVec.toNat_ofNat]
  omega

theorem Rel.shl {n : Nat} (hz : low z = low x <<< (n%32)) (ha : Rel w a x) (hc : Counts b n) :
    Rel w (Val.shl a b) z := by
  cases a <;> cases b <;> try trivial
  rename_i u c
  unfold Val.shl
  dsimp only
  split
  next h => rw [Rel.int, hz, show low x = _ from ha, mask32 hc (small32 h)]; rfl
  next => trivial

theorem Rel.shru {n : Nat} (hz : low z = low x >>> (n%32)) (ha : Rel w a x) (hc : Counts b n) :
    Rel w (Val.shru a b) z := by
  cases a <;> cases b <;> try trivial
  rename_i u c
  unfold Val.shru
  dsimp only
  split
  next h => rw [Rel.int, hz, show low x = _ from ha, mask32 hc (small32 h)]; rfl
  next => trivial

theorem Rel.shr {n : Nat} (hz : low z = (low x).sshiftRight (n%32)) (ha : Rel w a x)
    (hc : Counts b n) : Rel w (Val.shr a b) z := by
  cases a <;> cases b <;> try trivial
  rename_i u c
  unfold Val.shr
  dsimp only
  split
  next h => rw [Rel.int, hz, show low x = _ from ha, mask32 hc (small32 h)]; rfl
  next => trivial

theorem Rel.ror {n : Int32} (hz : low z = (low x).rotateRight (n.toNat%32)) (ha : Rel w a x) :
    Rel w (Val.ror a (.Vint n)) z := by
  cases a <;> try trivial
  change low z = BitVec.rotateRight _ _
  rw [hz, show low x = _ from ha]
  simp [BitVec.rotateRight]

theorem Rel.shll {n : Nat} (hz : z = x <<< (n%64)) (ha : Rel w a x) (hc : Counts b n) :
    Rel w (Val.shll a b) z := by
  cases a <;> cases b <;> try trivial
  rename_i u c
  unfold Val.shll
  dsimp only
  split
  next h =>
    rw [Rel.long, hz, show x = _ from ha, hc c rfl (small64 h), ← count64]
    rfl
  next => trivial

theorem Rel.shrlu {n : Nat} (hz : z = x >>> (n%64)) (ha : Rel w a x) (hc : Counts b n) :
    Rel w (Val.shrlu a b) z := by
  cases a <;> cases b <;> try trivial
  rename_i u c
  unfold Val.shrlu
  dsimp only
  split
  next h =>
    rw [Rel.long, hz, show x = _ from ha, hc c rfl (small64 h), ← count64]
    rfl
  next => trivial

theorem Rel.shrl {n : Nat} (hz : z = x.sshiftRight (n%64)) (ha : Rel w a x) (hc : Counts b n) :
    Rel w (Val.shrl a b) z := by
  cases a <;> cases b <;> try trivial
  rename_i u c
  unfold Val.shrl
  dsimp only
  split
  next h =>
    rw [Rel.long, hz, show x = _ from ha, hc c rfl (small64 h)]
    change _ = BitVec.sshiftRight _ (I64.repr (I32.unsigned c)).toNat
    rw [count64]
  next => trivial

theorem Rel.rorl {n : Int32} (hz : z = x.rotateRight (n.toNat%64)) (ha : Rel w a x) :
    Rel w (Val.rorl a (.Vint n)) z := by
  cases a <;> try trivial
  change z = BitVec.rotateRight _ (I64.repr (I32.unsigned n)).toNat
  rw [hz, show x = _ from ha, count64]
  simp [BitVec.rotateRight]

/-! ## Double-width products -/

theorem Rel.mulhu (hz : low z = (multiply false (low x) (low y)).2.1) (ha : Rel w a x)
    (hb : Rel w b y) : Rel w (Val.mulhu a b) z := by
  cases a <;> cases b <;> try trivial
  rw [show low x = _ from ha, show low y = _ from hb] at hz
  refine hz.trans ?_
  rename_i u v
  change BitVec.ofNat 32 _ = BitVec.ofInt 32 (((u.toNat : Int) * v.toNat).fdiv ((2^32 : Nat) : Int))
  rw [Int.fdiv_eq_ediv_of_nonneg _ (by decide), ← Int.natCast_mul, ← Int.natCast_ediv,
    BitVec.ofInt_natCast]

theorem Rel.mulhs (hz : low z = (multiply true (low x) (low y)).2.1) (ha : Rel w a x)
    (hb : Rel w b y) : Rel w (Val.mulhs a b) z := by
  cases a <;> cases b <;> try trivial
  rw [show low x = _ from ha, show low y = _ from hb] at hz
  refine hz.trans ?_
  rename_i u v
  change BitVec.ofInt 32 _ = BitVec.ofInt 32 ((u.toInt * v.toInt).fdiv ((2^32 : Nat) : Int))
  rw [Int.fdiv_eq_ediv_of_nonneg _ (by decide)]

theorem Rel.mullhu (hz : z = (multiply false x y).2.1) (ha : Rel w a x)
    (hb : Rel w b y) : Rel w (Val.mullhu a b) z := by
  cases a <;> cases b <;> try trivial
  rw [show x = _ from ha, show y = _ from hb] at hz
  refine hz.trans ?_
  rename_i u v
  change BitVec.ofNat 64 _ = BitVec.ofInt 64 (((u.toNat : Int) * v.toNat).fdiv ((2^64 : Nat) : Int))
  rw [Int.fdiv_eq_ediv_of_nonneg _ (by decide), ← Int.natCast_mul, ← Int.natCast_ediv,
    BitVec.ofInt_natCast]

theorem Rel.mullhs (hz : z = (multiply true x y).2.1) (ha : Rel w a x)
    (hb : Rel w b y) : Rel w (Val.mullhs a b) z := by
  cases a <;> cases b <;> try trivial
  rw [show x = _ from ha, show y = _ from hb] at hz
  refine hz.trans ?_
  rename_i u v
  change BitVec.ofInt 64 _ = BitVec.ofInt 64 ((u.toInt * v.toInt).fdiv ((2^64 : Nat) : Int))
  rw [Int.fdiv_eq_ediv_of_nonneg _ (by decide)]

end Relations

/-! ## Division -/

private theorem if_congr {α : Type} {p q : Prop} [Decidable p] [Decidable q] {a b c d : α}
    (h : p ↔ q) (ha : a = c) (hb : b = d) : (if p then a else b) = if q then c else d := by
  subst ha hb
  by_cases hp : p
  · rw [if_pos hp, if_pos (h.mp hp)]
  · rw [if_neg hp, if_neg fun hq => hp (h.mpr hq)]

theorem divide_unsigned32 (hi lo d : Int32) : I32.divmodu2 hi lo d = divide false hi lo d := by
  unfold I32.divmodu2 divide
  refine if_congr Iff.rfl rfl ?_
  rw [if_neg (show ¬ (false = true) by decide)]
  dsimp only
  have hn : I32.unsigned hi * I32.modulus + I32.unsigned lo =
      ((hi.toNat * 2^32 + lo.toNat : Nat) : Int) := by
    simp [I32.unsigned, I32.modulus]
  rw [hn, I32.unsigned, ← Int.natCast_ediv, ← Int.natCast_emod]
  refine if_congr ?_ (by rw [I32.repr, I32.repr, BitVec.ofInt_natCast, BitVec.ofInt_natCast]) rfl
  simp only [I32.max_unsigned]
  omega

theorem divide_unsigned64 (hi lo d : LCC.Int64) : I64.divmodu2 hi lo d = divide false hi lo d := by
  unfold I64.divmodu2 divide
  refine if_congr Iff.rfl rfl ?_
  rw [if_neg (show ¬ (false = true) by decide)]
  dsimp only
  have hn : I64.unsigned hi * I64.modulus + I64.unsigned lo =
      ((hi.toNat * 2^64 + lo.toNat : Nat) : Int) := by
    simp [I64.unsigned, I64.modulus]
  rw [hn, I64.unsigned, ← Int.natCast_ediv, ← Int.natCast_emod]
  refine if_congr ?_ (by rw [I64.repr, I64.repr, BitVec.ofInt_natCast, BitVec.ofInt_natCast]) rfl
  simp only [I64.max_unsigned]
  omega

theorem divide_signed32 (hi lo d : Int32) : I32.divmods2 hi lo d = divide true hi lo d := by
  unfold I32.divmods2 divide
  refine if_congr Iff.rfl rfl ?_
  rw [if_pos rfl]
  dsimp only
  rw [show I32.signed hi * I32.modulus + I32.unsigned lo =
    hi.toInt * ((2^32 : Nat) : Int) + (lo.toNat : Int) from rfl]
  refine if_congr ?_ rfl rfl
  simp only [I32.min_signed, I32.max_signed, I32.signed]
  omega

theorem divide_signed64 (hi lo d : LCC.Int64) : I64.divmods2 hi lo d = divide true hi lo d := by
  unfold I64.divmods2 divide
  refine if_congr Iff.rfl rfl ?_
  rw [if_pos rfl]
  dsimp only
  rw [show I64.signed hi * I64.modulus + I64.unsigned lo =
    hi.toInt * ((2^64 : Nat) : Int) + (lo.toNat : Int) from rfl]
  refine if_congr ?_ rfl rfl
  simp only [I64.min_signed, I64.max_signed, I64.signed]
  omega

/-! ## Flags -/

/-- A flag defined in Asm has the same value on the machine. -/
def FlagRel (rs : regset) (flags : Flags) : Prop :=
  ∀ c n, rs (.CR c) = .Vint n → n = Machine.flagValue (flags c)

theorem FlagRel.condition {rs flags} (h : FlagRel rs flags) {c : Testcond} {b : Bool}
    (he : eval_testcond c rs = some b) : holds flags (cc c) = b := by
  have one : ∀ b, I32.eq (Machine.flagValue b) I32.one = b := by intro b; cases b <;> decide
  have zero : ∀ b, I32.eq (Machine.flagValue b) I32.zero = !b := by intro b; cases b <;> decide
  have xone : ∀ a b, I32.eq (I32.xor (Machine.flagValue a) (Machine.flagValue b)) I32.one = (a != b) := by
    intro a b; cases a <;> cases b <;> decide
  have xzero : ∀ a b, I32.eq (I32.xor (Machine.flagValue a) (Machine.flagValue b)) I32.zero = (a == b) := by
    intro a b; cases a <;> cases b <;> decide
  rw [holds_cc]
  cases c <;> simp only [eval_testcond] at he <;> split at he <;> try contradiction
  all_goals
    injection he with he
    subst he
    first
      | (rename_i h1 h2 h3
         obtain rfl := h _ _ h1
         obtain rfl := h _ _ h2
         obtain rfl := h _ _ h3
         simp only [one, zero, xone, xzero, cc, Machine.condition])
      | (rename_i h1 h2
         obtain rfl := h _ _ h1
         obtain rfl := h _ _ h2
         simp only [one, zero, xone, xzero, cc, Machine.condition])
      | (rename_i h1
         obtain rfl := h _ _ h1
         simp only [one, zero, cc, Machine.condition])

private theorem of_bool (v : Bool) : Val.of_bool v = .Vint (Machine.flagValue v) := by
  cases v <;> rfl

theorem settle_some {f : Loop.Flags} {choice : Flags} {c : Crbit} {v : Bool} (h : f c = some v) :
    settle f choice c = v := by
  simp [settle, h]

private theorem sub_defined {n : Nat} (x y : BitVec n) {c : Crbit} (h : c ≠ .PF) :
    ∃ v, subFlags x y c = some v := by
  cases c <;> first | exact (h rfl).elim | exact ⟨_,rfl⟩

theorem compare_ints_rel {w : World} {a b x y rs m choice} (ha : Rel w a x) (hb : Rel w b y) :
    FlagRel (compare_ints a b rs m) (settle (subFlags (low x) (low y)) choice) := by
  intro c n h
  by_cases hc : c = .PF
  · subst hc; cases h
  obtain ⟨v,hv⟩ := sub_defined (low x) (low y) hc
  rw [settle_some hv]
  cases a <;> cases b <;> first
    | (cases c <;> first | exact (hc rfl).elim | cases h)
    | skip
  rename_i p q
  have := LoopFlags.compare_flags p q rs m c hc
  rw [h] at this
  injection this with this
  rw [this]
  rw [show low x = p from ha, show low y = q from hb] at hv
  exact congrArg Machine.flagValue (show ((subFlags p q c).getD false) = v by rw [hv]; rfl)

private theorem sign64 (x : LCC.Int64) :
    I32.repr (I64.unsigned (I64.negative x)) = Machine.flagValue x.msb := by
  have : I64.lt x I64.zero = x.msb := by
    simp only [I64.lt, BitVec.slt_eq_decide, BitVec.msb_eq_toInt,
      show (I64.zero : LCC.Int64).toInt = 0 by decide]
  rw [I64.negative, this]
  cases x.msb <;> decide

private theorem different_signs (x y : LCC.Int64) :
    (x.msb != y.msb) = true ↔ ¬ (x.toInt < 0 ↔ y.toInt < 0) := by
  rw [bne_iff_ne, ne_eq, Bool.eq_iff_iff, BitVec.msb_eq_toInt, BitVec.msb_eq_toInt,
    decide_eq_true_eq, decide_eq_true_eq]

private theorem overflow64 (x y : LCC.Int64) :
    I32.repr (I64.unsigned (I64.sub_overflow x y I64.zero)) =
      Machine.flagValue (x.msb != y.msb && x.msb != (x - y).msb) := by
  have hx : -9223372036854775808 ≤ x.toInt ∧ x.toInt ≤ 9223372036854775807 := I64.signed_range x
  have hy : -9223372036854775808 ≤ y.toInt ∧ y.toInt ≤ 9223372036854775807 := I64.signed_range y
  have hz : (x - y).toInt = (x.toInt - y.toInt).bmod (2^64) := BitVec.toInt_sub
  rw [Int.bmod_eq_emod] at hz
  have h : (x.msb != y.msb && x.msb != (x-y).msb) = true ↔
      ¬ (-9223372036854775808 ≤ x.toInt - y.toInt ∧ x.toInt - y.toInt ≤ 9223372036854775807) := by
    rw [Bool.and_eq_true, different_signs, different_signs]
    split at hz <;> omega
  simp only [I64.sub_overflow, I64.signed, I64.min_signed, I64.max_signed,
    show (I64.zero : LCC.Int64).toInt = 0 by decide, Int.sub_zero, Machine.flagValue, h]
  split <;> decide

private theorem zero_flag (x y : Word) : ((x - y) == 0) = (x == y) := by
  apply Bool.eq_iff_iff.mpr
  simp [BitVec.sub_eq_iff_eq_add]

private theorem compare_ints64 {w : World} {p q : LCC.Int64} {x y : Word} {rs m choice}
    (ha : Rel w (.Vlong p) x) (hb : Rel w (.Vlong q) y) :
    FlagRel (compare_longs (.Vlong p) (.Vlong q) rs m) (settle (subFlags x y) choice) := by
  intro c n h
  by_cases hc : c = .PF
  · subst hc; cases h
  obtain ⟨v,hv⟩ := sub_defined x y hc
  rw [settle_some hv]
  rw [show x = p from ha, show y = q from hb] at hv
  cases c with
  | PF => exact (hc rfl).elim
  | ZF =>
    injection hv with hv
    change Val.of_bool (p == q) = _ at h
    rw [of_bool] at h
    injection h with h
    rw [← h, ← hv, zero_flag]
  | CF =>
    injection hv with hv
    change Val.of_bool (I64.ltu p q) = _ at h
    rw [of_bool] at h
    injection h with h
    rw [← h, ← hv]
    rfl
  | SF =>
    injection hv with hv
    change Val.Vint _ = _ at h
    injection h with h
    rw [← h, ← hv]
    exact sign64 _
  | OF =>
    injection hv with hv
    change Val.Vint _ = _ at h
    injection h with h
    rw [← h, ← hv]
    exact overflow64 _ _

/-- What Asm says about flags after comparing addresses. -/
private theorem flags_of {a b : Val} {x y : Word} {rs m choice}
    (zero : ∀ v, Val.cmplu_bool (Mem.valid_pointer m) .Ceq a b = some v → v = (x == y))
    (carry : ∀ v, Val.cmplu_bool (Mem.valid_pointer m) .Clt a b = some v → v = decide (x.toNat < y.toNat))
    (sign : ∀ n, Val.subl a b = .Vlong n → n = x - y) (over : Val.subl_overflow a b = .Vundef) :
    FlagRel (compare_longs a b rs m) (settle (subFlags x y) choice) := by
  have total : ∀ {c : Comparison} {n}, Val.maketotal (Val.cmplu (Mem.valid_pointer m) c a b) = .Vint n →
      ∃ v, Val.cmplu_bool (Mem.valid_pointer m) c a b = some v ∧ n = Machine.flagValue v := by
    intro c n h
    unfold Val.cmplu at h
    cases hc : Val.cmplu_bool (Mem.valid_pointer m) c a b with
    | none => rw [hc] at h; exact nomatch h
    | some v =>
      rw [hc] at h
      change Val.of_bool v = _ at h
      rw [of_bool] at h
      injection h with h
      exact ⟨v,rfl,h.symm⟩
  intro c n h
  cases c with
  | PF => exact nomatch h
  | ZF =>
    change Val.maketotal (Val.cmplu _ .Ceq a b) = _ at h
    obtain ⟨v,hv,rfl⟩ := total h
    rw [zero v hv]
    exact congrArg Machine.flagValue ((settle_some rfl).trans (zero_flag x y)).symm
  | CF =>
    change Val.maketotal (Val.cmplu _ .Clt a b) = _ at h
    obtain ⟨v,hv,rfl⟩ := total h
    rw [carry v hv]
    exact congrArg Machine.flagValue (settle_some rfl).symm
  | SF =>
    change Val.negativel (Val.subl a b) = _ at h
    cases hs : Val.subl a b with
    | Vlong k =>
      rw [hs] at h
      change Val.Vint _ = _ at h
      injection h with h
      rw [← h, sign k hs]
      exact (sign64 _).trans (congrArg Machine.flagValue (settle_some rfl).symm)
    | _ => rw [hs] at h; exact nomatch h
  | OF =>
    change Val.subl_overflow a b = _ at h
    rw [over] at h
    exact nomatch h

/-- Comparison of 64-bit integers and of addresses whose machine words are
    known. Asm compares addresses by block and offset. -/
theorem compare_addressed {w : World} {a b x y rs m choice} {base : LCC.Block → Int} (sa : Addressed base m a x)
    (sb : Addressed base m b y) (apart : ∀ c o c' o', a = .Vptr c o → b = .Vptr c' o' → c ≠ c' →
      Mem.valid_pointer m c (POfs.unsigned o) = true → Mem.valid_pointer m c' (POfs.unsigned o') = true →
        base c + POfs.unsigned o ≠ base c' + POfs.unsigned o') (ha : Rel w a x) (hb : Rel w b y) :
    FlagRel (compare_longs a b rs m) (settle (subFlags x y) choice) := by
  have nat : ∀ {z : Int}, 0 < z → z < 2^64 → ((BitVec.ofInt 64 z).toNat : Int) = z := by
    intro z lo hi
    rw [word_toNat (by omega) hi, Int.toNat_of_nonneg (by omega)]
  have ends : ∀ {v v' : Bool}, (v && v') = true → v = true ∧ v' = true := Bool.and_eq_true_iff.mp
  -- An address in a permitted place is not null.
  have null : ∀ {b o x} {n : LCC.Int64} {v}, Addressed base m (.Vptr b o) x → ∀ c,
      (if I64.eq n I64.zero && Val.weak_valid_ptr (Mem.valid_pointer m) b (POfs.unsigned o)
        then Val.cmp_different_blocks c else none) = some v →
      n = 0 ∧ x.toNat ≠ 0 ∧ Val.cmp_different_blocks c = some v := by
    intro b o x n v hs c h
    split at h
    · next hc =>
      obtain ⟨h1,h2⟩ := ends hc
      obtain ⟨lo,hi⟩ := hs.inside _ _ rfl h2
      have := nat lo hi
      rw [← hs.word _ _ rfl] at this
      refine ⟨of_decide_eq_true h1,by omega,h⟩
    · exact nomatch h
  cases a <;> cases b
  case Vlong.Vlong => exact compare_ints64 ha hb
  case Vptr.Vptr b o b' o' =>
    have ordered : b = b' → ∀ v c, Val.cmplu_bool (Mem.valid_pointer m) c (.Vptr b o) (.Vptr b' o') = some v →
        v = POfs.cmpu c o o' ∧ (x.toNat : Int) = base b + POfs.unsigned o ∧
          (y.toNat : Int) = base b + POfs.unsigned o' := by
      rintro rfl v c h
      change (if b = b then if _ then _ else _ else _) = _ at h
      rw [if_pos rfl] at h
      split at h
      · next hc =>
        obtain ⟨h1,h2⟩ := ends hc
        obtain ⟨lo,hi⟩ := sa.inside _ _ rfl h1
        obtain ⟨lo',hi'⟩ := sb.inside _ _ rfl h2
        refine ⟨(Option.some.inj h).symm,?_,?_⟩
        · rw [sa.word _ _ rfl]; exact nat lo hi
        · rw [sb.word _ _ rfl]; exact nat lo' hi'
      · exact nomatch h
    have distinct : b ≠ b' → ∀ v c, Val.cmplu_bool (Mem.valid_pointer m) c (.Vptr b o) (.Vptr b' o') = some v →
        x ≠ y ∧ Val.cmp_different_blocks c = some v := by
      intro e v c h
      change (if b = b' then _ else if _ then _ else _) = _ at h
      rw [if_neg e] at h
      split at h
      · next hc =>
        obtain ⟨h1,h2⟩ := ends hc
        have := apart _ _ _ _ rfl rfl e h1 h2
        obtain ⟨lo,hi⟩ := sa.inside _ _ rfl (Bool.or_eq_true_iff.mpr (.inl h1))
        obtain ⟨lo',hi'⟩ := sb.inside _ _ rfl (Bool.or_eq_true_iff.mpr (.inl h2))
        refine ⟨fun e => ?_,h⟩
        have hx := nat lo hi
        have hy := nat lo' hi'
        rw [← sa.word _ _ rfl] at hx
        rw [← sb.word _ _ rfl] at hy
        rw [e] at hx
        omega
      · exact nomatch h
    refine flags_of ?_ ?_ ?_ rfl
    · intro v h
      by_cases e : b = b'
      · obtain ⟨rfl,hx,hy⟩ := ordered e v _ h
        apply Bool.eq_iff_iff.mpr
        change (o == o') = true ↔ _
        rw [beq_iff_eq, beq_iff_eq, ← BitVec.toNat_inj, ← BitVec.toNat_inj]
        change _ = _ + ((o.toNat : Nat) : Int) at hx
        change _ = _ + ((o'.toNat : Nat) : Int) at hy
        omega
      · obtain ⟨hn,h⟩ := distinct e v _ h
        cases h
        exact (beq_eq_false_iff_ne.mpr hn).symm
    · intro v h
      by_cases e : b = b'
      · obtain ⟨rfl,hx,hy⟩ := ordered e v _ h
        change I64.ltu o o' = _
        change _ = _ + ((o.toNat : Nat) : Int) at hx
        change _ = _ + ((o'.toNat : Nat) : Int) at hy
        apply Bool.eq_iff_iff.mpr
        rw [decide_eq_true_eq]
        change BitVec.ult o o' = true ↔ _
        rw [BitVec.ult, decide_eq_true_eq]
        omega
      · exact nomatch (distinct e v _ h).2
    · intro n h
      change (if b = b' then _ else _) = _ at h
      split at h
      · next e =>
        injection h with h
        subst e
        rw [← h, sa.word _ _ rfl, sb.word _ _ rfl]
        have hu : ∀ o : Ptrofs, BitVec.ofInt 64 (POfs.unsigned o) = o := fun o => by
          change BitVec.ofInt 64 ((o.toNat : Nat) : Int) = o
          rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
        have he : POfs.to_int64 (POfs.sub o o') = o - o' :=
          (BitVec.ofInt_natCast ..).trans ((BitVec.ofNat_toNat ..).trans (BitVec.setWidth_eq _))
        rw [he, BitVec.ofInt_add, BitVec.ofInt_add, hu, hu]
        simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
        generalize BitVec.ofInt 64 (base b) = c
        rw [show c + o + (-c + -o') = (c + -c) + (o + -o') by ac_rfl, BitVec.add_right_neg]
        exact (BitVec.zero_add _).symm
      · exact nomatch h
  case Vptr.Vlong b o q =>
    refine flags_of (fun v h => ?_) (fun v h => nomatch (null sa _ h).2.2) nofun rfl
    obtain ⟨rfl,hx,h⟩ := null sa _ h
    cases h
    refine (beq_eq_false_iff_ne.mpr fun e => hx ?_).symm
    rw [e, show y = 0 from hb]
    rfl
  case Vlong.Vptr p b o =>
    refine flags_of (fun v h => ?_) (fun v h => nomatch (null sb _ h).2.2) nofun rfl
    obtain ⟨rfl,hx,h⟩ := null sb _ h
    cases h
    refine (beq_eq_false_iff_ne.mpr fun e => hx ?_).symm
    rw [← e, show x = 0 from ha]
    rfl
  all_goals exact flags_of nofun nofun nofun rfl

/-- Addresses in data or in the backed stack. -/
theorem compare_longs_rel {w : World} {a b x y rs m mm choice} (hw : w.Fits) (hd : Data w m mm)
    (sa : Spot w a) (sb : Spot w b) (hj : Unjoined w a b) (ha : Rel w a x) (hb : Rel w b y) :
    FlagRel (compare_longs a b rs m) (settle (subFlags x y) choice) :=
  compare_addressed (sa.addressed hw hd ha) (sb.addressed hw hd hb) (fun c o c' o' e e' hn h1 h2 => by
    subst e e'
    exact sa.apart hw hd sb hn (Or.resolve_left hj hn) h1 h2) ha hb

/-- Addresses in data or of functions. -/
theorem compare_clean_rel {w : World} {a b x y rs m mm choice} (hw : w.Fits) (hd : Data w m mm)
    (ha : Clean w a x) (hb : Clean w b y) (hj : Unjoined w a b) :
    FlagRel (compare_longs a b rs m) (settle (subFlags x y) choice) :=
  compare_addressed (ha.addressed hw hd) (hb.addressed hw hd) (fun c o c' o' e e' hn h1 h2 => by
    subst e e'
    exact ha.1.apart hw hd hb.1 hn (Or.resolve_left hj hn) h1 h2) ha.rel hb.rel

/-- The difference of two addresses in data or of functions. -/
theorem Rel.subl_clean {w : World} {a b x y z} (hz : z = x - y) (ha : Clean w a x) (hb : Clean w b y) :
    Rel w (Val.subl a b) z := by
  have h : Rel w.wide (Val.subl a b) z := Rel.subl (w := w.wide) hz (by
    cases b with
    | Vptr c o =>
      left
      change ((w.place c).or ((w.code c).map _)).isSome = true
      rw [Option.isSome_or, Option.isSome_map]
      exact Bool.or_eq_true_iff.mpr hb.1
    | _ => trivial) ha.2 hb.2
  refine Clean.rel ⟨?_,h⟩
  cases a <;> cases b <;> first
    | trivial
    | exact ha.1
    | (rename_i b o b' o'
       change Known w (if b = b' then _ else _)
       split <;> trivial)

end LCC.Binary.Calls
