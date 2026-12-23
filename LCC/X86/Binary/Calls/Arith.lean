/- Every integer operation of the Asm value domain is matched by the
   machine operation on words. A result which Asm leaves undefined
   matches anything, so only defined operands need an argument. -/
import LCC.X86.Binary.Calls.Value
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

theorem Rel.subl (hz : z = x - y) (hs : Scalar b) (ha : Rel w a x) (hb : Rel w b y) :
    Rel w (Val.subl a b) z := by
  subst hz
  cases a <;> cases b <;> first
    | trivial
    | exact (hs _ _ rfl).elim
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

/-- Comparison of 64-bit integers. Addresses are excluded, since Asm
    compares pointers by block and offset. -/
theorem compare_longs_rel {w : World} {a b x y rs m choice} (sa : Scalar a) (sb : Scalar b)
    (ha : Rel w a x) (hb : Rel w b y) :
    FlagRel (compare_longs a b rs m) (settle (subFlags x y) choice) := by
  intro c n h
  by_cases hc : c = .PF
  · subst hc; cases h
  obtain ⟨v,hv⟩ := sub_defined x y hc
  rw [settle_some hv]
  cases a <;> cases b <;> first
    | exact (sa _ _ rfl).elim
    | exact (sb _ _ rfl).elim
    | (cases c <;> first | exact (hc rfl).elim | cases h)
    | skip
  rename_i p q
  rw [show x = p from ha, show y = q from hb] at hv
  cases c with
  | PF => exact (hc rfl).elim
  | ZF =>
    injection hv with hv
    change Val.of_bool (p == q) = _ at h
    rw [of_bool] at h
    injection h with h
    rw [← h, ← hv]
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp [BitVec.sub_eq_iff_eq_add]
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

end LCC.Binary.Calls
