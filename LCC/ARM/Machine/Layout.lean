/- Flat memory that holds a CompCert memory, and accesses to both.

   A byte of a stored value is only known when all of the value is loaded
   again with a suitable chunk, so `RepByte` relates a fragment to a byte of
   some register contents that stand for the value. -/
import LCC.ARM.Machine.Values
import LCC.ARM.Memory

namespace LCC.ARM.A32
open Asm

/-- Byte `k` of a register, counted from the low end. -/
def byte (k : Nat) (w : BitVec 64) : BitVec 8 := (w >>> (8 * k)).setWidth 8

/-- The value that a fragment in the shared memory is a part of. -/
def shared : LCC.Val → Val
  | .Vundef => .Vundef
  | .Vint n => .Vint n
  | .Vlong n => .Vlong n
  | .Vfloat f => .Vfloat f
  | .Vsingle f => .Vsingle f
  | .Vptr b o => .Vptr b (o.setWidth 32)

/-- A byte of memory that stands for a memory cell. Fragments are numbered
    from the high end of the value. -/
def RepByte (A : Place) : Memval → BitVec 8 → Prop
  | .Undef, _ => True
  | .Byte n, b => b = n
  | .Fragment v .Q32 i, b => ∃ w : BitVec 32, Rep A (shared v) w ∧ b = byte (3 - i) (w.setWidth 64)
  | .Fragment v .Q64 i, b => ∃ w : BitVec 64, RepD A (shared v) w ∧ b = byte (7 - i) w

/-- Successive bytes stand for successive cells. -/
def Bytes (A : Place) (l : List Memval) (m : Memory) (a : Address) : Prop :=
  ∀ k (h : k < l.length), RepByte A l[k] (m (a + BitVec.ofNat 32 k))

/-- The cell at an offset of a block. -/
def cell (m : Mem) (b : Block) (o : Int) : Memval := ZMap.get o (PMap.get b m.mem_contents)

/-- The rights of a program: no step changes memory at an address in `fixed`,
    the instructions of the program are executed only from addresses in `code`,
    and its loads read only addresses in `readable`. -/
structure Zones where
  fixed : Address → Prop
  code : Address → Prop
  readable : Address → Prop

/-- Where the code of the program lies. -/
def Zones.text (Z : Zones) (x : Address) : Prop := Z.code x ∧ Z.fixed x ∧ Z.readable x

structure Layout (A : Place) (Z : Zones) (m : Mem) : Prop where
  /-- Accessible locations have addresses; so has the end of an object. -/
  placed : ∀ b o, Mem.perm m b o .Cur .Nonempty →
    ∃ a, A b = some a ∧ 0 < a.toNat ∧ 0 ≤ o ∧ a.toNat + o + 1 < 2 ^ 32
  aligned : ∀ b a, A b = some a → a.toNat % 4 = 0
  apart : ∀ b b' o o' a a', b ≠ b' → Mem.perm m b o .Cur .Nonempty → Mem.perm m b' o' .Cur .Nonempty →
    A b = some a → A b' = some a' → (a.toNat : Int) + o ≠ a'.toNat + o'
  free : ∀ b o a, Mem.perm m b o .Cur .Writable → A b = some a → ¬ Z.fixed (a + BitVec.ofInt 32 o)
  seen : ∀ b o a, Mem.perm m b o .Cur .Readable → A b = some a → Z.readable (a + BitVec.ofInt 32 o)

def MemRel (A : Place) (m : Mem) (mem : Memory) : Prop :=
  ∀ b o a, A b = some a → Mem.perm m b o .Cur .Readable → RepByte A (cell m b o) (mem (a + BitVec.ofInt 32 o))

variable {A : Place} {Z : Zones} {cfg : Config} {m m' : Mem} {mem : Memory} {v addr : Val} {w wa : BitVec 32}
  {chunk : MemoryChunk}

theorem RepByte.mono {A' : Place} (sub : ∀ b a, A b = some a → A' b = some a) {c : Memval} {b : BitVec 8}
    (h : RepByte A c b) : RepByte A' c b := by
  cases c with
  | Fragment v q i =>
    cases q <;> obtain ⟨w, hw, rfl⟩ := h <;> exact ⟨w, hw.mono sub, rfl⟩
  | _ => exact h

/-! ## Reading bytes -/

theorem byte_getLsbD (k i : Nat) (w : BitVec 64) : (byte k w).getLsbD i = (decide (i < 8) && w.getLsbD (8 * k + i)) := by
  simp [byte, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]

theorem readBytes_testBit (mem : Memory) (a : Address) (n i : Nat) :
    (readBytes mem a n).testBit i = (decide (i < 8 * n) && (mem (a + BitVec.ofNat 32 (i / 8))).getLsbD (i % 8)) := by
  induction n generalizing a i with
  | zero => simp [readBytes]
  | succ n ih =>
    rw [readBytes, show (mem a).toNat + readBytes mem (a + 1) n * 256 =
      2 ^ 8 * readBytes mem (a + 1) n + (mem a).toNat by omega, Nat.testBit_two_pow_mul_add _ (mem a).isLt]
    split
    · rename_i h
      rw [show i / 8 = 0 by omega, show i % 8 = i by omega]
      simp [show i < 8 * (n + 1) by omega, BitVec.getLsbD]
    · rename_i h
      rw [ih, show (i - 8) % 8 = i % 8 by omega, show a + 1 + BitVec.ofNat 32 ((i - 8) / 8) = a + BitVec.ofNat 32 (i / 8) by
        rw [show i / 8 = 1 + (i - 8) / 8 by omega, BitVec.ofNat_add, BitVec.add_assoc]; rfl]
      congr 1
      exact decide_eq_decide.mpr (by omega)

theorem readBytes_lt (mem : Memory) (a : Address) (n : Nat) : readBytes mem a n < 2 ^ (8 * n) := by
  induction n generalizing a with
  | zero => simp [readBytes]
  | succ n ih =>
    have := ih (a + 1)
    have := (mem a).isLt
    rw [readBytes, show 8 * (n + 1) = 8 * n + 8 by omega, Nat.pow_add]
    omega

theorem add_succ (a : Address) (k : Nat) : a + BitVec.ofNat 32 (k + 1) = a + 1 + BitVec.ofNat 32 k := by
  rw [show k + 1 = 1 + k by omega, BitVec.ofNat_add, BitVec.add_assoc]; rfl

theorem readBytes_congr {mem mem' : Memory} {a : Address} {n : Nat}
    (h : ∀ k < n, mem' (a + BitVec.ofNat 32 k) = mem (a + BitVec.ofNat 32 k)) : readBytes mem' a n = readBytes mem a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    have h0 : mem' a = mem a := by simpa using h 0 (by omega)
    simp only [readBytes, h0]
    rw [ih fun k hk => ?_]
    have := h (k + 1) (by omega)
    rwa [add_succ] at this

/-- Integer bytes are read as an integer. -/
theorem Bytes.integer {l : List Memval} {bl : List Byte} {a : Address} (h : Bytes A l mem a)
    (hb : proj_bytes l = some bl) : int_of_bytes bl = readBytes mem a l.length := by
  induction l generalizing bl a with
  | nil => cases hb; rfl
  | cons c l ih =>
    cases c <;> simp only [proj_bytes] at hb <;> try contradiction
    rename_i b
    cases hl : proj_bytes l <;> simp only [hl] at hb <;> cases hb
    have h₁ : mem a = b := by
      have h0 := h 0 (by simp)
      rw [show a + BitVec.ofNat 32 0 = a from BitVec.add_zero a] at h0
      exact h0
    have h₂ : Bytes A l mem (a + 1) := fun k hk => by
      have := h (k + 1) (by simpa using hk)
      rwa [add_succ] at this
    simp only [int_of_bytes, ih h₂ hl, List.length_cons, readBytes, h₁]
    omega

theorem inj_value_rec_get (n : Nat) (v : LCC.Val) (q : Quantity) (k : Nat) (h : k < (inj_value_rec n v q).length) :
    (inj_value_rec n v q)[k] = .Fragment v q (n - 1 - k) := by
  induction n generalizing k with
  | zero => simp [inj_value_rec] at h
  | succ n ih =>
    cases k with
    | zero => simp [inj_value_rec]
    | succ k =>
      have := ih k (by simpa [inj_value_rec] using h)
      simp only [inj_value_rec, List.getElem_cons_succ, this]
      congr 1
      omega

/-- Four bytes of a word. -/
theorem read_word {a : Address} {n : Nat} {c : BitVec 32} (hn : 4 ≤ n)
    (h : ∀ k < 4, mem (a + BitVec.ofNat 32 k) = byte k (c.setWidth 64)) : BitVec.ofNat 32 (readBytes mem a n) = c := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_ofNat, readBytes_testBit, h _ (by omega), byte_getLsbD,
    show 8 * (i / 8) + i % 8 = i by omega, BitVec.getLsbD_setWidth]
  simp only [hi, show i % 8 < 8 by omega, show i < 64 by omega, show i < 8 * n by omega, decide_true, Bool.true_and]

theorem read_double {a : Address} {c : BitVec 64} (h : ∀ k < 8, mem (a + BitVec.ofNat 32 k) = byte k c) :
    BitVec.ofNat 64 (readBytes mem a 8) = c := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_ofNat, readBytes_testBit, h _ (by omega), byte_getLsbD,
    show 8 * (i / 8) + i % 8 = i by omega]
  simp only [hi, show i % 8 < 8 by omega, show i < 8 * 8 by omega, decide_true, Bool.true_and]

theorem setWidth_ofNat' {a b r : Nat} (h : a ≤ b) : (BitVec.ofNat b r).setWidth a = BitVec.ofNat a r := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 h)

theorem byte_low {k : Nat} (hk : k < 4) (w : BitVec 64) : byte k ((low w).setWidth 64) = byte k w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [byte_getLsbD, low, BitVec.getLsbD_setWidth, show 8 * k + i < 64 by omega, show 8 * k + i < 32 by omega,
    decide_true, Bool.true_and]

theorem Rep.unique {w' : BitVec 32} (h : Rep A v w) (h' : Rep A v w') : w = w' ∨ ∀ x, Rep A v x := by
  cases v <;> first | exact .inr fun _ => trivial | exact .inl (h.trans h'.symm) | skip
  obtain ⟨a, ha, rfl⟩ := h
  obtain ⟨a', ha', rfl⟩ := h'
  cases ha.symm.trans ha'
  exact .inl rfl

theorem RepD.low {d : BitVec 64} (h : RepD A v d) : Rep A v (low d) := by
  cases v <;> first | exact h | trivial

/-- Reading a whole value back. -/
theorem Bytes.whole32 {v : LCC.Val} {a : Address} (h : Bytes A (inj_value .Q32 v) mem a) :
    Rep A (shared v) (BitVec.ofNat 32 (readBytes mem a 4)) := by
  have part : ∀ k < 4, ∃ w : BitVec 32, Rep A (shared v) w ∧ mem (a + BitVec.ofNat 32 k) = byte k (w.setWidth 64) := by
    intro k hk
    have := h k (by rw [length_inj_value]; exact hk)
    simp only [inj_value, inj_value_rec_get, size_quantity_nat] at this
    obtain ⟨w, hw, e⟩ := this
    exact ⟨w, hw, by rw [e]; congr 1; omega⟩
  obtain ⟨w, hw, -⟩ := part 0 (by decide)
  by_cases all : ∀ x, Rep A (shared v) x
  · exact all _
  · rwa [read_word (c := w) (by decide)]
    intro k hk
    obtain ⟨w', hw', e⟩ := part k hk
    rcases hw.unique hw' with rfl | h
    · exact e
    · exact absurd h all

theorem Bytes.whole64 {v : LCC.Val} {a : Address} (h : Bytes A (inj_value .Q64 v) mem a) :
    RepD A (shared v) (BitVec.ofNat 64 (readBytes mem a 8)) := by
  have part : ∀ k < 8, ∃ w : BitVec 64, RepD A (shared v) w ∧ mem (a + BitVec.ofNat 32 k) = byte k w := by
    intro k hk
    have := h k (by rw [length_inj_value]; exact hk)
    simp only [inj_value, inj_value_rec_get, size_quantity_nat] at this
    obtain ⟨w, hw, e⟩ := this
    exact ⟨w, hw, by rw [e]; congr 1; omega⟩
  have word : Rep A (shared v) (A32.low (BitVec.ofNat 64 (readBytes mem a 8))) := by
    obtain ⟨w, hw, -⟩ := part 0 (by decide)
    by_cases all : ∀ x, Rep A (shared v) x
    · exact all _
    · have hw := hw.low
      rw [A32.low, setWidth_ofNat' (by decide), read_word (c := A32.low w) (by decide)]
      · exact hw
      intro k hk
      obtain ⟨w', hw', e⟩ := part k (by omega)
      rcases hw.unique hw'.low with eq | h
      · rw [eq, byte_low hk]; exact e
      · exact absurd h all
  have wide : ∀ c : BitVec 64, (∀ w, RepD A (shared v) w → w = c) → BitVec.ofNat 64 (readBytes mem a 8) = c := by
    intro c hc
    refine read_double fun k hk => ?_
    obtain ⟨w, hw, e⟩ := part k hk
    rw [e, hc w hw]
  cases v <;> first | exact word | exact wide _ fun _ h => h

/-! ## Loads -/

theorem ofInt_unsigned (o : Int32) : BitVec.ofInt 32 (I32.unsigned o) = o := by
  simp only [I32.unsigned, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem ofInt_add_ofNat (o : Int) (k : Nat) : BitVec.ofInt 32 (o + k) = BitVec.ofInt 32 o + BitVec.ofNat 32 k := by
  rw [BitVec.ofInt_add, BitVec.ofInt_natCast]

theorem getN_get (n : Nat) (o : Int) (c : ZMap.t Memval) (k : Nat) (h : k < (Mem.getN n o c).length) :
    (Mem.getN n o c)[k] = ZMap.get (o + k) c := by
  induction n generalizing o k with
  | zero => simp [Mem.getN] at h
  | succ n ih =>
    cases k with
    | zero => simp [Mem.getN]
    | succ k =>
      simp only [Mem.getN, List.getElem_cons_succ]
      rw [ih]
      congr 1
      omega

theorem MemRel.loadbytes (rel : MemRel A m mem) {b : Block} {a : Address} (ha : A b = some a) {n o : Int} {l : List Memval}
    (h : Mem.loadbytes m b o n = some l) : Bytes A l mem (a + BitVec.ofInt 32 o) := by
  have hp := Mem.loadbytes_range_perm _ _ _ _ _ h
  unfold Mem.loadbytes at h
  rw [if_pos hp] at h
  cases h
  intro k hk
  rw [getN_get, BitVec.add_assoc, ← ofInt_add_ofNat]
  rw [Mem.getN_length] at hk
  exact rel b _ a ha (hp _ (by omega))

/-- What a core register or an S register holds after loading bytes that make
    the number `r`. -/
def loaded : MemoryChunk → Nat → BitVec 32
  | .Mint8signed, r => (BitVec.ofNat 8 r).signExtend 32
  | .Mint16signed, r => (BitVec.ofNat 16 r).signExtend 32
  | _, r => BitVec.ofNat 32 r

theorem repr_natCast (r : Nat) : I32.repr (r : Int) = BitVec.ofNat 32 r := BitVec.ofInt_natCast 32 r

theorem zero_ext_natCast {k r : Nat} (hk : k ≤ 32) (h : r < 2 ^ k) :
    I32.zero_ext k (I32.repr (r : Int)) = BitVec.ofNat 32 r := by
  rw [I32.zero_ext, repr_natCast, setWidth_ofNat' hk]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem check_value_eq {n : Nat} {v : LCC.Val} {q : Quantity} {l : List Memval} (h : check_value n v q l = true) :
    l = inj_value_rec n v q := by
  induction n generalizing l with
  | zero => cases l <;> first | rfl | simp [check_value] at h
  | succ n ih =>
    match l, h with
    | .Fragment v' q' i :: l, h =>
      simp only [check_value, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, h⟩ := h
      rw [ih h]; rfl
    | [], h => simp [check_value] at h
    | .Undef :: _, h => simp [check_value] at h
    | .Byte _ :: _, h => simp [check_value] at h

theorem proj_value_cases (q : Quantity) (l : List Memval) :
    proj_value q l = .Vundef ∨ l = inj_value q (proj_value q l) := by
  unfold proj_value
  split
  · split
    · rename_i h
      exact .inr (check_value_eq h)
    · exact .inl rfl
  · exact .inl rfl

/-- The value of fragments after a load is the stored value or undefined. -/
theorem load_shared (chunk : MemoryChunk) (hc : chunk = .Mint32 ∨ chunk = .Many32 ∨ chunk = .Many64) (v : LCC.Val) :
    Val.fromTarget cfg (cfg.target.load_result chunk (Target.Value.ofVal cfg.target v)) = .Vundef ∨
      Val.fromTarget cfg (cfg.target.load_result chunk (Target.Value.ofVal cfg.target v)) = shared v := by
  cases v with
  | Vptr b o =>
    simp only [Target.Value.ofVal]
    split
    · rcases hc with rfl | rfl | rfl <;> exact .inr rfl
    · rcases hc with rfl | rfl | rfl <;> exact .inl rfl
  | _ => rcases hc with rfl | rfl | rfl <;> first | exact .inl rfl | exact .inr rfl

theorem decode_word (little : cfg.big_endian = false) {l : List Memval} {a : Address} (h : Bytes A l mem a)
    (hl : l.length = size_chunk_nat chunk) (hc : size_chunk_nat chunk ≤ 4) (hb : chunk ≠ .Mbool) :
    Rep A (Val.fromTarget cfg (cfg.target.decode_val chunk l)) (loaded chunk (readBytes mem a (size_chunk_nat chunk))) := by
  have lt := readBytes_lt mem a (size_chunk_nat chunk)
  have big : cfg.target.big_endian = false := little
  unfold Target.decode_val
  cases hp : proj_bytes l with
  | some bl =>
    have e : cfg.target.decode_int bl = readBytes mem a (size_chunk_nat chunk) := by
      rw [← hl, Target.decode_int, Target.rev_if_be, big]
      exact h.integer hp
    dsimp only
    rw [e]
    generalize readBytes mem a (size_chunk_nat chunk) = r at lt ⊢
    cases chunk <;> first | contradiction | exact absurd hc (by decide) | skip
    case Mint8unsigned => exact (zero_ext_natCast (k := 8) (by decide) lt).symm
    case Mint16unsigned => exact (zero_ext_natCast (k := 16) (by decide) lt).symm
    case Mint8signed =>
      simp only [Val.fromTarget, Rep, loaded, I32.sign_ext, repr_natCast, setWidth_ofNat' (show 8 ≤ 32 by decide)]
    case Mint16signed =>
      simp only [Val.fromTarget, Rep, loaded, I32.sign_ext, repr_natCast, setWidth_ofNat' (show 16 ≤ 32 by decide)]
    case Mint32 => exact (repr_natCast r).symm
    case Mfloat32 => simp only [Val.fromTarget, Rep, loaded, repr_natCast, Float32'.to_of_bits]
    case Many32 => trivial
  | none =>
    have whole : Rep A (shared (proj_value .Q32 l)) (BitVec.ofNat 32 (readBytes mem a 4)) := by
      rcases proj_value_cases .Q32 l with e | e
      · rw [e]; trivial
      · exact Bytes.whole32 (by rw [← e]; exact h)
    cases chunk
    case Mint32 =>
      rcases load_shared (cfg := cfg) .Mint32 (.inl rfl) (proj_value .Q32 l) with e | e
      · exact (show Rep A (Val.fromTarget cfg (cfg.target.load_result .Mint32 _)) _ by rw [e]; trivial)
      · exact (show Rep A (Val.fromTarget cfg (cfg.target.load_result .Mint32 _)) _ by rw [e]; exact whole)
    case Many32 =>
      rcases load_shared (cfg := cfg) .Many32 (.inr (.inl rfl)) (proj_value .Q32 l) with e | e
      · exact (show Rep A (Val.fromTarget cfg (cfg.target.load_result .Many32 _)) _ by rw [e]; trivial)
      · exact (show Rep A (Val.fromTarget cfg (cfg.target.load_result .Many32 _)) _ by rw [e]; exact whole)
    all_goals first | exact absurd rfl hb | exact absurd hc (by decide) | exact trivial

theorem decode_double (little : cfg.big_endian = false) {l : List Memval} {a : Address} (h : Bytes A l mem a)
    (hl : l.length = 8) (hc : chunk = .Mfloat64 ∨ chunk = .Many64) :
    RepD A (Val.fromTarget cfg (cfg.target.decode_val chunk l)) (BitVec.ofNat 64 (readBytes mem a 8)) := by
  have big : cfg.target.big_endian = false := little
  unfold Target.decode_val
  cases hp : proj_bytes l with
  | some bl =>
    have e : cfg.target.decode_int bl = readBytes mem a 8 := by
      rw [← hl, Target.decode_int, Target.rev_if_be, big]
      exact h.integer hp
    dsimp only
    rw [e]
    rcases hc with rfl | rfl
    · simp only [Val.fromTarget, RepD, I64.repr, BitVec.ofInt_natCast, Float.to_of_bits]
    · trivial
  | none =>
    rcases hc with rfl | rfl
    · trivial
    · have whole : RepD A (shared (proj_value .Q64 l)) (BitVec.ofNat 64 (readBytes mem a 8)) := by
        rcases proj_value_cases .Q64 l with e | e
        · rw [e]; trivial
        · exact Bytes.whole64 (by rw [← e]; exact h)
      rcases load_shared (cfg := cfg) .Many64 (.inr (.inr rfl)) (proj_value .Q64 l) with e | e
      · exact (show RepD A (Val.fromTarget cfg (cfg.target.load_result .Many64 _)) _ by rw [e]; trivial)
      · exact (show RepD A (Val.fromTarget cfg (cfg.target.load_result .Many64 _)) _ by rw [e]; exact whole)

theorem loadv_bytes (rel : MemRel A m mem) (h : Memory.loadv cfg chunk m addr = some v) (ha : Rep A addr wa) :
    ∃ l, Bytes A l mem wa ∧ l.length = size_chunk_nat chunk ∧ v = Val.fromTarget cfg (cfg.target.decode_val chunk l) := by
  cases addr <;> try contradiction
  rename_i b o
  obtain ⟨a, ha, rfl⟩ := ha
  simp only [Memory.loadv, Memory.load] at h
  split at h <;> try contradiction
  obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp h
  have := rel.loadbytes ha hl
  rw [ofInt_unsigned] at this
  refine ⟨l, this, ?_, rfl⟩
  rw [Mem.loadbytes_length _ _ _ _ _ hl, size_chunk_conv, Int.toNat_natCast]

/-- A load from related memory gives a register that stands for the value. -/
theorem MemRel.load (rel : MemRel A m mem) (little : cfg.big_endian = false) (h : Memory.loadv cfg chunk m addr = some v)
    (ha : Rep A addr wa) (hc : size_chunk_nat chunk ≤ 4) (hb : chunk ≠ .Mbool) :
    Rep A v (loaded chunk (readBytes mem wa (size_chunk_nat chunk))) := by
  obtain ⟨l, hl, len, rfl⟩ := loadv_bytes rel h ha
  exact decode_word little hl len hc hb

theorem MemRel.loadD (rel : MemRel A m mem) (little : cfg.big_endian = false) (h : Memory.loadv cfg chunk m addr = some v)
    (ha : Rep A addr wa) (hc : chunk = .Mfloat64 ∨ chunk = .Many64) :
    RepD A v (BitVec.ofNat 64 (readBytes mem wa 8)) := by
  obtain ⟨l, hl, len, rfl⟩ := loadv_bytes rel h ha
  exact decode_double little hl (by rw [len]; rcases hc with rfl | rfl <;> rfl) hc

/-! ## Stores -/

theorem writeBytes_other (mem : Memory) (a : Address) (n : Nat) (w : BitVec 64) (x : Address)
    (h : ∀ k < n, x ≠ a + BitVec.ofNat 32 k) : writeBytes mem a n w x = mem x := by
  induction n generalizing mem a w with
  | zero => rfl
  | succ n ih =>
    rw [writeBytes, ih]
    · exact if_neg (by simpa using h 0 (by omega))
    · intro k hk
      rw [← add_succ]
      exact h (k + 1) (by omega)

theorem byte_zero (w : BitVec 64) : byte 0 w = w.setWidth 8 := by simp [byte]

theorem byte_succ (k : Nat) (w : BitVec 64) : byte (k + 1) w = byte k (w >>> 8) := by
  rw [byte, byte, ← BitVec.shiftRight_add, show 8 + 8 * k = 8 * (k + 1) by omega]

theorem writeBytes_get (mem : Memory) (a : Address) (n : Nat) (w : BitVec 64) (k : Nat) (hk : k < n) (hn : n ≤ 8) :
    writeBytes mem a n w (a + BitVec.ofNat 32 k) = byte k w := by
  induction n generalizing mem a w k with
  | zero => omega
  | succ n ih =>
    rw [writeBytes]
    cases k with
    | zero =>
      rw [writeBytes_other, BitVec.add_zero, byte_zero]
      · exact if_pos rfl
      · intro k hk e
        rw [← add_succ] at e
        have := congrArg BitVec.toNat e
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this
        omega
    | succ k => rw [add_succ, ih _ _ _ _ (by omega) (by omega), byte_succ]

theorem byte_read {a : Address} {n k : Nat} (hk : k < n) (hn : n ≤ 8) :
    byte k (BitVec.ofNat 64 (readBytes mem a n)) = mem (a + BitVec.ofNat 32 k) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [byte_getLsbD, BitVec.getLsbD_ofNat, readBytes_testBit, show (8 * k + i) / 8 = k by omega, show (8 * k + i) % 8 = i by omega]
  simp only [hi, show 8 * k + i < 64 by omega, show 8 * k + i < 8 * n by omega, decide_true, Bool.true_and]

theorem bytes_of_int_get (n : Nat) (x : Int) (k : Nat) (h : k < (bytes_of_int n x).length) :
    (bytes_of_int n x)[k] = BitVec.ofInt 8 (x / 256 ^ k) := by
  induction n generalizing x k with
  | zero => simp [bytes_of_int] at h
  | succ n ih =>
    cases k with
    | zero => simp [bytes_of_int]
    | succ k =>
      simp only [bytes_of_int, List.getElem_cons_succ]
      rw [ih, Int.ediv_ediv_of_nonneg (by decide), Int.pow_succ, Int.mul_comm]

theorem encoded_byte (c : BitVec 64) (k : Nat) (hk : k < 8) : byte k c = BitVec.ofInt 8 ((c.toNat : Int) / 256 ^ k) := by
  have e : (2 : Nat) ^ (8 * k) = 256 ^ k := Nat.pow_mul 2 8 k
  rw [show ((c.toNat : Int) / 256 ^ k) = ((c.toNat / 2 ^ (8 * k) : Nat) : Int) by
    rw [e, Int.natCast_ediv, Int.natCast_pow]; rfl, BitVec.ofInt_natCast]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [byte_getLsbD, BitVec.getLsbD_ofNat, Nat.testBit_div_two_pow]
  simp only [BitVec.getLsbD, Nat.add_comm]

theorem encode_int_get (little : cfg.big_endian = false) {n : Nat} {x : Int} {k : Nat}
    (h : k < (inj_bytes (cfg.target.encode_int n x)).length) :
    (inj_bytes (cfg.target.encode_int n x))[k] = .Byte (BitVec.ofInt 8 (x / 256 ^ k)) := by
  have big : cfg.target.big_endian = false := little
  simp only [inj_bytes, List.getElem_map, Target.encode_int, Target.rev_if_be, big, Bool.false_eq_true, if_false, bytes_of_int_get]

theorem shared_to (v : Val) : shared (Target.Value.toVal (v.toTarget cfg)) = v := by
  cases v with
  | Vptr b o =>
    simp only [Val.toTarget, Target.Value.toVal, shared]
    congr 1
    exact BitVec.setWidth_setWidth_of_le _ (by decide)
  | _ => rfl

/-- The bytes that a store of a register writes, one by one. -/
theorem Rep.encode (little : cfg.big_endian = false) (h : Rep A v w) (hc : size_chunk_nat chunk ≤ 4) (k : Nat)
    (hk : k < (cfg.target.encode_val chunk (v.toTarget cfg)).length) :
    RepByte A (cfg.target.encode_val chunk (v.toTarget cfg))[k] (byte k (w.setWidth 64)) := by
  have fragment : ∀ (hk : k < (inj_value .Q32 (Target.Value.toVal (v.toTarget cfg))).length),
      RepByte A (inj_value .Q32 (Target.Value.toVal (v.toTarget cfg)))[k] (byte k (w.setWidth 64)) := by
    intro hk
    have := hk
    rw [length_inj_value] at this
    simp only [inj_value, inj_value_rec_get]
    exact ⟨w, by rw [shared_to]; exact h, by congr 1; simp only [size_quantity_nat] at *; omega⟩
  have word : ∀ c : BitVec 32, w = c → ∀ n ≤ 4, ∀ hk : k < (inj_bytes (cfg.target.encode_int n (I32.unsigned c))).length,
      RepByte A (inj_bytes (cfg.target.encode_int n (I32.unsigned c)))[k] (byte k (w.setWidth 64)) := by
    rintro _ rfl n hn hk
    have := hk
    simp only [inj_bytes, List.length_map, Target.encode_int_length] at this
    rw [encode_int_get little]
    change byte k (w.setWidth 64) = _
    rw [encoded_byte _ _ (by omega), BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans w.isLt (by decide : 2 ^ 32 < 2 ^ 64))]
    rfl
  have none : ∀ n (hk : k < (List.replicate n Memval.Undef).length),
      RepByte A (List.replicate n Memval.Undef)[k] (byte k (w.setWidth 64)) := by
    intro n hk
    rw [List.getElem_replicate]
    trivial
  cases v <;> cases chunk <;>
    first
    | exact absurd hc (by decide)
    | exact none _ hk
    | exact word _ h _ (by decide) hk
    | exact fragment hk

theorem RepD.encode (little : cfg.big_endian = false) {d : BitVec 64} (h : RepD A v d)
    (hc : chunk = .Mfloat32 ∨ chunk = .Mfloat64 ∨ chunk = .Many64) (k : Nat)
    (hk : k < (cfg.target.encode_val chunk (v.toTarget cfg)).length) :
    RepByte A (cfg.target.encode_val chunk (v.toTarget cfg))[k] (byte k d) := by
  rcases hc with rfl | rfl | rfl
  · have := hk
    rw [Target.encode_val_length] at this
    have := h.low.encode (chunk := .Mfloat32) little (by decide) k hk
    rwa [byte_low (by assumption)] at this
  · cases v
    case Vfloat f =>
      have := hk
      rw [Target.encode_val_length] at this
      change RepByte A (inj_bytes (cfg.target.encode_int 8 (I64.unsigned (Float.to_bits f))))[k] _
      rw [encode_int_get little, show d = _ from h]
      exact encoded_byte _ _ this
    all_goals
      change RepByte A (List.replicate 8 Memval.Undef)[k] _
      rw [List.getElem_replicate]
      trivial
  · have len := hk
    rw [Target.encode_val_length] at len
    have e : cfg.target.encode_val .Many64 (v.toTarget cfg) = inj_value .Q64 (Target.Value.toVal (v.toTarget cfg)) := by
      cases v <;> rfl
    simp only [e, inj_value, inj_value_rec_get]
    have len : k < 8 := len
    exact ⟨d, by rw [shared_to]; exact h, by congr 1; simp only [size_quantity_nat]; omega⟩

/-- Locations with the same address are the same. -/
theorem Layout.same (lay : Layout A Z m) {b b' : Block} {o o' : Int} {a a' : Address}
    (ha : A b = some a) (ha' : A b' = some a')
    (h : Mem.perm m b o .Cur .Nonempty) (h' : Mem.perm m b' o' .Cur .Nonempty)
    (e : a + BitVec.ofInt 32 o = a' + BitVec.ofInt 32 o') : b = b' ∧ o = o' := by
  obtain ⟨_, e₁, -, lo, hi⟩ := lay.placed _ _ h
  obtain ⟨_, e₂, -, lo', hi'⟩ := lay.placed _ _ h'
  cases ha.symm.trans e₁
  cases ha'.symm.trans e₂
  have e := congrArg BitVec.toNat e
  simp only [BitVec.toNat_add, BitVec.toNat_ofInt] at e
  have e : (a.toNat : Int) + o = a'.toNat + o' := by omega
  by_cases hb : b = b'
  · subst hb
    cases ha.symm.trans ha'
    exact ⟨rfl, by omega⟩
  · exact absurd e (lay.apart _ _ _ _ _ _ hb h h' ha ha')

theorem setN_get (l : List Memval) (o : Int) (c : ZMap.t Memval) (k : Nat) (h : k < l.length) :
    ZMap.get (o + k) (Mem.setN l o c) = l[k] := by
  induction l generalizing o c k with
  | nil => simp at h
  | cons a l ih =>
    rw [Mem.setN]
    cases k with
    | zero =>
      rw [Mem.setN_outside _ _ _ _ (by omega)]
      simpa using ZMap.gss _ _ _
    | succ k =>
      rw [show o + ((k + 1 : Nat) : Int) = o + 1 + k by omega, ih _ _ _ (by simpa using h)]
      rfl

theorem cell_store {b : Block} {o : Int} {l : List Memval} (h : Mem.storebytes m b o l = some m') (b' : Block) (o' : Int) :
    (∃ k, ∃ hk : k < l.length, b' = b ∧ o' = o + k ∧ cell m' b' o' = l[k]) ∨
    ((b' ≠ b ∨ ∀ k < l.length, o' ≠ o + k) ∧ cell m' b' o' = cell m b' o') := by
  unfold cell
  rw [Mem.storebytes_mem_contents _ _ _ _ _ h]
  by_cases hb : b' = b
  · subst hb
    rw [PMap.gss]
    by_cases ho : o ≤ o' ∧ o' < o + l.length
    · left
      obtain ⟨k, rfl⟩ : ∃ k : Nat, o' = o + k := ⟨(o' - o).toNat, by omega⟩
      exact ⟨k, by omega, rfl, rfl, setN_get _ _ _ _ (by omega)⟩
    · right
      exact ⟨.inr fun k hk => by omega, Mem.setN_outside _ _ _ _ (by omega)⟩
  · right
    rw [PMap.gso _ _ _ _ hb]
    exact ⟨.inl hb, rfl⟩

theorem MemRel.storebytes (rel : MemRel A m mem) (lay : Layout A Z m) {b : Block} {o : Int} {a : Address}
    {l : List Memval} {w : BitVec 64} (h : Mem.storebytes m b o l = some m') (ha : A b = some a) (small : l.length ≤ 8)
    (hl : ∀ k (hk : k < l.length), RepByte A l[k] (byte k w)) :
    MemRel A m' (writeBytes mem (a + BitVec.ofInt 32 o) l.length w) ∧ Layout A Z m' ∧
      ∀ x, Z.fixed x → writeBytes mem (a + BitVec.ofInt 32 o) l.length w x = mem x := by
  have acc := Mem.storebytes_access _ _ _ _ _ h
  have perm : ∀ b o k p, Mem.perm m' b o k p ↔ Mem.perm m b o k p := by
    intro b o k p; unfold Mem.perm; rw [acc]
  have valid := Mem.storebytes_range_perm _ _ _ _ _ h
  have at' : ∀ k : Nat, a + BitVec.ofInt 32 o + BitVec.ofNat 32 k = a + BitVec.ofInt 32 (o + k) := by
    intro k; rw [ofInt_add_ofNat, BitVec.add_assoc]
  refine ⟨?_, ?_, ?_⟩
  · intro b' o' a' ha' hp
    rw [perm] at hp
    rcases cell_store h b' o' with ⟨k, hk, rfl, rfl, e⟩ | ⟨out, e⟩
    · cases ha.symm.trans ha'
      rw [e, ← at', writeBytes_get _ _ _ _ _ hk small]
      exact hl k hk
    · rw [e, writeBytes_other]
      · exact rel _ _ _ ha' hp
      · intro k hk eq
        rw [at'] at eq
        obtain ⟨rfl, rfl⟩ := lay.same ha' ha (Mem.perm_implies _ _ _ _ _ _ hp (by constructor))
          (Mem.perm_implies _ _ _ _ _ _ (valid (o + k) (by omega)) (by constructor)) eq
        rcases out with out | out
        · exact out rfl
        · exact out k hk rfl
  · constructor
    · intro b o hp; exact lay.placed b o (by rwa [perm] at hp)
    · exact lay.aligned
    · intro b b' o o' a a' ne hp hp'; exact lay.apart b b' o o' a a' ne (by rwa [perm] at hp) (by rwa [perm] at hp')
    · intro b o a hp; exact lay.free b o a (by rwa [perm] at hp)
    · intro b o a hp; exact lay.seen b o a (by rwa [perm] at hp)
  · intro x hx
    apply writeBytes_other
    rintro k hk rfl
    rw [at'] at hx
    exact lay.free _ _ _ (valid _ (by omega)) ha hx

theorem storev_bytes (h : Memory.storev cfg chunk m addr v = some m') (ha : Rep A addr wa) : ∃ b o a, A b = some a ∧
    wa = a + BitVec.ofInt 32 o ∧ Mem.storebytes m b o (cfg.target.encode_val chunk (v.toTarget cfg)) = some m' := by
  cases addr <;> try contradiction
  rename_i b o
  obtain ⟨a, ha, rfl⟩ := ha
  simp only [Memory.storev, Memory.store] at h
  split at h <;> try contradiction
  exact ⟨b, I32.unsigned o, a, ha, by rw [ofInt_unsigned], h⟩

theorem MemRel.store (rel : MemRel A m mem) (little : cfg.big_endian = false) (lay : Layout A Z m)
    (h : Memory.storev cfg chunk m addr v = some m') (ha : Rep A addr wa) (hv : Rep A v w) (hc : size_chunk_nat chunk ≤ 4) :
    MemRel A m' (writeBytes mem wa (size_chunk_nat chunk) (w.setWidth 64)) ∧ Layout A Z m' ∧
      ∀ x, Z.fixed x → writeBytes mem wa (size_chunk_nat chunk) (w.setWidth 64) x = mem x := by
  obtain ⟨b, o, a, ha', rfl, h⟩ := storev_bytes h ha
  have := rel.storebytes lay h ha' (by rw [Target.encode_val_length]; omega) fun k hk => hv.encode little hc k hk
  rwa [Target.encode_val_length] at this

theorem MemRel.storeD (rel : MemRel A m mem) (little : cfg.big_endian = false) (lay : Layout A Z m) {d : BitVec 64}
    (h : Memory.storev cfg chunk m addr v = some m') (ha : Rep A addr wa) (hv : RepD A v d)
    (hc : chunk = .Mfloat32 ∨ chunk = .Mfloat64 ∨ chunk = .Many64) :
    MemRel A m' (writeBytes mem wa (size_chunk_nat chunk) d) ∧ Layout A Z m' ∧
      ∀ x, Z.fixed x → writeBytes mem wa (size_chunk_nat chunk) d x = mem x := by
  obtain ⟨b, o, a, ha', rfl, h⟩ := storev_bytes h ha
  have := rel.storebytes lay h ha' (by rw [Target.encode_val_length]; rcases hc with rfl | rfl | rfl <;> decide)
    fun k hk => hv.encode little hc k hk
  rwa [Target.encode_val_length] at this

theorem Layout.bytes (lay : Layout A Z m) {b : Block} {o : Int32} {n : Nat} {a : Address} (ha : A b = some a)
    (hp : Mem.range_perm m b (I32.unsigned o) (I32.unsigned o + n) .Cur .Readable) :
    ∀ k < n, Z.readable (a + o + BitVec.ofNat 32 k) := by
  intro k hk
  have := lay.seen b (I32.unsigned o + k) a (hp _ (by omega)) ha
  rwa [ofInt_add_ofNat, ofInt_unsigned, ← BitVec.add_assoc] at this

/-- What the program loads is readable. -/
theorem Layout.load (lay : Layout A Z m) (h : Memory.loadv cfg chunk m addr = some v) (ha : Rep A addr wa) :
    ∀ k < size_chunk_nat chunk, Z.readable (wa + BitVec.ofNat 32 k) := by
  cases addr <;> try contradiction
  rename_i b o
  obtain ⟨a, ha, rfl⟩ := ha
  simp only [Memory.loadv, Memory.load] at h
  split at h <;> try contradiction
  obtain ⟨l, hl, -⟩ := Option.map_eq_some_iff.mp h
  have := Mem.loadbytes_range_perm _ _ _ _ _ hl
  exact lay.bytes ha (by rwa [size_chunk_conv] at this)

/-! ## Alignment -/

theorem Layout.address (lay : Layout A Z m) {b : Block} {a : Address} (ha : A b = some a) {o : Int32} {n : Nat}
    (hn : n ∣ 4) (h : (n : Int) ∣ I32.unsigned o) : A32.aligned (a + o) n = true := by
  have al := lay.aligned b a ha
  simp only [A32.aligned, beq_iff_eq, BitVec.toNat_add]
  simp only [I32.unsigned] at h
  have h : n ∣ o.toNat := by exact_mod_cast h
  have h4 : n ∣ a.toNat := Nat.dvd_trans hn (Nat.dvd_of_mod_eq_zero al)
  exact Nat.mod_eq_zero_of_dvd ((Nat.dvd_mod_iff (Nat.dvd_trans hn (by decide))).mpr (Nat.dvd_add h4 h))

/-- The alignment that the machine needs for a chunk. -/
def alignment (chunk : MemoryChunk) : Nat := min (size_chunk_nat chunk) 4

theorem alignment_dvd (chunk : MemoryChunk) : alignment chunk ∣ 4 ∧ (alignment chunk : Int) ∣ cfg.target.align_chunk chunk := by
  cases chunk <;> exact ⟨by decide, by first | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩⟩

theorem Layout.load_aligned (lay : Layout A Z m) (h : Memory.loadv cfg chunk m addr = some v) (ha : Rep A addr wa) :
    A32.aligned wa (alignment chunk) = true := by
  cases addr <;> try contradiction
  rename_i b o
  obtain ⟨a, ha, rfl⟩ := ha
  simp only [Memory.loadv, Memory.load] at h
  split at h <;> try contradiction
  rename_i al
  obtain ⟨h₁, h₂⟩ := alignment_dvd (cfg := cfg) chunk
  exact lay.address ha h₁ (Int.dvd_trans h₂ al)

theorem Layout.store_aligned (lay : Layout A Z m) (h : Memory.storev cfg chunk m addr v = some m') (ha : Rep A addr wa) :
    A32.aligned wa (alignment chunk) = true := by
  cases addr <;> try contradiction
  rename_i b o
  obtain ⟨a, ha, rfl⟩ := ha
  simp only [Memory.storev, Memory.store] at h
  split at h <;> try contradiction
  rename_i al
  obtain ⟨h₁, h₂⟩ := alignment_dvd (cfg := cfg) chunk
  exact lay.address ha h₁ (Int.dvd_trans h₂ al)

end LCC.ARM.A32
