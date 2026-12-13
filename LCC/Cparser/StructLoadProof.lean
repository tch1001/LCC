/-
  LCC — Lean C Compiler
  Byte semantics of the little-endian split argument loads. No external
  compiler, host memory reads or native evaluation participate in the proof.
-/
import LCC.Cparser.StructPassingProof
import LCC.Common.Memdata
import LCC.Cparser.PackedStructsProof

namespace LCC.Cparser.StructPassing
open Cutil

/-- A readable aggregate object. Bytes past the extent are never used by a
    permitted dereference. Addresses and offset literals must be representable. -/
structure Object where
  address : Nat
  size : Nat
  byte : Nat → Byte
  offsetBound : size ≤ 2147483647
  addressBound : address + size ≤ 2^64

def Object.span (o : Object) (ofs : Nat) : Nat → List Byte
  | 0 => []
  | n + 1 => o.byte ofs :: o.span (ofs + 1) n

theorem Object.span_length (o : Object) (ofs n : Nat) : (o.span ofs n).length = n := by
  induction n generalizing ofs <;> simp_all [Object.span]

theorem Object.span_append (o : Object) (ofs n m : Nat) :
    o.span ofs n ++ o.span (ofs + n) m = o.span ofs (n+m) := by
  induction n generalizing ofs with
  | zero => simp [Object.span]
  | succ n ih =>
    rw [Nat.succ_add, Object.span, Object.span, List.cons_append,
      show ofs + n.succ = ofs + 1 + n by omega, ih]

/-- The unsigned value of a zero-padded low-order group of bytes. -/
def word (bs : List Byte) : Int32 := I32.repr (int_of_bytes bs)

private theorem word_unsigned (bs : List Byte) (h : bs.length ≤ 4) :
    I32.unsigned (word bs) = int_of_bytes bs := by
  have hr := int_of_bytes_range bs
  apply I32.unsigned_repr _ hr.1
  have hh : (2 : Int) ^ (bs.length * 8) ≤ 2 ^ 32 :=
    by
      have h' : (2 : Nat) ^ (bs.length * 8) ≤ 2 ^ 32 :=
        Nat.pow_le_pow_right (by decide) (by omega)
      simpa only [Int.natCast_pow, show ((2 : Nat) : Int) = 2 from rfl] using Int.ofNat_le.mpr h'
  change int_of_bytes bs ≤ 4294967295
  omega

private theorem word_bound (bs : List Byte) (h : bs.length ≤ 4) :
    (word bs).toNat < 2 ^ (bs.length * 8) := by
  have hr := (int_of_bytes_range bs).2
  rw [← word_unsigned bs h, I32.unsigned] at hr
  apply Int.ofNat_lt.mp
  simpa only [Int.natCast_pow, show ((2 : Nat) : Int) = 2 from rfl] using hr

/-- OR of non-overlapping unsigned bit fields is exactly the value of their
    concatenation, with the left operand occupying the low-order bytes. -/
theorem word_join (lo hi : List Byte) (h : lo.length + hi.length ≤ 4) :
    I32.or (word lo) (I32.shl (word hi) (I32.repr (lo.length * 8 : Nat))) = word (lo ++ hi) := by
  have hl := word_bound lo (by omega)
  have hh := word_bound hi (by omega)
  have hs : (word hi).toNat <<< (lo.length * 8) < 2 ^ 32 := by
    rw [Nat.shiftLeft_eq]
    apply Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hh (Nat.pow_pos (by decide)))
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hc : (I32.repr (lo.length * 8 : Nat)).toNat = lo.length * 8 := by
    apply Int.ofNat_inj.mp
    apply I32.unsigned_repr
    · exact Int.natCast_nonneg _
    · change _ ≤ 4294967295
      omega
  apply BitVec.eq_of_toNat_eq
  rw [I32.or, I32.shl, BitVec.toNat_or, BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft,
    hc, Nat.mod_eq_of_lt hs, Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt hl,
    Nat.shiftLeft_eq]
  apply Int.ofNat_inj.mp
  simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow]
  change I32.unsigned (word hi) * 2 ^ (lo.length * 8) + I32.unsigned (word lo) =
    I32.unsigned (word (lo ++ hi))
  rw [word_unsigned hi (by omega), word_unsigned lo (by omega),
    word_unsigned _ (by simp [h]), int_of_bytes_append, Int.add_comm]


/-- Pointer arithmetic relative to the particular unsigned-char temporary
    holding the source address. A cast changes the pointed-to type only. -/
inductive Pointer (id : C.ident) : C.exp → C.ikind → Nat → Prop where
  | base : Pointer id ⟨.EVar id, .TPtr (.TInt .IUChar []) []⟩ .IUChar 0
  | cast {ptr src ofs} (dst : C.ikind) (hp : Pointer id ptr src ofs) :
      Pointer id (ecast (.TPtr (.TInt dst []) []) ptr) dst ofs
  | add {ptr ofs} (n : Nat) (hn : n ≤ 2147483647) (hp : Pointer id ptr .IUChar ofs) :
      Pointer id
        ⟨.EBinop .Oadd ptr (intconst n .IInt) (.TPtr (.TInt .IUChar []) []),
         .TPtr (.TInt .IUChar []) []⟩ .IUChar (ofs+n)

/-- Unsigned expressions in a single initialized object. Dereferences need
    an in-bounds naturally aligned range. This rules out reading padding
    beyond the final byte of a short argument. -/
inductive Reads (o : Object) (id : C.ident) : C.exp → Int32 → Prop where
  | literal (n : Int) : Reads o id (intconst n .IInt) (I32.repr n)
  | deref {ptr ik ofs} (hp : Pointer id ptr ik ofs)
      (hu : ik = .IUChar ∨ ik = .IUShort ∨ ik = .IUInt)
      (hb : ofs + sizeof_ikind ik ≤ o.size)
      (ha : (o.address + ofs) % sizeof_ikind ik = 0) :
      Reads o id ⟨.EUnop .Oderef ptr, .TInt ik []⟩ (word (o.span ofs (sizeof_ikind ik)))
  | shift {a x} (n : Nat) (hn : n < 32) (ha : Reads o id a x) :
      Reads o id ⟨.EBinop .Oshl a (intconst n .IInt) (.TInt .IUInt []), .TInt .IUInt []⟩
        (I32.shl x (I32.repr n))
  | combine {a b x y} (ha : Reads o id a x) (hb : Reads o id b y) :
      Reads o id ⟨.EBinop .Oor a b (.TInt .IUInt []), .TInt .IUInt []⟩ (I32.or x y)

def basePtr (id : C.ident) : C.exp := ⟨.EVar id, ucharptr⟩

theorem offsetptr_pointer (id : C.ident) (ofs : Nat) (h : ofs ≤ 2147483647) :
    Pointer id (offsetptr (basePtr id) ofs) .IUChar ofs := by
  unfold offsetptr
  split
  · rename_i hz
    have h0 := of_decide_eq_true (p := ofs = 0) hz
    subst ofs
    exact .base
  · have hp := Pointer.add ofs h (Pointer.base (id := id))
    rw [Nat.zero_add] at hp
    exact hp

theorem read1 (o : Object) (id : C.ident) (ofs : Nat) (h : ofs + 1 ≤ o.size) :
    Reads o id (load1 (basePtr id) ofs 0 0) (word (o.span ofs 1)) :=
  .deref (offsetptr_pointer id ofs (Nat.le_trans (by omega) o.offsetBound))
    (Or.inl rfl) h (Nat.mod_one _)

theorem read2 (o : Object) (id : C.ident) (ofs : Nat) (h : ofs + 2 ≤ o.size)
    (ha : (o.address + ofs) % 2 = 0) :
    Reads o id (load2 (basePtr id) ofs 0 0) (word (o.span ofs 2)) :=
  .deref (.cast .IUShort (offsetptr_pointer id ofs (Nat.le_trans (by omega) o.offsetBound)))
    (Or.inr (Or.inl rfl)) h ha

theorem read4 (o : Object) (id : C.ident) (ofs : Nat) (h : ofs + 4 ≤ o.size)
    (ha : (o.address + ofs) % 4 = 0) :
    Reads o id (load4 (basePtr id) ofs) (word (o.span ofs 4)) :=
  .deref (.cast .IUInt (offsetptr_pointer id ofs (Nat.le_trans (by omega) o.offsetBound)))
    (Or.inr (Or.inr rfl)) h ha

theorem Reads.append {o : Object} {id : C.ident} {a b : C.exp} {ofs n m : Nat}
    (ha : Reads o id a (word (o.span ofs n)))
    (hb : Reads o id b (word (o.span (ofs + n) m)))
    (hn : 0 < n) (hs : n + m ≤ 4) (hm : 0 < m) :
    Reads o id (or2 a (lshift b n)) (word (o.span ofs (n+m))) := by
  have he := word_join (o.span ofs n) (o.span (ofs+n) m)
    (by simpa only [Object.span_length] using hs)
  rw [Object.span_append, Object.span_length] at he
  rw [← he]
  unfold lshift
  rw [if_neg (by simp [Nat.ne_of_gt hn])]
  exact .combine ha (.shift _ (by omega) hb)

/-- The split path uses at most four-byte loads. These implications are
    exactly the alignment facts needed from the object's type. -/
def Aligned (a alignment : Nat) : Prop :=
    (2 ≤ alignment → a % 2 = 0) ∧ (4 ≤ alignment → a % 4 = 0)

/-- Regardless of the alignment and tail size, each actual load expression
    reads the specified bytes as a zero-extended word. -/
theorem loadWord_correct (o : Object) (id : C.ident) (ofs size alignment : Nat)
    (hsize : size ≤ 4) (hb : ofs + size ≤ o.size)
    (ha : Aligned (o.address + ofs) alignment) :
    Reads o id (loadWord (basePtr id) ofs size alignment) (word (o.span ofs size)) := by
  have hu : Machine.config.supports_unaligned_accesses = false := by decide
  rcases ha with ⟨ha₂, ha₄⟩
  match size with
  | 0 => exact .literal 0
  | 1 => exact read1 o id ofs hb
  | 2 =>
    simp only [loadWord, hu, Bool.or_false, decide_eq_true_eq]
    split
    · exact read2 o id ofs hb (ha₂ ‹_›)
    · exact (read1 o id ofs (by omega)).append (read1 o id (ofs+1) hb)
        (by decide) (by decide) (by decide)
  | 3 =>
    simp only [loadWord, hu, Bool.or_false, decide_eq_true_eq]
    split
    · exact (read2 o id ofs (by omega) (ha₂ ‹_›)).append (read1 o id (ofs+2) hb)
        (by decide) (by decide) (by decide)
    · have lo := (read1 o id ofs (by omega)).append (read1 o id (ofs+1) (by omega))
        (by decide) (by decide) (by decide)
      exact lo.append (read1 o id (ofs+2) hb) (by decide) (by decide) (by decide)
  | 4 =>
    simp only [loadWord, hu, Bool.or_false, decide_eq_true_eq]
    split
    · exact read4 o id ofs hb (ha₄ ‹_›)
    split
    · have he := ha₂ ‹_›
      exact (read2 o id ofs (by omega) he).append (read2 o id (ofs+2) hb (by omega))
        (by decide) (by decide) (by decide)
    · have lo := (read1 o id ofs (by omega)).append (read1 o id (ofs+1) (by omega))
        (by decide) (by decide) (by decide)
      have low := lo.append (read1 o id (ofs+2) (by omega)) (by decide) (by decide) (by decide)
      exact low.append (read1 o id (ofs+3) hb) (by decide) (by decide) (by decide)
  | _ + 5 => omega

theorem loadWords_correct (o : Object) (id : C.ident) (alignment i : Nat)
    (ha : Aligned o.address alignment)
    (hi : i < (loadWords (basePtr id) 0 o.size alignment).length) :
    Reads o id (loadWords (basePtr id) 0 o.size alignment)[i]
      (word (o.span (4 * i) (min 4 (o.size - 4 * i)))) := by
  rw [loadWords_at]
  rw [loadWords_length] at hi
  apply loadWord_correct _ _ _ _ _ (by omega) (by omega)
  exact ⟨fun h => by have := ha.1 h; omega, fun h => by have := ha.2 h; omega⟩

theorem Pointer.unique {id : C.ident} {e : C.exp} {a b : C.ikind} {x y : Nat}
    (h : Pointer id e a x) (h' : Pointer id e b y) : x = y := by
  induction h generalizing b y with
  | base => cases h'; rfl
  | cast dst h ih => cases h'; exact ih ‹_›
  | add n hn h ih =>
    cases h'
    exact congrArg (· + n) (ih ‹_›)

theorem Reads.unique {o : Object} {id : C.ident} {e : C.exp} {a b : Int32}
    (h : Reads o id e a) (h' : Reads o id e b) : a = b := by
  induction h generalizing b with
  | literal => cases h'; rfl
  | deref hp hu hb ha =>
    cases h'
    rw [hp.unique ‹_›]
  | shift n hn ha ih =>
    cases h'
    exact congrArg (fun x => I32.shl x (I32.repr n)) (ih ‹_›)
  | combine ha hb ih1 ih2 =>
    cases h'
    rename_i ha₂ hb₂
    rw [ih1 ha₂, ih2 hb₂]

theorem Object.span_get (o : Object) (ofs n j : Nat) (h : j < n) :
    (o.span ofs n)[j]? = some (o.byte (ofs + j)) := by
  induction n generalizing ofs j with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero => rfl
    | succ j =>
      rw [Object.span, List.getElem?_cons_succ, ih _ _ (by omega)]
      rw [show ofs + 1 + j = ofs + (j + 1) by omega]

private theorem bytes_prefix (x : Int) (n m : Nat) (h : n ≤ m) :
    (bytes_of_int m x).take n = bytes_of_int n x := by
  induction n generalizing m x with
  | zero => simp [bytes_of_int]
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m => simp [bytes_of_int, ih (x / 256) m (by omega)]

theorem word_encode (bs : List Byte) (h : bs.length ≤ 4) :
    (encode_int 4 (I32.unsigned (word bs))).take bs.length = bs := by
  rw [word_unsigned bs h]
  change (bytes_of_int 4 (int_of_bytes bs)).take bs.length = bs
  rw [bytes_prefix _ _ _ h, PackedStructs.bytes_recompose]

/-- For each byte there is an emitted argument and the expression has a
    defined value. Every evaluation of it stores the original byte in the
    correct slot of the reconstructed argument buffer. -/
theorem loadWords_byte (o : Object) (id : C.ident) (alignment j : Nat)
    (ha : Aligned o.address alignment) (hj : j < o.size) :
    ∃ h : j / 4 < (loadWords (basePtr id) 0 o.size alignment).length,
      let e := (loadWords (basePtr id) 0 o.size alignment)[j / 4]
      (∃ v, Reads o id e v) ∧
      ∀ v, Reads o id e v →
        (encode_int 4 (I32.unsigned v))[j % 4]? = some (o.byte j) := by
  have hi : j / 4 < (loadWords (basePtr id) 0 o.size alignment).length := by
    rw [loadWords_length]
    omega
  have hr := loadWords_correct o id alignment _ ha hi
  refine ⟨hi, ⟨_, hr⟩, ?_⟩
  intro v hv
  rw [hv.unique hr]
  let bs := o.span (4 * (j / 4)) (min 4 (o.size - 4 * (j / 4)))
  have hlen : bs.length = min 4 (o.size - 4 * (j / 4)) := o.span_length _ _
  have he := congrArg (fun xs => xs[j % 4]?) (word_encode bs (by omega))
  simp only [List.getElem?_take, if_pos (show j % 4 < bs.length by omega)] at he
  rw [he, Object.span_get _ _ _ _ (by omega), show 4 * (j / 4) + j % 4 = j by omega]

end LCC.Cparser.StructPassing
