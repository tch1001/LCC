/- The correspondence between CompCert values and memory cells on one side
   and 64-bit words and bytes on the other. An undefined value matches any
   word. A 32-bit integer fixes the low half only, and a floating-point
   number matches its IEEE encoding. Pointers match through
   an address map for code positions and data, and one distinguished stack
   block laid out below the caller's return slot. -/
import LCC.X86.Binary.Calls.Step
import LCC.X86.AsmexpandProof.Machine

namespace LCC.Binary.Calls

open LCC.AsmexpandProof (stackSize)

/-! ## Bytes of a word -/

def byteOf (x k : Nat) : Nat := x / 256^k % 256

theorem digits_get {n x k : Nat} (h : k < n) : (digits n x)[k]? = some (byteOf x k) := by
  induction n generalizing x k with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero => simp [digits, byteOf]
    | succ k =>
      rw [digits, List.getElem?_cons_succ, ih (by omega)]
      simp only [byteOf, Nat.pow_succ, Nat.div_div_eq_div_mul, Nat.mul_comm 256]

theorem unsigned_bytes {xs : Bytes} {x : Nat}
    (h : ∀ k < xs.length, xs[k]? = some (byteOf x k)) : unsigned xs = x % 256^xs.length := by
  induction xs generalizing x with
  | nil => simp [unsigned, Nat.mod_one]
  | cons b xs ih =>
    have hb := h 0 (by simp)
    simp only [List.getElem?_cons_zero, byteOf, Nat.pow_zero, Nat.div_one, Option.some.injEq] at hb
    rw [unsigned, ih (x := x/256)]
    · rw [List.length_cons, Nat.pow_succ, Nat.mul_comm (256^xs.length) 256, hb]
      exact (Nat.mod_mul (a := 256) (b := 256^xs.length) (x := x)).symm
    · intro k hk
      have := h (k+1) (by simpa using hk)
      rw [List.getElem?_cons_succ] at this
      rw [this]
      simp only [byteOf, Nat.pow_succ, Nat.div_div_eq_div_mul, Nat.mul_comm 256]

theorem fetch_get {m : Machine.Mem} {p n k : Nat} (h : k < n) :
    (Machine.fetch m p n)[k]? = some (m (p+k)) := by
  simp [Machine.fetch, h]

theorem read_bytes {m : Machine.Mem} {p n x : Nat} (h : ∀ k < n, m (p+k) = byteOf x k) :
    read m p n = x % 256^n := by
  unfold read
  have := unsigned_bytes (xs := (Machine.fetch m p n).map (· % 256)) (x := x) (by
    intro k hk
    rw [List.length_map, Machine.fetch_length] at hk
    rw [List.getElem?_map, fetch_get hk, h k hk]
    exact congrArg some (Nat.mod_mod _ _))
  rwa [List.length_map, Machine.fetch_length] at this

/-- Byte k of a word read back from memory. -/
theorem read_byte {m : Machine.Mem} {p n k : Nat} (h : k < n) : byteOf (read m p n) k = m (p+k) % 256 := by
  unfold read
  induction n generalizing p k with
  | zero => omega
  | succ n ih =>
    rw [Machine.fetch_succ, List.map_cons, unsigned]
    cases k with
    | zero =>
      simp only [byteOf, Nat.pow_zero, Nat.div_one, Nat.add_zero]
      omega
    | succ k =>
      have := ih (p := p+1) (k := k) (by omega)
      rw [show p + 1 + k = p + (k+1) by omega] at this
      rw [← this]
      unfold byteOf
      rw [Nat.pow_succ, Nat.mul_comm (256^k) 256, ← Nat.div_div_eq_div_mul]
      congr 2
      omega

theorem read_get {m : Machine.Mem} {p n k : Nat} (hb : ∀ i < n, m (p+i) < 256) (h : k < n) :
    byteOf (read m p n) k = m (p+k) := (read_byte h).trans (Nat.mod_eq_of_lt (hb k h))

theorem write_get {m : Machine.Mem} {p : Nat} {xs : Bytes} {k : Nat} (h : k < xs.length) :
    write m p xs (p+k) = xs[k] := by
  simp [write, h]

theorem write_other {m : Machine.Mem} {p a : Nat} {xs : Bytes}
    (h : a < p ∨ p + xs.length ≤ a) : write m p xs a = m a := by
  unfold write
  rw [if_neg (by omega)]

/-! ## Values -/

/-- Offset of the outer return slot inside the stack block. -/
def outer : Int := stackSize - 8

/-- Interpretation of blocks at machine addresses. The stack block grows
    down from the caller's return slot, of which `depth` bytes are backed. -/
structure World where
  /-- Address and size of each data block. Code blocks have none: their
      offsets count instructions, not bytes. -/
  place : LCC.Block → Option (Nat × Nat)
  stk : LCC.Block
  /-- Address of the caller's return slot, that is RSP at entry. -/
  top : Nat
  depth : Nat
  /-- Address of the first instruction of each function. -/
  code : LCC.Block → Option Nat
  /-- No other block than these has contents. -/
  full : Bool := false
  /-- Constants which may share their bytes with other constants. -/
  joined : LCC.Block → Bool := fun _ => false

/-- Address of a data byte outside the stack. -/
def World.data (w : World) (b : LCC.Block) (o : Int) : Option Nat :=
  match w.place b with
  | some (a,n) => if 0 ≤ o ∧ o < n then some (a + o.toNat) else none
  | none => none

def World.slot (w : World) (o : Ptrofs) : Word :=
  BitVec.ofNat 64 w.top - BitVec.ofInt 64 outer + o

def World.origin (w : World) (b : LCC.Block) : Option Word :=
  if b = w.stk then some (BitVec.ofNat 64 w.top - BitVec.ofInt 64 outer) else
    (w.place b).map fun x => BitVec.ofNat 64 x.1

/-- Return addresses are constrained by the invariant on frames and not
    here, so a register holding a stale code pointer matches any word. -/
def Rel (w : World) : Val → Word → Prop
  | .Vundef, _ => True
  | .Vint n, x => low x = n
  | .Vlong n, x => x = n
  | .Vsingle f, x => low x = Float32'.to_bits f
  | .Vfloat f, x => x = Float.to_bits f
  | .Vptr b o, x => ∀ a, w.origin b = some a → x = a + o

theorem Rel.stack {w : World} {o x} : Rel w (.Vptr w.stk o) x ↔ x = w.slot o := by
  simp [Rel, World.origin, World.slot]

def MRel (w : World) : Memval → Nat → Prop
  | .Undef, _ => True
  | .Byte b, y => y = b.toNat
  | .Fragment v .Q64 k, y => k < 8 ∧ ∃ x, Rel w v x ∧ y = byteOf x.toNat (7-k)
  | .Fragment _ .Q32 _, _ => False

/-! ## Known values

A code pointer in Asm is a return address or the address of a function.
`Rel` leaves both open. Registers and cells known to be clean hold no return
address and no address in the stack, and there a function pointer is the
address of its first instruction. -/

/-- The same memory, where code blocks also have an address. -/
def World.wide (w : World) : World :=
  { w with place := fun b => (w.place b).or ((w.code b).map fun a => (a,0)) }

/-- No address, or one of a variable or function. -/
def Known (w : World) : Val → Prop
  | .Vptr b _ => (w.place b).isSome = true ∨ (w.code b).isSome = true
  | _ => True

/-- A known value and its word. -/
def Clean (w : World) (v : Val) (x : Word) : Prop := Known w v ∧ Rel w.wide v x

def KnownCell (w : World) : Memval → Prop
  | .Fragment v _ _ => Known w v
  | _ => True

/-- A cell with no part of any other address, and its byte. -/
def CleanCell (w : World) (c : Memval) (y : Nat) : Prop := KnownCell w c ∧ MRel w.wide c y

theorem World.wide_origin {w : World} {b : LCC.Block} (h : b = w.stk ∨ (w.place b).isSome = true) :
    w.wide.origin b = w.origin b := by
  unfold World.origin
  change (if b = w.stk then _ else ((w.place b).or _).map _) = _
  split
  · rfl
  · next hb =>
    obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp (h.resolve_left hb)
    rw [hx]
    rfl

/-- What is related in the stack and in variables is so in either sense. -/
theorem Rel.widen {w : World} {v x} (h : Rel w v x)
    (hv : ∀ b o, v = .Vptr b o → b = w.stk ∨ (w.place b).isSome = true) : Rel w.wide v x := by
  cases v with
  | Vptr b o =>
    intro a ha
    rw [World.wide_origin (hv b o rfl)] at ha
    exact h a ha
  | _ => exact h

/-- A value which is no address of code is clean by itself. -/
theorem Rel.clean {w : World} {v x} (h : Rel w v x)
    (hv : ∀ b o, v = .Vptr b o → (w.place b).isSome = true) : Clean w v x := by
  refine ⟨?_,h.widen fun b o e => .inr (hv b o e)⟩
  cases v with
  | Vptr b o => exact .inl (hv b o rfl)
  | _ => trivial

theorem Clean.rel {w : World} {v x} (h : Clean w v x) : Rel w v x := by
  cases v with
  | Vptr b o =>
    intro a ha
    refine h.2 a ?_
    rw [World.wide_origin]
    · exact ha
    · by_cases hb : b = w.stk
      · exact .inl hb
      · unfold World.origin at ha
        rw [if_neg hb] at ha
        obtain ⟨y,hy,_⟩ := Option.map_eq_some_iff.mp ha
        exact .inr (by rw [hy]; rfl)
  | _ => exact h.2

theorem CleanCell.cell {w : World} {c y} (h : CleanCell w c y) : MRel w c y := by
  obtain ⟨h1,h2⟩ := h
  cases c with
  | Fragment v q k =>
    cases q with
    | Q64 =>
      obtain ⟨hk,x,hx,hy⟩ := h2
      exact ⟨hk,x,Clean.rel ⟨h1,hx⟩,hy⟩
    | Q32 => exact h2
  | _ => exact h2

@[simp] theorem Rel.undef {w x} : Rel w .Vundef x := trivial
@[simp] theorem Rel.int {w n x} : Rel w (.Vint n) x ↔ low x = n := Iff.rfl
@[simp] theorem Rel.long {w n x} : Rel w (.Vlong n) x ↔ x = n := Iff.rfl

theorem low_wide (n : Int32) : low (n.setWidth 64) = n := by
  simp [low, BitVec.setWidth_setWidth_of_le]

theorem Rel.int32 {w n} : Rel w (.Vint n) (n.setWidth 64) := low_wide n

theorem byteOf_word {x k : Nat} (n : Nat) (h : k < n) : byteOf (x % 256^n) k = byteOf x k := by
  unfold byteOf
  have : 256^n = 256^k * 256 * 256^(n-k-1) := by
    rw [← Nat.pow_succ, ← Nat.pow_add]; congr 1; omega
  rw [this, Nat.mul_assoc, Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod]

theorem byteOf_low {x : Word} {k : Nat} (h : k < 4) :
    byteOf (low x).toNat k = byteOf x.toNat k := by
  rw [low, BitVec.toNat_setWidth, show 2^32 = 256^4 by decide]
  exact byteOf_word 4 h

/-- Agreement of all bytes determines the value. -/
theorem byteOf_ext {x y n : Nat} (hx : x < 256^n) (hy : y < 256^n)
    (h : ∀ k < n, byteOf x k = byteOf y k) : x = y := by
  have e : digits n x = digits n y := by
    apply List.ext_getElem?
    intro k
    by_cases hk : k < n
    · rw [digits_get hk, digits_get hk, h k hk]
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
  rw [← unsigned_digits hx, ← unsigned_digits hy, e]

/-! ## Loads -/

theorem int_of_bytes_eq (bl : List LCC.Byte) :
    int_of_bytes bl = (unsigned (bl.map BitVec.toNat) : Int) := by
  induction bl with
  | nil => rfl
  | cons b bl ih =>
    simp only [int_of_bytes, List.map_cons, unsigned, ih]
    omega

theorem decode_int_eq (bl : List LCC.Byte) :
    decode_int bl = (unsigned (bl.map BitVec.toNat) : Int) := int_of_bytes_eq bl

/-- Cells matching consecutive bytes, and the value of defined bytes. -/
def Cells (w : World) (cs : List Memval) (m : Machine.Mem) (p : Nat) : Prop :=
  ∀ k c, cs[k]? = some c → MRel w c (m (p+k))

theorem Cells.tail {w c cs m p} (h : Cells w (c :: cs) m p) : Cells w cs m (p+1) := by
  intro k d hd
  have := h (k+1) d (by simpa using hd)
  rwa [show p + (k+1) = p + 1 + k by omega] at this

theorem Cells.bytes {w m p} {bl : List LCC.Byte} (h : Cells w (inj_bytes bl) m p) :
    (Machine.fetch m p bl.length).map (· % 256) = bl.map BitVec.toNat := by
  induction bl generalizing p with
  | nil => rfl
  | cons b bl ih =>
    rw [List.length_cons, Machine.fetch_succ, List.map_cons, List.map_cons]
    congr 1
    · have : m p = b.toNat := h 0 (.Byte b) rfl
      rw [this]
      exact Nat.mod_eq_of_lt b.isLt
    · exact ih h.tail

theorem load32 {w m p} {cs : List Memval} (len : cs.length = 4) (h : Cells w cs m p) :
    Rel w (decode_val .Mint32 cs) ((BitVec.ofNat 32 (read m p 4)).setWidth 64) := by
  unfold decode_val
  split
  next bl hb =>
    have he := inj_proj_bytes _ _ hb
    subst he
    rw [length_inj_bytes] at len
    have hf := h.bytes
    rw [len] at hf
    rw [Rel.int, low_wide, decode_int_eq, ← hf]
    simp [read, I32.repr]
  next => exact trivial

theorem loadSingle {w m p} {cs : List Memval} (len : cs.length = 4) (h : Cells w cs m p) :
    Rel w (decode_val .Mfloat32 cs) ((BitVec.ofNat 32 (read m p 4)).setWidth 64) := by
  unfold decode_val
  split
  next bl hb =>
    have he := inj_proj_bytes _ _ hb
    subst he
    rw [length_inj_bytes] at len
    have hf := h.bytes
    rw [len] at hf
    change low _ = Float32'.to_bits (Float32'.of_bits _)
    rw [Float32'.to_of_bits, low_wide, decode_int_eq, ← hf]
    simp [read, I32.repr]
  next => exact trivial

theorem loadDouble {w m p} {cs : List Memval} (len : cs.length = 8) (h : Cells w cs m p) :
    Rel w (decode_val .Mfloat64 cs) (BitVec.ofNat 64 (read m p 8)) := by
  unfold decode_val
  split
  next bl hb =>
    have he := inj_proj_bytes _ _ hb
    subst he
    rw [length_inj_bytes] at len
    have hf := h.bytes
    rw [len] at hf
    change _ = Float.to_bits (Float.of_bits _)
    rw [Float.to_of_bits, decode_int_eq, ← hf]
    simp [read, I64.repr]
  next => exact trivial

private theorem checked {n v cs} (h : check_value n v .Q64 cs = true) :
    ∀ k < n, cs[k]? = some (.Fragment v .Q64 (n-1-k)) := by
  induction n generalizing cs with
  | zero => intro k hk; omega
  | succ n ih =>
    cases cs with
    | nil => simp [check_value] at h
    | cons c cs =>
      cases c with
      | Undef | Byte => simp [check_value] at h
      | Fragment v' q k' =>
        simp only [check_value, Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨⟨rfl,rfl⟩,rfl⟩,ht⟩ := h
        intro k hk
        cases k with
        | zero => simp
        | succ k =>
          rw [List.getElem?_cons_succ, ih ht k (by omega)]
          congr 2
          omega

/-- Eight fragments of a value read back as a word matching it. The bytes
    may stem from different matching words. -/
theorem fragments {w m p v} (h : ∀ k < 8, MRel w (.Fragment v .Q64 (7-k)) (m (p+k))) :
    Rel w v (BitVec.ofNat 64 (read m p 8)) := by
  have hb : ∀ k < 8, ∃ x : Word, Rel w v x ∧ m (p+k) = byteOf x.toNat k := by
    intro k hk
    obtain ⟨_,x,hx,hy⟩ := h k hk
    exact ⟨x,hx,by rw [hy]; congr 1; omega⟩
  have small : ∀ k < 8, m (p+k) < 256 := by
    intro k hk
    obtain ⟨x,_,hy⟩ := hb k hk
    rw [hy]
    exact Nat.mod_lt _ (by decide)
  have single : (∀ x y, Rel w v x → Rel w v y → x = y) → Rel w v (BitVec.ofNat 64 (read m p 8)) := by
    intro hu
    obtain ⟨x,hx,_⟩ := hb 0 (by decide)
    have : read m p 8 = x.toNat % 256^8 := read_bytes (by
      intro k hk
      obtain ⟨y,hy,he⟩ := hb k hk
      rw [he, hu y x hy hx])
    rw [this, show 256^8 = 2^64 by decide, Nat.mod_eq_of_lt x.isLt, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
    exact hx
  cases v with
  | Vundef => trivial
  | Vlong n => exact single fun x y hx hy => Eq.trans hx (Eq.symm hy)
  | Vptr b o =>
    cases ho : w.origin b with
    | none => intro a ha; rw [ho] at ha; contradiction
    | some a => exact single fun x y hx hy => (hx a ho).trans (hy a ho).symm
  | Vfloat n => exact single fun x y hx hy => Eq.trans hx (Eq.symm hy)
  | Vint n | Vsingle n =>
    change low _ = _
    apply BitVec.eq_of_toNat_eq
    apply byteOf_ext (n := 4) (BitVec.isLt _) (BitVec.isLt _)
    intro k hk
    obtain ⟨x,hx,he⟩ := hb k (by omega)
    rw [← show low x = _ from hx, byteOf_low hk, byteOf_low hk, ← he, BitVec.toNat_ofNat,
      show 2^64 = 256^8 by decide, byteOf_word 8 (by omega)]
    exact read_get small (by omega)

theorem load64 {w m p} {cs : List Memval} {ch : MemoryChunk} (hc : ch = .Mint64 ∨ ch = .Many64)
    (len : cs.length = 8) (h : Cells w cs m p) :
    Rel w (decode_val ch cs) (BitVec.ofNat 64 (read m p 8)) := by
  unfold decode_val
  split
  next bl hb =>
    have he := inj_proj_bytes _ _ hb
    subst he
    rw [length_inj_bytes] at len
    have hf := h.bytes
    rw [len] at hf
    rcases hc with rfl | rfl
    · rw [Rel.long, decode_int_eq, ← hf]
      simp [read, I64.repr]
    · trivial
  next =>
    have key : Rel w (proj_value .Q64 cs) (BitVec.ofNat 64 (read m p 8)) := by
      unfold proj_value
      split
      next v _ _ _ =>
        split
        next hk =>
          have := checked hk
          exact fragments fun k hk => h k _ (this k hk)
        next => trivial
      next => trivial
    rcases hc with rfl | rfl
    · change Rel w (Val.load_result .Mint64 _) _
      revert key
      cases proj_value .Q64 cs <;> intro key <;> first | exact key | trivial
    · exact key

/-- The memory chunks, and the operand of the instructions using them. -/
def piece (ch : MemoryChunk) : Size × Bool :=
  match ch with
  | .Mint8unsigned => (.b1,false) | .Mint8signed => (.b1,true)
  | .Mint16unsigned => (.b2,false) | .Mint16signed => (.b2,true)
  | .Mint32 | .Mfloat32 => (.b4,false)
  | _ => (.b8,false)

/-- Bytes accessed by a chunk. -/
def width (ch : MemoryChunk) : Nat := (piece ch).1.bytes

/-- Loads which never give an address. -/
def small : MemoryChunk → Bool
  | .Mint64 | .Many64 => false
  | _ => true

/-- The memory chunks of the fragment. -/
def Chunk (ch : MemoryChunk) : Prop :=
  ch = .Mint32 ∨ ch = .Mint64 ∨ ch = .Many64 ∨ ch = .Mint8unsigned ∨ ch = .Mint8signed ∨
    ch = .Mint16unsigned ∨ ch = .Mint16signed ∨ ch = .Mfloat32 ∨ ch = .Mfloat64
theorem Chunk.size {ch} (h : Chunk ch) : size_chunk_nat ch = width ch := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem Chunk.chunk {ch} (h : Chunk ch) : size_chunk ch = (width ch : Int) := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem Chunk.width {ch} (h : Chunk ch) : 0 < width ch ∧ width ch ≤ 8 := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- What a machine load leaves in its destination. -/
def got (ch : MemoryChunk) (m : Machine.Mem) (p : Nat) : Word :=
  (piece ch).1.extend (piece ch).2 (read m p (width ch))

private theorem repr_part {n : Nat} (hn : n ≤ 32) (x : Nat) :
    (I32.repr (x : Int)).setWidth n = BitVec.ofNat n x := by
  apply BitVec.eq_of_toNat_eq
  rw [I32.repr, BitVec.ofInt_natCast, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hn)

private theorem narrow_value {w : World} {m p} {ch : MemoryChunk} {cs : List Memval}
    (hc : ch = .Mint8unsigned ∨ ch = .Mint8signed ∨ ch = .Mint16unsigned ∨ ch = .Mint16signed)
    (len : cs.length = width ch) (h : Cells w cs m p) : Rel w (decode_val ch cs) (got ch m p) := by
  unfold decode_val
  split
  next bl hb =>
    have he := inj_proj_bytes _ _ hb
    subst he
    rw [length_inj_bytes] at len
    have hf := h.bytes
    rw [len] at hf
    have hr : read m p (width ch) = unsigned (bl.map BitVec.toNat) := by rw [read, hf]
    unfold got
    rw [hr]
    rcases hc with rfl | rfl | rfl | rfl
    all_goals
      dsimp only
      rw [Rel.int, decode_int_eq]
      simp only [piece, Size.extend, if_true, if_false, Bool.false_eq_true, low_wide]
    · exact congrArg (BitVec.setWidth 32) (repr_part (n := 8) (by decide) _).symm
    · exact congrArg (BitVec.signExtend 32) (repr_part (n := 8) (by decide) _).symm
    · exact congrArg (BitVec.setWidth 32) (repr_part (n := 16) (by decide) _).symm
    · exact congrArg (BitVec.signExtend 32) (repr_part (n := 16) (by decide) _).symm
  next => rcases hc with rfl | rfl | rfl | rfl <;> exact trivial

theorem load_value {w : World} {m p} {ch : MemoryChunk} {cs : List Memval} (hc : Chunk ch)
    (len : cs.length = width ch) (h : Cells w cs m p) : Rel w (decode_val ch cs) (got ch m p) := by
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact load32 len h
  · exact load64 (.inl rfl) len h
  · exact load64 (.inr rfl) len h
  · exact narrow_value (.inl rfl) len h
  · exact narrow_value (.inr (.inl rfl)) len h
  · exact narrow_value (.inr (.inr (.inl rfl))) len h
  · exact narrow_value (.inr (.inr (.inr rfl))) len h
  · exact loadSingle len h
  · exact loadDouble len h

private theorem known_value {w : World} {ch : MemoryChunk} {cs : List Memval} (hc : Chunk ch)
    (h : ∀ c ∈ cs, KnownCell w c) : Known w (decode_val ch cs) := by
  have large : Known w (proj_value .Q64 cs) := by
    unfold proj_value
    split
    next v _ _ _ =>
      split
      · exact h _ (.head _)
      · trivial
    · trivial
  unfold decode_val
  split
  · rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact trivial
  · rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
      | exact trivial
      | (revert large
         simp only [Archi.ptr64, if_true]
         cases proj_value .Q64 cs <;> intro key <;> first | exact key | trivial)

/-- Values read from clean cells are clean. -/
theorem clean_value {w : World} {m p} {ch : MemoryChunk} {cs : List Memval} (hc : Chunk ch)
    (len : cs.length = width ch) (h : ∀ k c, cs[k]? = some c → CleanCell w c (m (p+k))) :
    Clean w (decode_val ch cs) (got ch m p) := by
  refine ⟨known_value hc fun c hm => ?_,load_value hc len fun k c hk => (h k c hk).2⟩
  obtain ⟨k,hk⟩ := List.getElem?_of_mem hm
  exact (h k c hk).1

theorem small_value {ch : MemoryChunk} {cs : List Memval} (hc : Chunk ch) (h : small ch = true) (b o) :
    decode_val ch cs ≠ .Vptr b o := by
  unfold decode_val
  split <;> rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact absurd h (by decide)
    | (intro h; cases h)

/-! ## Stores -/

private theorem fragment_get {v : Val} {n k : Nat} (h : k < n) :
    (inj_value_rec n v .Q64)[k]? = some (.Fragment v .Q64 (n-1-k)) := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero => simp [inj_value_rec]
    | succ k =>
      rw [inj_value_rec, List.getElem?_cons_succ, ih (by omega)]
      congr 2
      omega

theorem fragment_cells {v : Val} {k : Nat} (h : k < 8) :
    (inj_value .Q64 v)[k]? = some (.Fragment v .Q64 (7-k)) := fragment_get h

private theorem bytes_get {n k : Nat} {x : Nat} (h : k < n) :
    (bytes_of_int n x)[k]? = some (BitVec.ofNat 8 (byteOf x k)) := by
  induction n generalizing x k with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero =>
      simp only [bytes_of_int, List.getElem?_cons_zero, byteOf, Nat.pow_zero, Nat.div_one]
      congr 1
      apply BitVec.eq_of_toNat_eq
      simp
    | succ k =>
      rw [bytes_of_int, List.getElem?_cons_succ, show ((x : Int) / 256) = ((x/256 : Nat) : Int) by simp,
        ih (by omega)]
      simp only [byteOf, Nat.pow_succ, Nat.div_div_eq_div_mul, Nat.mul_comm 256]

private theorem byte_cells {w : World} {n k x y : Nat} {c : Memval}
    (h : (inj_bytes (encode_int n x))[k]? = some c)
    (hx : ∀ k < n, byteOf x k = byteOf y k) : MRel w c (byteOf y k) := by
  have hk : k < n := by
    have := (List.getElem?_eq_some_iff.mp h).1
    rwa [length_inj_bytes, encode_int_length] at this
  change (List.map _ (bytes_of_int n x))[k]? = _ at h
  rw [List.getElem?_map, bytes_get hk] at h
  cases h
  change byteOf y k = (BitVec.ofNat 8 _).toNat
  rw [BitVec.toNat_ofNat, ← hx k hk, Nat.mod_eq_of_lt]
  exact Nat.mod_lt _ (by decide)

private theorem undef_cells {w : World} {n k y : Nat} {c : Memval}
    (h : (List.replicate n Memval.Undef)[k]? = some c) : MRel w c y := by
  obtain ⟨hk,he⟩ := List.getElem?_eq_some_iff.mp h
  rw [List.getElem_replicate] at he
  subst he
  trivial

private theorem value_cells {w : World} {v : Val} {x : Word} {k : Nat} {c : Memval}
    (h : (inj_value .Q64 v)[k]? = some c) (hv : Rel w v x) : MRel w c (byteOf x.toNat k) := by
  have hk : k < 8 := by
    have := (List.getElem?_eq_some_iff.mp h).1
    rwa [length_inj_value] at this
  rw [fragment_cells hk] at h
  cases h
  exact ⟨by omega,x,hv,by congr 1; omega⟩

theorem encoded {w ch v x} (hc : Chunk ch) (hv : Rel w v x) :
    ∀ k c, (encode_val ch v)[k]? = some c → MRel w c (byteOf x.toNat k) := by
  intro k c h
  have part : ∀ {n : Nat} {i : Int32}, n ≤ 4 → low x = i →
      (inj_bytes (encode_int n (I32.unsigned i)))[k]? = some c → MRel w c (byteOf x.toNat k) := by
    intro n i hn hi h
    refine byte_cells h ?_
    intro k hk
    rw [← hi, byteOf_low (by omega)]
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · cases v <;> first | exact undef_cells (n := 4) h | exact part (by decide) hv h
  · cases v <;> first
      | exact undef_cells (n := 8) h
      | (refine byte_cells (n := 8) h ?_
         intro k hk
         rw [show x = _ from hv])
      | exact value_cells h hv
  · cases v <;> exact value_cells h hv
  · cases v <;> first | exact undef_cells (n := 1) h | exact part (by decide) hv h
  · cases v <;> first | exact undef_cells (n := 1) h | exact part (by decide) hv h
  · cases v <;> first | exact undef_cells (n := 2) h | exact part (by decide) hv h
  · cases v <;> first | exact undef_cells (n := 2) h | exact part (by decide) hv h
  · cases v <;> first | exact undef_cells (n := 4) h | exact part (by decide) hv h
  · cases v <;> first
      | exact undef_cells (n := 8) h
      | (refine byte_cells (n := 8) h ?_
         intro k hk
         rw [show x = _ from hv])

/-- A store leaves clean cells, unless it stores an address. -/
theorem clean_cells {w : World} {ch : MemoryChunk} {v : Val} {x : Word} (hc : Chunk ch) (hr : Rel w v x)
    (h : small ch = true ∨ Clean w v x) {k c} (hk : (encode_val ch v)[k]? = some c) :
    CleanCell w c (byteOf x.toNat k) := by
  have undef : ∀ {n : Nat}, (List.replicate n Memval.Undef)[k]? = some c → CleanCell w c (byteOf x.toNat k) := by
    intro n h
    obtain ⟨_,he⟩ := List.getElem?_eq_some_iff.mp h
    rw [List.getElem_replicate] at he
    subst he
    exact ⟨trivial,trivial⟩
  have bytes : ∀ {bl : List LCC.Byte}, (inj_bytes bl)[k]? = some c → KnownCell w c := by
    intro bl h
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp (List.mem_of_getElem? h)
    trivial
  have value : ∀ {v}, Known w v → (inj_value .Q64 v)[k]? = some c → KnownCell w c := by
    intro v hv h
    have hk : k < 8 := by
      have := (List.getElem?_eq_some_iff.mp h).1
      rwa [length_inj_value] at this
    rw [fragment_cells hk] at h
    cases h
    exact hv
  by_cases hs : small ch = true ∧ ∃ b o, v = .Vptr b o
  · obtain ⟨hs,b,o,rfl⟩ := hs
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
      | exact absurd hs (by decide)
      | exact undef (n := 4) hk
      | exact undef (n := 1) hk
      | exact undef (n := 2) hk
      | exact undef (n := 8) hk
  · have wide : Rel w.wide v x ∧ (small ch = true ∨ Known w v) := by
      rcases h with h | h
      · exact ⟨hr.widen fun b o e => (hs ⟨h,b,o,e⟩).elim,.inl h⟩
      · exact ⟨h.2,.inr h.1⟩
    refine ⟨?_,encoded hc wide.1 k c hk⟩
    have h := wide.2
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases v <;> first
      | exact (undef hk).1
      | exact bytes hk
      | exact value (h.resolve_left (by decide)) hk
      | exact value (v := _) trivial hk

end LCC.Binary.Calls
