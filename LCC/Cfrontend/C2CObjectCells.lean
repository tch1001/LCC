/-
  Memory as cells, one for each byte, without a memory state. A cell has the
  contents and the permissions of the byte. Footprints are sets of bytes.
  This is the state in which expressions with side effects on arbitrary
  objects are described without an order.
-/
import LCC.Cparser.ObjectCall
import LCC.Cfrontend.C2CTrace
import LCC.Cfrontend.Csem
import LCC.Cfrontend.C2CObjectCalm

namespace LCC.Cfrontend.C2CProof.Objects
open Ctypes

/-- What a memory has at an address. -/
@[ext] structure Cell where
  val : Memval
  perm : PermKind → Option Permission
  /-- At the header of a block, the permissions of all its bytes. An
      operator that asks if a pointer is valid reads this cell, and `free`
      writes it. -/
  all : Int → PermKind → Option Permission

abbrev Cells := Block → Int → Cell

abbrev Foot := Block → Int → Prop

open Cparser.CSemantics.Objects (margin)

/-- The contents of a memory. -/
def contents (m : Mem) (b : Block) (o : Int) : Memval := ZMap.get o (PMap.get b m.mem_contents)

/-- The cells of a memory. -/
def view (m : Mem) : Cells := fun b o => ⟨contents m b o, PMap.get b m.mem_access o,
  if o = -margin then PMap.get b m.mem_access else fun _ _ => none⟩

/-- The permission `p` is among those of the cell. -/
def Cell.may (c : Cell) (k : PermKind) (p : Permission) : Prop := Mem.perm_order' (c.perm k) p

theorem Cell.may.implies {c : Cell} {k : PermKind} {p q : Permission} (h : c.may k p) (ho : perm_order p q) :
    c.may k q := by
  unfold Cell.may Mem.perm_order' at *
  split at h
  · exact perm_order_trans _ _ _ h ho
  · exact h.elim

/-- The contents of a block. -/
def data (σ : Cells) (b : Block) (o : Int) : Memval := (σ b o).val

def Span (σ : Cells) (b : Block) (lo hi : Int) (k : PermKind) (p : Permission) : Prop :=
  ∀ o, lo ≤ o ∧ o < hi → (σ b o).may k p

def Access (σ : Cells) (c : MemoryChunk) (b : Block) (o : Int) (p : Permission) : Prop :=
  Span σ b o (o + size_chunk c) .Cur p ∧ align_chunk c ∣ o

@[reducible] def no : Foot := fun _ _ => False

@[reducible] def join (X Y : Foot) : Foot := fun b o => X b o ∨ Y b o

@[reducible] def range (b : Block) (lo n : Int) : Foot := fun c i => c = b ∧ lo ≤ i ∧ i < lo + n

open Classical in
/-- The cells after two independent evaluations, the first of which
    modifies `W` and gives `σ`. -/
noncomputable def merge (W : Foot) (σ τ : Cells) : Cells := fun b o => if W b o then σ b o else τ b o

/-! ## Ranges that hold an integer

  A function that counts in an object (`n++;` as a statement) moves the
  integer in a range of bytes by an amount. Two such updates of the same
  range have the same effect in both orders. A slot is such a range. -/

/-- A range of bytes: `n` bytes from the offset `lo` of the block `b`. -/
structure Slot where
  b : Block
  lo : Int
  n : Nat

abbrev Slots := Slot → Prop

/-- The bytes of a slot. -/
def Slot.has (r : Slot) : Foot := fun b o => b = r.b ∧ (r.lo : Int) ≤ o ∧ o < r.lo + r.n

@[reducible] def idle : Slots := fun _ => False

@[reducible] def also (R Q : Slots) : Slots := fun r => R r ∨ Q r

/-- The bytes of all slots. -/
def covers (R : Slots) : Foot := fun b o => ∃ r, R r ∧ r.has b o

/-- Two states of the cells are equal in a slot. -/
def On (r : Slot) (σ τ : Cells) : Prop := ∀ b o, r.has b o → σ b o = τ b o

def Meets (r q : Slot) : Prop := ∃ b o, r.has b o ∧ q.has b o

/-- Slots of two sides with a byte in common are the same slot. -/
def Compat (R Q : Slots) : Prop := ∀ r q, R r → Q q → Meets r q → r = q

/-- A slot that a description with the footprint `X` and the slots `R` at
    most updates as a whole: it touches none of its bytes otherwise, and
    updates no other slot that has a byte of it. -/
def Clean (X : Foot) (R : Slots) (r : Slot) : Prop :=
  (∀ b o, r.has b o → ¬ X b o) ∧ ∀ q, R q → Meets r q → q = r

/-- Neither side modifies a byte that the other one touches, and not both
    emit events. Both may update the same slots. `W` and `V` contain the
    bytes of the slots. -/
def Apart (X W : Foot) (R : Slots) (Y V : Foot) (Q : Slots) (T U : Trace) : Prop :=
  (∀ b o, W b o → ¬ Y b o) ∧ (∀ b o, V b o → ¬ X b o) ∧ Compat R Q ∧ (T = [] ∨ U = [])

def bytes : Nat → Int → (Int → Memval) → List Memval
  | 0, _, _ => []
  | n+1, o, c => c o :: bytes n (o + 1) c

/-- Replace the contents from `o` on. -/
def put (σ : Cells) (b : Block) (o : Int) (vs : List Memval) : Cells := fun c i =>
  if c = b ∧ o ≤ i ∧ i < o + vs.length then { σ c i with val := vs.getD (i - o).toNat .Undef } else σ c i

theorem put_perm (σ : Cells) (b : Block) (o : Int) (vs : List Memval) (c : Block) (i : Int) :
    (put σ b o vs c i).perm = (σ c i).perm ∧ (put σ b o vs c i).all = (σ c i).all := by
  unfold put; split <;> exact ⟨rfl, rfl⟩

theorem getN_bytes (n : Nat) (o : Int) (c : ZMap.t Memval) :
    Mem.getN n o c = bytes n o fun i => ZMap.get i c := by
  induction n generalizing o with
  | zero => rfl
  | succ n ih => simp only [Mem.getN, bytes, ih]

theorem bytes_length (n : Nat) (o : Int) (c : Int → Memval) : (bytes n o c).length = n := by
  induction n generalizing o with
  | zero => rfl
  | succ n ih => simp [bytes, ih]

theorem bytes_congr {n : Nat} {o : Int} {c d : Int → Memval} (h : ∀ i, o ≤ i → i < o + n → c i = d i) :
    bytes n o c = bytes n o d := by
  induction n generalizing o with
  | zero => rfl
  | succ n ih =>
    simp only [bytes]
    rw [h o (by omega) (by omega), ih fun i h₁ h₂ => h i (by omega) (by omega)]

theorem bytes_inject {j j' : Val.Meminj} {n : Nat} {o : Int} {c d : Int → Memval}
    (h : ∀ i, o ≤ i → i < o + n → memval_inject j (c i) (d i)) (hj : inject_incr j j') :
    ListForall2 (memval_inject j') (bytes n o c) (bytes n o d) := by
  induction n generalizing o with
  | zero => exact .nil
  | succ n ih =>
    exact .cons (memval_inject_incr _ _ _ _ (h o (by omega) (by omega)) hj)
      (ih fun i h₁ h₂ => h i (by omega) (by omega))

theorem get_setN (vs : List Memval) (o i : Int) (c : ZMap.t Memval) :
    ZMap.get i (Mem.setN vs o c) =
      if o ≤ i ∧ i < o + vs.length then vs.getD (i - o).toNat .Undef else ZMap.get i c := by
  induction vs generalizing o c with
  | nil => rw [if_neg (by simp only [List.length_nil]; omega)]; rfl
  | cons v vs ih =>
    simp only [Mem.setN, ih, List.length_cons]
    by_cases he : i = o
    · subst he
      rw [if_neg (by omega), if_pos (by omega), ZMap.gss]
      simp
    · by_cases h : o + 1 ≤ i ∧ i < o + 1 + vs.length
      · rw [if_pos h, if_pos (by omega)]
        have : (i - o).toNat = (i - (o + 1)).toNat + 1 := by omega
        rw [this, List.getD_cons_succ]
      · rw [if_neg h, if_neg (by omega), ZMap.gso _ _ _ _ he]

theorem view_put {b : Block} {o : Int} {vs : List Memval} {m m' : Mem} (ha : m'.mem_access = m.mem_access)
    (h : m'.mem_contents = PMap.set b (Mem.setN vs o (PMap.get b m.mem_contents)) m.mem_contents) :
    view m' = put (view m) b o vs := by
  funext c i
  simp only [view, contents, put, h, ha, PMap.gsspec]
  by_cases hc : c = b
  · subst hc; simp only [if_true, get_setN, true_and]; split <;> rfl
  · simp [hc]

theorem store_view {c : MemoryChunk} {m m' : Mem} {b : Block} {o : Int} {v : Val}
    (h : Mem.store c m b o v = some m') : view m' = put (view m) b o (encode_val c v) := by
  unfold Mem.store at h
  split at h
  · cases h; exact view_put rfl rfl
  · contradiction

theorem storebytes_view {m m' : Mem} {b : Block} {o : Int} {vs : List Memval}
    (h : Mem.storebytes m b o vs = some m') : view m' = put (view m) b o vs := by
  unfold Mem.storebytes at h
  split at h
  · cases h; exact view_put rfl rfl
  · contradiction

/-! ## Access to an object -/

/-- What stays fixed during a full expression. Nothing is written at the
    offset `mark`: a footprint contains it for the blocks that a call
    creates. `find` gives the blocks of names and `call` the effects of
    functions with their events: the bytes touched, those modified, and the
    slots updated. -/
structure Site where
  mark : Int
  env : composite_env
  find : Ident → Ctypes.type → Block → Prop
  call : Block → Ctypes.type → List Val → Cells → Val → Cells → Foot → Foot → Slots → Trace → Prop

/-- The type of a bit-field, with any attributes. -/
def Bits (ty : Ctypes.type) (sz : intsize) (sg : signedness) (pos width : Int) : Prop :=
  (∃ a, ty = .Tint sz (if width < bitsize_intsize sz then .Signed else sg) a) ∧
    0 ≤ pos ∧ (0 < width ∧ width ≤ bitsize_intsize sz) ∧ pos + width ≤ Cop.bitsize_carrier sz

/-- The number in the carrier of a bit-field. -/
def Carries (σ : Cells) (b : Block) (o : Ptrofs) (sz : intsize) (c : Int32) : Prop :=
  decode_val (Cop.chunk_for_carrier sz)
    (bytes (size_chunk_nat (Cop.chunk_for_carrier sz)) (POfs.unsigned o) (data σ b)) = .Vint c

/-- The value of an object or bit-field of type `ty`, and the bytes read. -/
inductive Fetch (ty : Ctypes.type) (σ : Cells) (b : Block) (o : Ptrofs) :
    bitfield → Val → Foot → Prop
  | value (chunk) : access_mode ty = .By_value chunk →
      POfs.unsigned o + size_chunk chunk ≤ I64.modulus →
      Access σ chunk b (POfs.unsigned o) .Readable →
      Fetch ty σ b o .Full (decode_val chunk (bytes (size_chunk_nat chunk) (POfs.unsigned o) (data σ b)))
        (range b (POfs.unsigned o) (size_chunk chunk))
  | reference : access_mode ty = .By_reference → Fetch ty σ b o .Full (.Vptr b o) no
  | copy : access_mode ty = .By_copy → Fetch ty σ b o .Full (.Vptr b o) no
  | bits {sz sg pos width c} : Bits ty sz sg pos width →
      POfs.unsigned o + size_chunk (Cop.chunk_for_carrier sz) ≤ I64.modulus →
      Access σ (Cop.chunk_for_carrier sz) b (POfs.unsigned o) .Readable → Carries σ b o sz c →
      Fetch ty σ b o (.Bits sz sg pos width) (.Vint (Cop.bitfield_extract sz sg pos width c))
        (range b (POfs.unsigned o) (size_chunk (Cop.chunk_for_carrier sz)))

open Cparser.CSemantics.Objects (insertBits)

/-- The value `v` is stored in an object of type `ty`. For structures it
    is the address of the source. The second value is the one that the
    assignment has, which differs for bit-fields. -/
inductive Store (ce : composite_env) (ty : Ctypes.type) (σ : Cells) (b : Block) (o : Ptrofs) :
    bitfield → Val → Val → Cells → Foot → Foot → Prop
  | value (chunk v) : access_mode ty = .By_value chunk →
      POfs.unsigned o + size_chunk chunk ≤ I64.modulus →
      Access σ chunk b (POfs.unsigned o) .Writable →
      Store ce ty σ b o .Full v v (put σ b (POfs.unsigned o) (encode_val chunk v))
        (range b (POfs.unsigned o) (size_chunk chunk)) (range b (POfs.unsigned o) (size_chunk chunk))
  | copy (c q) : access_mode ty = .By_copy →
      alignof_blockcopy ce ty ∣ POfs.unsigned q → alignof_blockcopy ce ty ∣ POfs.unsigned o →
      (c ≠ b ∨ POfs.unsigned q = POfs.unsigned o ∨
        POfs.unsigned q + sizeof ce ty ≤ POfs.unsigned o ∨
        POfs.unsigned o + sizeof ce ty ≤ POfs.unsigned q) →
      Span σ c (POfs.unsigned q) (POfs.unsigned q + sizeof ce ty) .Cur .Readable →
      Span σ b (POfs.unsigned o) (POfs.unsigned o + sizeof ce ty) .Cur .Writable →
      Store ce ty σ b o .Full (.Vptr c q) (.Vptr c q)
        (put σ b (POfs.unsigned o) (bytes (sizeof ce ty).toNat (POfs.unsigned q) (data σ c)))
        (join (range c (POfs.unsigned q) (sizeof ce ty)) (range b (POfs.unsigned o) (sizeof ce ty)))
        (range b (POfs.unsigned o) (sizeof ce ty))
  | bits {sz sg pos width c n} : Bits ty sz sg pos width →
      POfs.unsigned o + size_chunk (Cop.chunk_for_carrier sz) ≤ I64.modulus →
      Access σ (Cop.chunk_for_carrier sz) b (POfs.unsigned o) .Writable → Carries σ b o sz c →
      Store ce ty σ b o (.Bits sz sg pos width) (.Vint n) (.Vint (Cop.bitfield_normalize sz sg width n))
        (put σ b (POfs.unsigned o) (encode_val (Cop.chunk_for_carrier sz)
          (.Vint (insertBits (Cop.first_bit sz pos width) width c n))))
        (range b (POfs.unsigned o) (size_chunk (Cop.chunk_for_carrier sz)))
        (range b (POfs.unsigned o) (size_chunk (Cop.chunk_for_carrier sz)))

variable {ce : composite_env} {ty : Ctypes.type} {σ σ' τ : Cells} {b : Block} {o : Ptrofs}
  {f : bitfield} {v w : Val} {X W : Foot}

theorem Bits.still {sz : intsize} {sg : signedness} {pos width : Int} (h : Bits (calm ty) sz sg pos width) :
    Bits ty sz sg pos width := by
  obtain ⟨⟨a, h⟩, hf⟩ := h
  refine ⟨?_, hf⟩
  cases ty <;> cases h
  exact ⟨_, rfl⟩

theorem Carries.cong {sz : intsize} {c : Int32} (h : Carries σ b o sz c)
    (ht : ∀ i, POfs.unsigned o ≤ i → i < POfs.unsigned o + size_chunk (Cop.chunk_for_carrier sz) → τ b i = σ b i) :
    Carries τ b o sz c := by
  unfold Carries
  rw [bytes_congr (c := data τ b) (d := data σ b) fun i h₁ h₂ =>
    congrArg Cell.val (ht i h₁ (by rwa [size_chunk_conv]))]
  exact h

theorem Span.cong {lo hi : Int} {k : PermKind} {p : Permission} (h : Span σ b lo hi k p)
    (ht : ∀ i, lo ≤ i → i < hi → τ b i = σ b i) : Span τ b lo hi k p :=
  fun i hi => by rw [ht i hi.1 hi.2]; exact h i hi

theorem Access.cong {c : MemoryChunk} {i : Int} {p : Permission} (h : Access σ c b i p)
    (ht : ∀ o, i ≤ o → o < i + size_chunk c → τ b o = σ b o) : Access τ c b i p :=
  ⟨Span.cong h.1 ht, h.2⟩

/-- The qualifier does not matter for an access. -/
theorem Fetch.still (h : Fetch (calm ty) σ b o f v X) : Fetch ty σ b o f v X := by
  cases h with
  | value chunk h₁ h₂ h₃ => exact .value chunk (by rwa [calm_mode] at h₁) h₂ h₃
  | reference h => exact .reference (by rwa [calm_mode] at h)
  | copy h => exact .copy (by rwa [calm_mode] at h)
  | bits h₁ h₂ h₃ h₄ => exact .bits h₁.still h₂ h₃ h₄

theorem Store.still (h : Store ce (calm ty) σ b o f v w σ' X W) : Store ce ty σ b o f v w σ' X W := by
  cases h with
  | value chunk _ h₁ h₂ h₃ => exact .value chunk v (by rwa [calm_mode] at h₁) h₂ h₃
  | copy c q h₁ h₂ h₃ h₄ h₅ h₆ =>
    rw [calm_mode] at h₁
    simp only [calm_blockcopy, calm_sizeof] at h₂ h₃ h₄ h₅ h₆ ⊢
    exact .copy c q h₁ h₂ h₃ h₄ h₅ h₆
  | bits h₁ h₂ h₃ h₄ => exact .bits h₁.still h₂ h₃ h₄

theorem Fetch.cong (h : Fetch ty σ b o f v X) (ht : ∀ c i, X c i → τ c i = σ c i) :
    Fetch ty τ b o f v X := by
  cases h with
  | value chunk h₁ h₃ h₄ =>
    rw [bytes_congr (c := data σ b) (d := data τ b)]
    · exact .value chunk h₁ h₃ (h₄.cong fun i h₁ h₂ => ht b i ⟨rfl, h₁, h₂⟩)
    · exact fun i h₁ h₂ => (congrArg Cell.val (ht b i ⟨rfl, h₁, by rwa [size_chunk_conv]⟩)).symm
  | reference h => exact .reference h
  | copy h => exact .copy h
  | bits h₁ h₂ h₃ h₄ =>
    exact .bits h₁ h₂ (h₃.cong fun i h₁ h₂ => ht b i ⟨rfl, h₁, h₂⟩) (h₄.cong fun i h₁ h₂ => ht b i ⟨rfl, h₁, h₂⟩)

theorem Store.sub (h : Store ce ty σ b o f v w σ' X W) : ∀ c i, W c i → X c i := by
  cases h with
  | value | bits => exact fun _ _ h => h
  | copy => exact fun _ _ h => .inr h

theorem Store.frame (h : Store ce ty σ b o f v w σ' X W) : ∀ c i, ¬ W c i → σ' c i = σ c i := by
  cases h with
  | value | bits =>
    intro c i hn
    simp only [put, encode_val_length]
    rw [if_neg (by rw [← size_chunk_conv]; exact hn)]
  | copy c q _ _ _ _ _ _ =>
    intro c i hn
    simp only [put, bytes_length]
    have := sizeof_pos ce ty
    rw [if_neg (by rw [Int.toNat_of_nonneg this]; exact hn)]

/-- Nothing before the start of a block is written. -/
theorem Store.low (h : Store ce ty σ b o f v w σ' X W) : ∀ c i, W c i → 0 ≤ i := by
  cases h <;> (rintro c i ⟨rfl, h₁, _⟩; exact Int.le_trans (I64.unsigned_range_2 o).1 h₁)

theorem Store.cong (h : Store ce ty σ b o f v w σ' X W) (ht : ∀ c i, X c i → τ c i = σ c i) :
    Store ce ty τ b o f v w (merge W σ' τ) X W := by
  have he : ∀ {chunk : MemoryChunk} {v}, (∀ i, POfs.unsigned o ≤ i → i < POfs.unsigned o + size_chunk chunk →
      τ b i = σ b i) → merge (range b (POfs.unsigned o) (size_chunk chunk))
      (put σ b (POfs.unsigned o) (encode_val chunk v)) τ =
        put τ b (POfs.unsigned o) (encode_val chunk v) := by
    intro chunk v ht
    funext c i
    simp only [merge, put, encode_val_length, ← size_chunk_conv]
    split
    · rename_i h; rw [h.1, ht i h.2.1 h.2.2]
    · rfl
  cases h with
  | value chunk _ h₁ h₃ h₄ =>
    have ht := fun i h₁ h₂ => ht b i ⟨rfl, h₁, h₂⟩
    rw [he ht]
    exact .value chunk v h₁ h₃ (h₄.cong ht)
  | bits h₁ h₂ h₃ h₄ =>
    have ht := fun i h₁ h₂ => ht b i ⟨rfl, h₁, h₂⟩
    rw [he ht]
    exact .bits h₁ h₂ (h₃.cong ht) (h₄.cong ht)
  | copy c q h₁ h₂ h₃ h₄ h₅ h₆ =>
    have hp := sizeof_pos ce ty
    have hs : bytes (sizeof ce ty).toNat (POfs.unsigned q) (data σ c) =
        bytes (sizeof ce ty).toNat (POfs.unsigned q) (data τ c) :=
      bytes_congr fun i h₁ h₂ => (congrArg Cell.val (ht c i (.inl ⟨rfl, h₁, by omega⟩))).symm
    have he : merge (range b (POfs.unsigned o) (sizeof ce ty))
        (put σ b (POfs.unsigned o) (bytes (sizeof ce ty).toNat (POfs.unsigned q) (data σ c))) τ =
          put τ b (POfs.unsigned o) (bytes (sizeof ce ty).toNat (POfs.unsigned q) (data τ c)) := by
      rw [hs]
      funext d i
      simp only [merge, put, bytes_length, Int.toNat_of_nonneg hp]
      split
      · rename_i h; rw [h.1, ht b i (.inr ⟨rfl, h.2⟩)]
      · rfl
    rw [he]
    exact .copy c q h₁ h₂ h₃ h₄ (h₅.cong fun i h₁ h₂ => ht c i (.inl ⟨rfl, h₁, h₂⟩))
      (h₆.cong fun i h₁ h₂ => ht b i (.inr ⟨rfl, h₁, h₂⟩))

/-! ## Moving the integer in a slot -/

theorem bytes_getD (n : Nat) (o : Int) (c : Int → Memval) (k : Nat) (h : k < n) :
    (bytes n o c).getD k .Undef = c (o + k) := by
  induction n generalizing o k with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero => simp [bytes]
    | succ k =>
      simp only [bytes, List.getD_cons_succ]
      rw [ih (o + 1) k (by omega)]
      congr 1; omega

theorem bytes_put (σ : Cells) (b : Block) (o : Int) (vs : List Memval) :
    bytes vs.length o (data (put σ b o vs) b) = vs := by
  induction vs generalizing o with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.length_cons, bytes]
    congr 1
    · show (put σ b o (v :: vs) b o).val = v
      unfold put
      rw [if_pos ⟨rfl, Int.le_refl _, by simp only [List.length_cons]; omega⟩]
      simp
    · refine Eq.trans (bytes_congr fun i h₁ h₂ => ?_) (ih (o + 1))
      show (put σ b o (v :: vs) b i).val = (put σ b (o + 1) vs b i).val
      unfold put
      rw [if_pos ⟨rfl, by omega, by simp only [List.length_cons]; omega⟩, if_pos ⟨rfl, by omega, by omega⟩]
      have : (i - o).toNat = (i - (o + 1)).toNat + 1 := by omega
      simp only [this, List.getD_cons_succ]

theorem put_put (σ : Cells) (b : Block) (o : Int) (vs ws : List Memval) (h : vs.length = ws.length) :
    put (put σ b o vs) b o ws = put σ b o ws := by
  funext c i
  simp only [put, h]
  split <;> rfl

theorem put_self (σ : Cells) (b : Block) (o : Int) (n : Nat) : put σ b o (bytes n o (data σ b)) = σ := by
  funext c i
  simp only [put, bytes_length]
  split
  · rename_i h
    obtain ⟨rfl, h₁, h₂⟩ := h
    apply Cell.ext
    · show (bytes n o (data σ c)).getD (i - o).toNat .Undef = (σ c i).val
      rw [bytes_getD _ _ _ _ (by omega)]
      simp only [data]; congr 2; omega
    · rfl
    · rfl
  · rfl

theorem bytes_of_int_of_bytes (l : List Byte) : bytes_of_int l.length (int_of_bytes l) = l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    simp only [List.length_cons, bytes_of_int, int_of_bytes]
    have hb := b.isLt
    congr 1
    · apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofInt]
      have : (2 : Nat) ^ 8 = 256 := rfl
      omega
    · rw [show ((b.toNat : Int) + int_of_bytes l * 256) / 256 = int_of_bytes l by omega]
      exact ih

theorem encode_decode_int (bs : List Byte) : encode_int bs.length (decode_int bs) = bs := by
  unfold encode_int decode_int
  have := bytes_of_int_of_bytes (rev_if_be bs)
  rw [rev_if_be_length] at this
  rw [this, rev_if_be_involutive]

theorem encode_int_congr {n : Nat} {x y : Int} (h : x % 2 ^ (n * 8) = y % 2 ^ (n * 8)) :
    encode_int n x = encode_int n y := by
  unfold encode_int; rw [bytes_of_int_mod n x y h]

theorem encode_int_inj {n : Nat} {x y : Int} (h : encode_int n x = encode_int n y) :
    x % 2 ^ (n * 8) = y % 2 ^ (n * 8) := by
  rw [← decode_encode_int, ← decode_encode_int, h]

/-- The integer in a slot, moved by `d`. Cells that do not hold the bytes
    of an integer stay as they are. -/
def bump (r : Slot) (d : Int) (σ : Cells) : Cells :=
  match proj_bytes (bytes r.n r.lo (data σ r.b)) with
  | some bs => put σ r.b r.lo (inj_bytes (encode_int r.n (decode_int bs + d)))
  | none => σ

section
variable {r : Slot} {σ τ ρ : Cells} {d e : Int}

theorem On.refl (r : Slot) (σ : Cells) : On r σ σ := fun _ _ _ => rfl

theorem On.symm (h : On r σ τ) : On r τ σ := fun b o hb => (h b o hb).symm

theorem On.trans (h : On r σ τ) (h' : On r τ ρ) : On r σ ρ := fun b o hb => (h b o hb).trans (h' b o hb)

theorem On.listed (h : On r σ τ) : bytes r.n r.lo (data σ r.b) = bytes r.n r.lo (data τ r.b) :=
  bytes_congr fun i h₁ h₂ => congrArg Cell.val (h r.b i ⟨rfl, h₁, h₂⟩)

theorem bump_of {bs : List Byte} (h : proj_bytes (bytes r.n r.lo (data σ r.b)) = some bs) (d : Int) :
    bump r d σ = put σ r.b r.lo (inj_bytes (encode_int r.n (decode_int bs + d))) := by
  unfold bump; rw [h]

theorem bump_none (h : proj_bytes (bytes r.n r.lo (data σ r.b)) = none) (d : Int) : bump r d σ = σ := by
  unfold bump; rw [h]

theorem bump_out {b : Block} {o : Int} (h : ¬ r.has b o) (d : Int) (σ : Cells) : bump r d σ b o = σ b o := by
  cases hp : proj_bytes (bytes r.n r.lo (data σ r.b)) with
  | none => rw [bump_none hp]
  | some bs =>
    rw [bump_of hp]
    simp only [put, inj_bytes, List.length_map, encode_int_length]
    exact if_neg h

theorem bump_perm (r : Slot) (d : Int) (σ : Cells) (b : Block) (o : Int) :
    (bump r d σ b o).perm = (σ b o).perm ∧ (bump r d σ b o).all = (σ b o).all := by
  cases hp : proj_bytes (bytes r.n r.lo (data σ r.b)) with
  | none => rw [bump_none hp]; exact ⟨rfl, rfl⟩
  | some bs => rw [bump_of hp]; exact put_perm ..

/-- The contents of the slot after a move. -/
theorem bump_bytes {bs : List Byte} (h : proj_bytes (bytes r.n r.lo (data σ r.b)) = some bs) (d : Int) :
    bytes r.n r.lo (data (bump r d σ) r.b) = inj_bytes (encode_int r.n (decode_int bs + d)) := by
  rw [bump_of h]
  have := bytes_put σ r.b r.lo (inj_bytes (encode_int r.n (decode_int bs + d)))
  simpa only [inj_bytes, List.length_map, encode_int_length] using this

theorem On.shift (h : On r σ τ) (d : Int) : On r (bump r d σ) (bump r d τ) := by
  intro b o hb
  have e := h.listed
  unfold bump; rw [← e]
  cases proj_bytes (bytes r.n r.lo (data σ r.b)) with
  | none => exact h b o hb
  | some bs => simp only [put]; rw [h b o hb]

theorem bump_add (r : Slot) (d e : Int) (σ : Cells) : bump r e (bump r d σ) = bump r (d + e) σ := by
  cases hp : proj_bytes (bytes r.n r.lo (data σ r.b)) with
  | none => rw [bump_none hp, bump_none hp, bump_none hp]
  | some bs =>
    have hb := bump_bytes hp d
    rw [bump_of (by rw [hb]; exact proj_inj_bytes _) e, bump_of hp, bump_of hp,
      put_put _ _ _ _ _ (by simp only [inj_bytes, List.length_map, encode_int_length])]
    congr 2
    apply encode_int_congr
    rw [decode_encode_int, Int.emod_add_emod, Int.add_assoc]

theorem bump_zero (r : Slot) (σ : Cells) : bump r 0 σ = σ := by
  cases hp : proj_bytes (bytes r.n r.lo (data σ r.b)) with
  | none => exact bump_none hp 0
  | some bs =>
    rw [bump_of hp, Int.add_zero]
    have hi := inj_proj_bytes _ _ hp
    have hl : bs.length = r.n := by
      have := congrArg List.length hi
      simpa only [bytes_length, inj_bytes, List.length_map] using this.symm
    rw [← hl, encode_decode_int, ← hi]
    exact put_self σ r.b r.lo r.n

/-- A move and the opposite move. -/
theorem On.back (h : On r τ (bump r d σ)) : On r σ (bump r (-d) τ) := by
  have := h.shift (-d)
  rw [bump_add, Int.add_right_neg, bump_zero] at this
  exact this.symm

/-- One move after another. -/
theorem On.next (h : On r τ (bump r d σ)) (h' : On r ρ (bump r e τ)) : On r ρ (bump r (d + e) σ) := by
  have := h.shift e
  rw [bump_add] at this
  exact h'.trans this

private theorem mod_shift {M x y d e : Int} (h : (x + d) % M = (x + e) % M) : (y + d) % M = (y + e) % M := by
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero] at h ⊢
  rwa [show y + d - (y + e) = x + d - (x + e) by omega]

/-- Two amounts that move one state of a slot to the same contents do so
    for every state that came from it by a move. -/
theorem On.alike {σ' : Cells} {f : Int} (h : On r (bump r d σ) (bump r e σ)) (h' : On r σ' (bump r f σ)) :
    On r (bump r d σ') (bump r e σ') := by
  cases hp : proj_bytes (bytes r.n r.lo (data σ r.b)) with
  | none =>
    rw [bump_none hp] at h'
    have hq : proj_bytes (bytes r.n r.lo (data σ' r.b)) = none := by rw [h'.listed, hp]
    rw [bump_none hq, bump_none hq]
    exact On.refl _ _
  | some bs =>
    have h₁ := h.listed
    rw [bump_bytes hp, bump_bytes hp] at h₁
    have h₂ := congrArg proj_bytes h₁
    rw [proj_inj_bytes, proj_inj_bytes] at h₂
    have hx := encode_int_inj (Option.some.inj h₂)
    have hq : proj_bytes (bytes r.n r.lo (data σ' r.b)) = some (encode_int r.n (decode_int bs + f)) := by
      rw [h'.listed, bump_bytes hp]; exact proj_inj_bytes _
    rw [bump_of hq, bump_of hq, encode_int_congr (mod_shift hx)]
    exact On.refl _ _

end

end LCC.Cfrontend.C2CProof.Objects
