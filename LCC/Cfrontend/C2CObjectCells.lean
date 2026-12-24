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

/-- Neither side modifies a byte that the other one touches, and not both
    emit events. -/
def Apart (X W Y V : Foot) (T U : Trace) : Prop :=
  (∀ b o, W b o → ¬ Y b o) ∧ (∀ b o, V b o → ¬ X b o) ∧ (T = [] ∨ U = [])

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
    functions with their events. -/
structure Site where
  mark : Int
  env : composite_env
  find : Ident → Ctypes.type → Block → Prop
  call : Block → Ctypes.type → List Val → Cells → Val → Cells → Foot → Foot → Trace → Prop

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

end LCC.Cfrontend.C2CProof.Objects
