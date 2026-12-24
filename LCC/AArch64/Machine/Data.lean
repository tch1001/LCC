/-
  The first memory of a program, on the machine.

  Definitions get addresses one after the other: code from `lo` on, data from
  `mid` on, with the constants of the code between them and the stack after
  the data. The bytes are written into a table in the order in which
  `Genv.init_mem` stores them, so that the two memories correspond at every
  step.
-/
import LCC.AArch64.Machine.Simulation
import Std.Data.HashMap.Lemmas

namespace LCC.AArch64.Machine
open Asm

/-! ## Memory as a table -/

abbrev Table := Std.HashMap Address (BitVec 8)

/-- Bytes that were never written are zero. -/
def look (t : Table) : Memory := fun a => t.getD a 0

def put (t : Table) (a : Address) : Nat → BitVec 64 → Table
  | 0, _ => t
  | n + 1, v => put (t.insert a (v.setWidth 8)) (a + 1) n (v >>> 8)

theorem look_insert (t : Table) (a : Address) (b : BitVec 8) : look (t.insert a b) = upd (look t) a b := by
  funext x
  simp only [look, upd, Std.HashMap.getD_insert]
  by_cases h : a = x
  · simp [h]
  · simp [h, Ne.symm h]

theorem look_put (t : Table) (a : Address) (n : Nat) (v : BitVec 64) : look (put t a n v) = writeBytes (look t) a n v := by
  induction n generalizing t a v with
  | zero => rfl
  | succ n ih => rw [put, writeBytes, ih, look_insert]

/-- Write a zero. Most bytes are zero already, and need no entry. -/
def clear (t : Table) (a : Address) : Table := if t.getD a 0 = 0 then t else t.insert a 0

theorem look_clear (t : Table) (a : Address) : look (clear t a) = writeBytes (look t) a 1 0 := by
  unfold clear
  split
  · rename_i h
    funext x
    simp only [writeBytes, upd, look]
    split
    · rename_i e; subst e; exact h
    · rfl
  · exact look_insert t a 0

/-! ## Addresses -/

abbrev Def := Ident × Globdef Asm.Fundef Unit

structure Cursor where
  places : PTree.t Address
  next : Block
  code : Nat
  data : Nat
  /-- The alignment of each variable. -/
  align : Ident → Nat

/-- The next multiple of 16 after `size` bytes and at least one more. -/
def after (a size : Nat) : Nat := (a + size + 16) / 16 * 16

/-- The next multiple of `k` from `a` on. -/
def alignUp (a k : Nat) : Nat := (a + (k - 1)) / (k - 1 + 1) * (k - 1 + 1)

theorem alignUp_le (a k : Nat) : a ≤ alignUp a k := by
  have h := Nat.div_add_mod (a + (k - 1)) (k - 1 + 1)
  have lt := Nat.mod_lt (a + (k - 1)) (Nat.succ_pos (k - 1))
  rw [Nat.mul_comm] at h
  rw [alignUp]
  generalize (a + (k - 1)) / (k - 1 + 1) * (k - 1 + 1) = x at h ⊢
  generalize (a + (k - 1)) % (k - 1 + 1) = y at h lt
  omega

/-- Library functions get room for sixteen instructions. -/
def codeSize : Asm.Fundef → Nat
  | .Internal f => Expand.bytes f.fn_code
  | .External _ => 64

def dataSize (v : Globvar Unit) : Nat := (init_data_list_size v.gvar_init).toNat

namespace Cursor

def start (align : Ident → Nat) (code data : Nat) : Cursor := ⟨PTree.empty _, .xH, code, data, align⟩

/-- The address of the variable `id` if it comes next. -/
def here (c : Cursor) (id : Ident) : Nat := alignUp c.data (c.align id)

def add (c : Cursor) : Def → Cursor
  | (_, .Gfun f) =>
    { c with places := PTree.set c.next (BitVec.ofNat 64 c.code) c.places, next := c.next.succ, code := after c.code (codeSize f) }
  | (id, .Gvar v) =>
    { c with places := PTree.set c.next (BitVec.ofNat 64 (c.here id)) c.places, next := c.next.succ, data := c.here id + dataSize v }

def addAll (c : Cursor) (l : List Def) : Cursor := l.foldl add c

theorem add_next (c : Cursor) (d : Def) : (c.add d).next = c.next.succ := by
  obtain ⟨_, _ | _⟩ := d <;> rfl

theorem next_le (l : List Def) (c : Cursor) : Pos.le c.next (c.addAll l).next := by
  induction l generalizing c with
  | nil => exact Pos.le_refl _
  | cons d l ih =>
    have h := ih (c.add d)
    rw [add_next] at h
    exact Pos.le_trans (Pos.le_succ _) h

theorem addAll_get (l : List Def) (c : Cursor) {b : Block} (h : Pos.lt b c.next) :
    PTree.get b (c.addAll l).places = PTree.get b c.places := by
  induction l generalizing c with
  | nil => rfl
  | cons d l ih =>
    rw [addAll, List.foldl_cons, ← addAll, ih (c.add d) (by rw [add_next]; exact Pos.lt_trans_succ h)]
    have ne : b ≠ c.next := by rintro rfl; exact Pos.lt_irrefl _ h
    obtain ⟨_, _ | _⟩ := d <;> exact PTree.gso _ _ _ _ ne

/-- Blocks that are not allocated have no address. -/
theorem addAll_new (l : List Def) (c : Cursor) {b : Block} (h : Pos.le (c.addAll l).next b) :
    PTree.get b (c.addAll l).places = PTree.get b c.places := by
  induction l generalizing c with
  | nil => rfl
  | cons d l ih =>
    rw [addAll, List.foldl_cons, ← addAll] at h ⊢
    rw [ih (c.add d) h]
    have lt : Pos.lt c.next b := by
      refine Nat.lt_of_lt_of_le (Pos.lt_succ _) (Nat.le_trans ?_ h)
      rw [← add_next c d]
      exact next_le l _
    have ne : b ≠ c.next := by rintro rfl; exact Pos.lt_irrefl _ lt
    obtain ⟨_, _ | _⟩ := d <;> exact PTree.gso _ _ _ _ ne

theorem addAll_le (l : List Def) (c : Cursor) :
    c.code ≤ (c.addAll l).code ∧ c.data ≤ (c.addAll l).data ∧ Pos.le c.next (c.addAll l).next := by
  induction l generalizing c with
  | nil => exact ⟨Nat.le_refl _, Nat.le_refl _, Pos.le_refl _⟩
  | cons d l ih =>
    obtain ⟨h₁, h₂, h₃⟩ := ih (c.add d)
    have : c.code ≤ (c.add d).code ∧ c.data ≤ (c.add d).data := by
      obtain ⟨id, _ | _⟩ := d
      · simp only [add, after]; omega
      · have := alignUp_le c.data (c.align id)
        simp only [add, here]; omega
    rw [add_next] at h₃
    exact ⟨Nat.le_trans this.1 h₁, Nat.le_trans this.2 h₂, Pos.le_trans (Pos.le_succ _) h₃⟩

end Cursor

/-! ## Bytes of the data -/

def storeItem (A : Place) (ge : Genv) (t : Table) (a : Address) : InitData → Option Table
  | .Init_int8 n => some (put t a 1 (n.setWidth 64))
  | .Init_int16 n => some (put t a 2 (n.setWidth 64))
  | .Init_int32 n => some (put t a 4 (n.setWidth 64))
  | .Init_int64 n => some (put t a 8 n)
  | .Init_float32 n => some (put t a 4 (ofSgl n))
  | .Init_float64 n => some (put t a 8 (ofDbl n))
  | .Init_addrof id ofs => ((LCC.Genv.find_symbol ge id).bind A).map fun x => put t a 8 (x + ofs)
  | .Init_space _ => some t

def storeItems (A : Place) (ge : Genv) (t : Table) (a : Address) : List InitData → Option Table
  | [] => some t
  | i :: l => (storeItem A ge t a i).bind fun t => storeItems A ge t (a + BitVec.ofInt 64 (init_data_size i)) l

def storeZeros (t : Table) (a : Address) : Nat → Table
  | 0 => t
  | n + 1 => storeZeros (clear t a) (a + 1) n

def storeData (A : Place) (ge : Genv) (t : Table) (c : Cursor) : List Def → Option Table
  | [] => some t
  | (id, .Gfun f) :: l => storeData A ge t (c.add (id, .Gfun f)) l
  | (id, .Gvar v) :: l =>
    let a := BitVec.ofNat 64 (c.here id)
    (storeItems A ge (storeZeros t a (dataSize v)) a v.gvar_init).bind fun t => storeData A ge t (c.add (id, .Gvar v)) l

/-! ## Stores through addresses -/

variable {A : Place} {zones : Zones} {m m' m₁ : Mem} {mem : Memory} {v : Val} {w : BitVec 64} {chunk : MemoryChunk}
  {b : Block} {o p : Int} {a : Address} {t t' : Table} {ge : Genv} {lo mid code data : Nat}

/-- `m'` comes from `m` by stores. -/
structure Stored (A : Place) (zones : Zones) (m m' : Mem) (mem : Memory) : Prop where
  rel : MemRel A m' mem
  layout : Layout A zones m'
  perm : ∀ b o p, Mem.perm m' b o .Cur p → Mem.perm m b o .Cur p
  next : m'.nextblock = m.nextblock

theorem Stored.trans {mem' : Memory} (h : Stored A zones m m₁ mem) (h' : Stored A zones m₁ m' mem') : Stored A zones m m' mem' :=
  ⟨h'.rel, h'.layout, fun b o p hp => h.perm b o p (h'.perm b o p hp), h'.next.trans h.next⟩

theorem MemRel.write (rel : MemRel A m mem) (lay : Layout A zones m) (h : Mem.store chunk m b o v = some m') (ha : A b = some a)
    (hv : Rep A v w) (from_ : 0 ≤ o) : Stored A zones m m' (writeBytes mem (a + BitVec.ofInt 64 o) (size_chunk_nat chunk) w) := by
  have valid := (Mem.store_valid_access_3 _ _ _ _ _ _ h).1
  rw [size_chunk_conv] at valid
  have pos : 0 < size_chunk_nat chunk := by cases chunk <;> decide
  have nonempty : ∀ x, o ≤ x → x < o + size_chunk_nat chunk → Mem.perm m b x .Cur .Nonempty := fun x h₁ h₂ =>
    Mem.perm_implies _ _ _ _ _ _ (valid x ⟨h₁, h₂⟩) (by constructor)
  have lower := from_
  obtain ⟨a₂, ha₂, -, upper⟩ := lay.placed b (o + size_chunk_nat chunk - 1) (by omega) (nonempty _ (by omega) (by omega))
  have e : POfs.unsigned (POfs.repr o) = o := by
    simp only [POfs.unsigned, I64.unsigned, POfs.repr, I64.repr, BitVec.toNat_ofInt]
    omega
  have h' : Mem.storev chunk m (.Vptr b (POfs.repr o)) v = some m' := by
    simp only [Mem.storev, e, size_chunk_conv]
    rw [if_pos (by have : I64.modulus = 2 ^ 64 := rfl; omega)]
    exact h
  obtain ⟨h₁, h₂⟩ := rel.store lay h' (wa := a + BitVec.ofInt 64 o) ⟨a, ha, rfl⟩ hv
  exact ⟨h₁, h₂, fun b o p hp => Mem.perm_store_2 _ _ _ _ _ _ h b o _ p hp, Mem.nextblock_store _ _ _ _ _ _ h⟩

theorem storeItem_ok (rel : MemRel A m (look t)) (lay : Layout A zones m) (ha : A b = some a) (from_ : 0 ≤ p) {i : InitData}
    (h : LCC.Genv.store_init_data ge m b p i = some m') (h' : storeItem A ge t (a + BitVec.ofInt 64 p) i = some t') :
    Stored A zones m m' (look t') := by
  cases i with
  | Init_space n => cases h; cases h'; exact ⟨rel, lay, fun _ _ _ h => h, rfl⟩
  | Init_addrof id ofs =>
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h'
    obtain ⟨b', hb, hx⟩ := Option.bind_eq_some_iff.mp hx
    simp only [LCC.Genv.store_init_data, hb, Option.bind_eq_bind, Option.bind_some] at h
    rw [look_put]
    exact rel.write (chunk := .Mint64) (v := .Vptr b' ofs) lay h ha ⟨x, hx, rfl⟩ from_
  | Init_int8 n =>
    rw [← Option.some.inj h', look_put]; exact rel.write (chunk := .Mint8unsigned) (v := .Vint n) lay h ha (.int n) from_
  | Init_int16 n =>
    rw [← Option.some.inj h', look_put]; exact rel.write (chunk := .Mint16unsigned) (v := .Vint n) lay h ha (.int n) from_
  | Init_int32 n =>
    rw [← Option.some.inj h', look_put]; exact rel.write (chunk := .Mint32) (v := .Vint n) lay h ha (.int n) from_
  | Init_int64 n =>
    rw [← Option.some.inj h', look_put]; exact rel.write (chunk := .Mint64) (v := .Vlong n) lay h ha (.long n) from_
  | Init_float32 n =>
    rw [← Option.some.inj h', look_put]; exact rel.write (chunk := .Mfloat32) (v := .Vsingle n) lay h ha (.ofSgl n) from_
  | Init_float64 n =>
    rw [← Option.some.inj h', look_put]; exact rel.write (chunk := .Mfloat64) (v := .Vfloat n) lay h ha (.ofDbl n) from_

theorem storeItems_ok {l : List InitData} (rel : MemRel A m (look t)) (lay : Layout A zones m) (ha : A b = some a) (from_ : 0 ≤ p)
    (h : LCC.Genv.store_init_data_list ge b m p l = some m') (h' : storeItems A ge t (a + BitVec.ofInt 64 p) l = some t') :
    Stored A zones m m' (look t') := by
  induction l generalizing m p t with
  | nil => cases h; cases h'; exact ⟨rel, lay, fun _ _ _ h => h, rfl⟩
  | cons i l ih =>
    obtain ⟨m₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨t₁, h₁', h'⟩ := Option.bind_eq_some_iff.mp h'
    have st := storeItem_ok rel lay ha from_ h₁ h₁'
    refine st.trans (ih st.rel st.layout (Int.add_nonneg from_ (init_data_size_pos i)) h ?_)
    rw [BitVec.ofInt_add, ← BitVec.add_assoc]
    exact h'

theorem storeZeros_ok {n : Nat} (rel : MemRel A m (look t)) (lay : Layout A zones m) (ha : A b = some a) (from_ : 0 ≤ p)
    (h : LCC.Genv.store_zeros m b p n = some m') :
    Stored A zones m m' (look (storeZeros t (a + BitVec.ofInt 64 p) n)) := by
  induction n generalizing m p t with
  | zero => cases h; exact ⟨rel, lay, fun _ _ _ h => h, rfl⟩
  | succ n ih =>
    have h : (Mem.store .Mint8unsigned m b p Vzero).bind (fun m' => LCC.Genv.store_zeros m' b (p + 1) n) = some m' := h
    obtain ⟨m₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    have st := rel.write lay h₁ ha (w := 0) (show Rep A (.Vint 0) 0 from rfl) from_
    rw [show size_chunk_nat .Mint8unsigned = 1 from rfl, ← look_clear] at st
    have := st.trans (ih st.rel st.layout (by omega) h)
    rwa [BitVec.ofInt_add, ← BitVec.add_assoc] at this

/-! ## Allocation -/

/-- What is allocated so far lies below the cursor. -/
structure Below (A : Place) (lo mid : Nat) (m : Mem) (code data : Nat) : Prop where
  inside : ∀ b o, Mem.perm m b o .Cur .Nonempty → ∃ a, A b = some a ∧
    ((o = 0 ∧ lo ≤ a.toNat ∧ a.toNat < code ∧ ¬ Mem.perm m b o .Cur .Readable) ∨
      (0 ≤ o ∧ mid ≤ a.toNat ∧ (a.toNat : Int) + o < data))
  apart : ∀ b b' o o' a a', b ≠ b' → Mem.perm m b o .Cur .Nonempty → Mem.perm m b' o' .Cur .Nonempty →
    A b = some a → A b' = some a' → (a.toNat : Int) + o ≠ a'.toNat + o'

/-- Code and constants. -/
def Reserved (lo mid : Nat) (x : Address) : Prop := lo ≤ x.toNat ∧ x.toNat < mid

theorem readable_nonempty (h : Mem.perm m b o .Cur .Readable) : Mem.perm m b o .Cur .Nonempty :=
  Mem.perm_implies _ _ _ _ _ _ h (by constructor)

/-- All rights everywhere. -/
def Zones.all : Zones := ⟨fun _ => True, fun _ => True, fun _ => True⟩

theorem Below.layout (h : Below A lo mid m code data) (pos : 0 < lo) (pos' : 0 < mid) (le : code ≤ mid) (small : mid < 2 ^ 64)
    (small' : data < 2 ^ 64) (text : ∀ x : Address, lo ≤ x.toNat → x.toNat < code → zones.readable x)
    (rights : ∀ b o a, Mem.perm m b o .Cur .Nonempty → A b = some a → a.toNat < code ∨
      zones.readable (a + BitVec.ofInt 64 o) ∧ zones.writable (a + BitVec.ofInt 64 o)) : Layout A zones m := by
  refine ⟨fun b o _ hp => ?_, fun b b' o o' a a' ne _ _ => h.apart b b' o o' a a' ne, fun b o a _ hp ha => ?_, fun b o a _ hp ha => ?_⟩
  · obtain ⟨a, ha, ⟨rfl, h₁, h₂, -⟩ | ⟨h₁, h₂, h₃⟩⟩ := h.inside b o hp
    · exact ⟨a, ha, by omega, by omega⟩
    · exact ⟨a, ha, by omega, by omega⟩
  · rcases rights b o a hp ha with old | own
    · obtain ⟨a', ha', ⟨rfl, h₁, -, -⟩ | ⟨h₁, h₂, -⟩⟩ := h.inside b o hp <;> cases ha.symm.trans ha'
      · rw [show a + BitVec.ofInt 64 0 = a from BitVec.add_zero a]
        exact text a h₁ old
      · omega
    · exact own.1
  · have hp' := Mem.perm_implies _ _ _ _ _ .Nonempty hp (by constructor)
    rcases rights b o a hp' ha with old | own
    · obtain ⟨a', ha', ⟨-, -, -, no⟩ | ⟨-, h₂, -⟩⟩ := h.inside b o hp' <;> cases ha.symm.trans ha'
      · exact absurd (Mem.perm_implies _ _ _ _ _ _ hp (by constructor)) no
      · omega
    · exact own.2

/-- The addresses of locations. -/
theorem Below.address (h : Below A lo mid m code data) (small : data < 2 ^ 64) {o : Int} (hp : Mem.perm m b o .Cur .Nonempty)
    (ha : A b = some a) : a.toNat < code ∨ mid ≤ (a + BitVec.ofInt 64 o).toNat ∧ (a + BitVec.ofInt 64 o).toNat < data := by
  obtain ⟨a', ha', h⟩ := h.inside b o hp
  cases ha.symm.trans ha'
  rcases h with ⟨-, -, h, -⟩ | ⟨h₁, h₂, h₃⟩
  · exact .inl h
  · have : (a + BitVec.ofInt 64 o).toNat = a.toNat + o.toNat := by
      rw [BitVec.toNat_add, BitVec.toNat_ofInt]; omega
    omega

theorem Below.sub (h : Below A lo mid m code data) (sub : ∀ b o p, Mem.perm m' b o .Cur p → Mem.perm m b o .Cur p) :
    Below A lo mid m' code data := by
  refine ⟨fun b o hp => ?_, fun b b' o o' a a' ne hp hp' => h.apart b b' o o' a a' ne (sub _ _ _ hp) (sub _ _ _ hp')⟩
  obtain ⟨a, ha, ⟨h₁, h₂, h₃, h₄⟩ | h⟩ := h.inside b o (sub _ _ _ hp)
  · exact ⟨a, ha, .inl ⟨h₁, h₂, h₃, fun hw => h₄ (sub _ _ _ hw)⟩⟩
  · exact ⟨a, ha, .inr h⟩

theorem apart_symm {P : Block → Int → Prop} (new : Block) (h : ∀ b b' o o' a a', b ≠ b' → b' ≠ new → P b o → P b' o' →
      A b = some a → A b' = some a' → (a.toNat : Int) + o ≠ a'.toNat + o') :
    ∀ b b' o o' a a', b ≠ b' → P b o → P b' o' → A b = some a → A b' = some a' → (a.toNat : Int) + o ≠ a'.toNat + o' := by
  intro b b' o o' a a' ne hp hp' ha ha'
  by_cases e : b' = new
  · exact Ne.symm (h b' b o' o a' a (Ne.symm ne) (fun e' => ne (e'.trans e.symm)) hp' hp ha' ha)
  · exact h b b' o o' a a' ne e hp hp' ha ha'

theorem Below.alloc {size : Int} {data' : Nat} (h : Below A lo mid m code data) (le : code ≤ mid) (le' : mid ≤ data)
    (ha : Mem.alloc m 0 size = (m', b)) {q : Address} (hb : A b = some q) (above : data ≤ q.toNat)
    (room : q.toNat + size.toNat ≤ data') : Below A lo mid m' code data' := by
  refine ⟨fun b' o hp => ?_, apart_symm b fun b₁ b₂ o o' a a' ne old hp hp' hA hA' => ?_⟩
  · have inv := Mem.perm_alloc_inv _ _ _ _ _ ha b' o _ _ hp
    split at inv
    · subst b'
      exact ⟨_, hb, .inr ⟨inv.1, by omega, by omega⟩⟩
    · rename_i ne
      obtain ⟨a, hA, ⟨h₁, h₂, h₃, h₄⟩ | ⟨h₁, h₂, h₃⟩⟩ := h.inside b' o inv
      · exact ⟨a, hA, .inl ⟨h₁, h₂, h₃, fun hw => h₄ (Mem.perm_alloc_4 _ _ _ _ _ ha b' o _ _ hw ne)⟩⟩
      · exact ⟨a, hA, .inr ⟨h₁, h₂, by omega⟩⟩
  · have hp' := Mem.perm_alloc_4 _ _ _ _ _ ha _ _ _ _ hp' old
    have inv := Mem.perm_alloc_inv _ _ _ _ _ ha b₁ o _ _ hp
    split at inv
    · subst b₁
      cases hb.symm.trans hA
      obtain ⟨a₂, hA₂, h⟩ := h.inside b₂ o' hp'
      cases hA'.symm.trans hA₂
      omega
    · exact h.apart _ _ _ _ _ _ ne inv hp' hA hA'

theorem Below.function {code' : Nat} (h : Below A lo mid m code data) (le : code < code') (le' : code' ≤ mid) (ge : lo ≤ code)
    (small : mid < 2 ^ 64) (ha : Mem.alloc m 0 1 = (m₁, b)) (hd : Mem.drop_perm m₁ b 0 1 .Nonempty = some m')
    (hb : A b = some (BitVec.ofNat 64 code)) : Below A lo mid m' code' data := by
  have eq : (BitVec.ofNat 64 code).toNat = code := by rw [BitVec.toNat_ofNat]; omega
  have back : ∀ b' o p, Mem.perm m' b' o .Cur p → b' = b ∧ o = 0 ∨ b' ≠ b ∧ Mem.perm m b' o .Cur p := by
    intro b' o p hp
    have inv := Mem.perm_alloc_inv _ _ _ _ _ ha b' o _ _ (Mem.perm_drop_4 _ _ _ _ _ _ hd _ _ _ _ hp)
    split at inv
    · exact .inl ⟨by assumption, by omega⟩
    · exact .inr ⟨by assumption, inv⟩
  refine ⟨fun b' o hp => ?_, apart_symm b fun b₁ b₂ o o' a a' ne old hp hp' hA hA' => ?_⟩
  · rcases back b' o _ hp with ⟨rfl, rfl⟩ | ⟨ne, hp⟩
    · refine ⟨_, hb, .inl ⟨rfl, by rw [eq]; exact ge, by rw [eq]; exact le, fun hw => ?_⟩⟩
      have := Mem.perm_drop_2 _ _ _ _ _ _ hd 0 _ _ (by omega) hw
      cases this
    · obtain ⟨a, hA, ⟨h₁, h₂, h₃, h₄⟩ | h⟩ := h.inside b' o hp
      · refine ⟨a, hA, .inl ⟨h₁, h₂, by omega, fun hw => ?_⟩⟩
        rcases back b' o _ hw with ⟨e, -⟩ | ⟨-, hw⟩
        · exact ne e
        · exact h₄ hw
      · exact ⟨a, hA, .inr h⟩
  · rcases back b₂ o' _ hp' with ⟨e, -⟩ | ⟨-, hp'⟩
    · exact absurd e old
    rcases back b₁ o _ hp with ⟨rfl, rfl⟩ | ⟨-, hp⟩
    · cases hb.symm.trans hA
      obtain ⟨a₂, hA₂, h⟩ := h.inside b₂ o' hp'
      cases hA'.symm.trans hA₂
      rw [eq]
      omega
    · exact h.apart _ _ _ _ _ _ ne hp hp' hA hA'

/-- New blocks have undefined contents, which any bytes represent. -/
theorem MemRel.alloc {low size : Int} (rel : MemRel A m mem) (ha : Mem.alloc m low size = (m', b)) : MemRel A m' mem := by
  intro b' o a from_ hA hp
  have inv := Mem.perm_alloc_inv _ _ _ _ _ ha b' o _ _ hp
  unfold cell
  rw [Mem.alloc_contents _ _ _ _ _ ha, ← Mem.alloc_result _ _ _ _ _ ha]
  split at inv
  · subst b'
    rw [PMap.gss, ZMap.gi]
    trivial
  · rename_i ne
    rw [PMap.gso _ _ _ _ ne]
    exact rel b' o a from_ hA inv

theorem MemRel.drop {hi : Int} {q : Permission} (rel : MemRel A m mem) (hd : Mem.drop_perm m b 0 hi q = some m') :
    MemRel A m' mem := by
  intro b' o a from_ hA hp
  unfold cell
  rw [Mem.drop_contents _ _ _ _ _ _ hd]
  exact rel b' o a from_ hA (Mem.perm_drop_4 _ _ _ _ _ _ hd _ _ _ _ hp)

/-! ## All definitions -/

theorem storeData_ok (pos : 0 < lo) (pos' : 0 < mid) (small : mid < 2 ^ 64) {l : List Def} {c : Cursor}
    (h : LCC.Genv.alloc_globals ge m l = some m') (h' : storeData A ge t c l = some t') (next : c.next = m.nextblock)
    (below : Below A lo mid m c.code c.data) (rel : MemRel A m (look t))
    (place : ∀ b a, Pos.lt b (c.addAll l).next → PTree.get b (c.addAll l).places = some a → A b = some a)
    (ge₁ : lo ≤ c.code) (ge₂ : mid ≤ c.data) (le : (c.addAll l).code ≤ mid) (le' : (c.addAll l).data < 2 ^ 64) :
    Below A lo mid m' (c.addAll l).code (c.addAll l).data ∧ MemRel A m' (look t') ∧ (c.addAll l).next = m'.nextblock := by
  induction l generalizing m t c with
  | nil => cases h; cases h'; exact ⟨below, rel, next⟩
  | cons d l ih =>
    obtain ⟨m₁, h₁, h₀⟩ := Option.bind_eq_some_iff.mp h
    clear h
    have unfolds : c.addAll (d :: l) = (c.add d).addAll l := rfl
    rw [unfolds] at place le le' ⊢
    obtain ⟨mono₁, mono₂, mono₃⟩ := (c.add d).addAll_le l
    rw [Cursor.add_next] at mono₃
    have lt : Pos.lt c.next ((c.add d).addAll l).next := Nat.lt_of_lt_of_le (Pos.lt_succ _) mono₃
    have here : ∀ a, PTree.get c.next (c.add d).places = some a → A c.next = some a := fun a ha =>
      place _ _ lt (by rw [Cursor.addAll_get l _ (by rw [Cursor.add_next]; exact Pos.lt_succ _)]; exact ha)
    obtain ⟨id, f | v⟩ := d
    · -- a function
      have code : c.code < (c.add (id, .Gfun f)).code := by simp only [Cursor.add, after]; omega
      simp only [LCC.Genv.alloc_global] at h₁
      generalize ha : Mem.alloc m 0 1 = r at h₁
      obtain ⟨m₂, b⟩ := r
      have hb : b = c.next := (Mem.alloc_result _ _ _ _ _ ha).trans next.symm
      subst hb
      have place' := here _ (PTree.gss _ _ _)
      refine ih h₀ h' ?_ ?_ ((rel.alloc ha).drop h₁) place (by omega) ge₂ le le'
      · rw [Cursor.add_next, Mem.nextblock_drop _ _ _ _ _ _ h₁, Mem.nextblock_alloc _ _ _ _ _ ha, next]
      · exact below.function code (Nat.le_trans mono₁ le) ge₁ small ha h₁ place'
    · -- a variable
      have data : c.here id + dataSize v ≤ (c.add (id, .Gvar v)).data := Nat.le_refl _
      have up : c.data ≤ c.here id := alignUp_le _ _
      obtain ⟨t₁, h₁', h'⟩ := Option.bind_eq_some_iff.mp h'
      simp only [LCC.Genv.alloc_global] at h₁
      generalize ha : Mem.alloc m 0 (init_data_list_size v.gvar_init) = r at h₁
      obtain ⟨m₂, b⟩ := r
      have hb : b = c.next := (Mem.alloc_result _ _ _ _ _ ha).trans next.symm
      subst hb
      have place' := here _ (PTree.gss _ _ _)
      obtain ⟨m₃, h₂, h₁⟩ := Option.bind_eq_some_iff.mp h₁
      obtain ⟨m₄, h₃, h₁⟩ := Option.bind_eq_some_iff.mp h₁
      have le₀ : c.code ≤ mid := Nat.le_trans mono₁ le
      have eq : (BitVec.ofNat 64 (c.here id)).toNat = c.here id := by rw [BitVec.toNat_ofNat]; omega
      have below' := below.alloc le₀ ge₂ ha place' (by rw [eq]; exact up) (by rw [eq]; exact data)
      have layout := below'.layout (zones := .all) pos pos' le₀ small (by omega) (fun _ _ _ => trivial) fun _ _ _ _ _ => .inr ⟨trivial, trivial⟩
      have size : ((dataSize v : Nat) : Int) = init_data_list_size v.gvar_init :=
        Int.toNat_of_nonneg (init_data_list_size_pos _)
      rw [← size] at h₂
      have zeros := storeZeros_ok (p := 0) (rel.alloc ha) layout place' (Int.le_refl _) h₂
      have items := storeItems_ok (p := 0) (t' := t₁) (by simpa using zeros.rel) zeros.layout place' (Int.le_refl _) h₃ (by simpa using h₁')
      have all := zeros.trans items
      refine ih h₀ h' ?_ ?_ (all.rel.drop h₁) place ge₁ (by omega) le le'
      · rw [Cursor.add_next, Mem.nextblock_drop _ _ _ _ _ _ h₁, all.next, Mem.nextblock_alloc _ _ _ _ _ ha, next]
      · exact below'.sub fun b o p hp => all.perm _ _ _ (Mem.perm_drop_4 _ _ _ _ _ _ h₁ _ _ _ _ hp)

end LCC.AArch64.Machine
