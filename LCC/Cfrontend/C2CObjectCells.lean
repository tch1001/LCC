/-
  Memory contents as cells, one for each byte, without a memory state.
  Footprints are sets of bytes. This is the state in which expressions
  with side effects on arbitrary objects are described without an order.
-/
import LCC.Cparser.ObjectCall
import LCC.Cfrontend.C2CTrace
import LCC.Cfrontend.Csem
import LCC.Cfrontend.C2CObjectCalm

namespace LCC.Cfrontend.C2CProof.Objects
open Ctypes

abbrev Cells := Block → Int → Memval

abbrev Foot := Block → Int → Prop

/-- The contents of a memory. -/
def contents (m : Mem) : Cells := fun b o => ZMap.get o (PMap.get b m.mem_contents)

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

/-- Replace the bytes from `o` on. -/
def put (σ : Cells) (b : Block) (o : Int) (vs : List Memval) : Cells := fun c i =>
  if c = b ∧ o ≤ i ∧ i < o + vs.length then vs.getD (i - o).toNat .Undef else σ c i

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

theorem contents_put {b : Block} {o : Int} {vs : List Memval} {m m' : Mem}
    (h : m'.mem_contents = PMap.set b (Mem.setN vs o (PMap.get b m.mem_contents)) m.mem_contents) :
    contents m' = put (contents m) b o vs := by
  funext c i
  simp only [contents, put, h, PMap.gsspec]
  by_cases hc : c = b
  · subst hc; simp only [if_true, get_setN, true_and]
  · simp [hc]

theorem store_contents {c : MemoryChunk} {m m' : Mem} {b : Block} {o : Int} {v : Val}
    (h : Mem.store c m b o v = some m') : contents m' = put (contents m) b o (encode_val c v) := by
  unfold Mem.store at h
  split at h
  · cases h; exact contents_put rfl
  · contradiction

theorem storebytes_contents {m m' : Mem} {b : Block} {o : Int} {vs : List Memval}
    (h : Mem.storebytes m b o vs = some m') : contents m' = put (contents m) b o vs := by
  unfold Mem.storebytes at h
  split at h
  · cases h; exact contents_put rfl
  · contradiction

/-! ## Access to an object -/

/-- What stays fixed during a full expression. The typed memory at the
    start gives the blocks and permissions. `find` gives the blocks of
    names and `call` the effects of functions with their events. -/
structure Site where
  base : Mem
  env : composite_env
  find : Ident → Ctypes.type → Block → Prop
  call : Block → Ctypes.type → List Val → Cells → Val → Cells → Foot → Foot → Trace → Prop

/-- The value of an object of type `ty`, and the bytes read. -/
inductive Fetch (m : Mem) (ty : Ctypes.type) (σ : Cells) (b : Block) (o : Ptrofs) : Val → Foot → Prop
  | value (chunk) : access_mode ty = .By_value chunk →
      POfs.unsigned o + size_chunk chunk ≤ I64.modulus →
      Mem.valid_access m chunk b (POfs.unsigned o) .Readable →
      Fetch m ty σ b o (decode_val chunk (bytes (size_chunk_nat chunk) (POfs.unsigned o) (σ b)))
        (range b (POfs.unsigned o) (size_chunk chunk))
  | reference : access_mode ty = .By_reference → Fetch m ty σ b o (.Vptr b o) no
  | copy : access_mode ty = .By_copy → Fetch m ty σ b o (.Vptr b o) no

/-- The value `v` is stored in an object of type `ty`. For structures it
    is the address of the source. -/
inductive Store (m : Mem) (ce : composite_env) (ty : Ctypes.type) (σ : Cells) (b : Block) (o : Ptrofs) :
    Val → Cells → Foot → Foot → Prop
  | value (chunk v) : access_mode ty = .By_value chunk →
      POfs.unsigned o + size_chunk chunk ≤ I64.modulus →
      Mem.valid_access m chunk b (POfs.unsigned o) .Writable →
      Store m ce ty σ b o v (put σ b (POfs.unsigned o) (encode_val chunk v))
        (range b (POfs.unsigned o) (size_chunk chunk)) (range b (POfs.unsigned o) (size_chunk chunk))
  | copy (c q) : access_mode ty = .By_copy →
      alignof_blockcopy ce ty ∣ POfs.unsigned q → alignof_blockcopy ce ty ∣ POfs.unsigned o →
      (c ≠ b ∨ POfs.unsigned q = POfs.unsigned o ∨
        POfs.unsigned q + sizeof ce ty ≤ POfs.unsigned o ∨
        POfs.unsigned o + sizeof ce ty ≤ POfs.unsigned q) →
      Mem.range_perm m c (POfs.unsigned q) (POfs.unsigned q + sizeof ce ty) .Cur .Readable →
      Mem.range_perm m b (POfs.unsigned o) (POfs.unsigned o + sizeof ce ty) .Cur .Writable →
      Store m ce ty σ b o (.Vptr c q)
        (put σ b (POfs.unsigned o) (bytes (sizeof ce ty).toNat (POfs.unsigned q) (σ c)))
        (join (range c (POfs.unsigned q) (sizeof ce ty)) (range b (POfs.unsigned o) (sizeof ce ty)))
        (range b (POfs.unsigned o) (sizeof ce ty))

variable {m : Mem} {ce : composite_env} {ty : Ctypes.type} {σ σ' τ : Cells} {b : Block} {o : Ptrofs}
  {v : Val} {X W : Foot}

/-- The qualifier does not matter for an access. -/
theorem Fetch.still (h : Fetch m (calm ty) σ b o v X) : Fetch m ty σ b o v X := by
  cases h with
  | value chunk h₁ h₂ h₃ => exact .value chunk (by rwa [calm_mode] at h₁) h₂ h₃
  | reference h => exact .reference (by rwa [calm_mode] at h)
  | copy h => exact .copy (by rwa [calm_mode] at h)

theorem Store.still (h : Store m ce (calm ty) σ b o v σ' X W) : Store m ce ty σ b o v σ' X W := by
  cases h with
  | value chunk _ h₁ h₂ h₃ => exact .value chunk v (by rwa [calm_mode] at h₁) h₂ h₃
  | copy c q h₁ h₂ h₃ h₄ h₅ h₆ =>
    rw [calm_mode] at h₁
    simp only [calm_blockcopy, calm_sizeof] at h₂ h₃ h₄ h₅ h₆ ⊢
    exact .copy c q h₁ h₂ h₃ h₄ h₅ h₆

theorem Fetch.cong (h : Fetch m ty σ b o v X) (ht : ∀ c i, X c i → τ c i = σ c i) :
    Fetch m ty τ b o v X := by
  cases h with
  | value chunk h₁ h₃ h₄ =>
    rw [bytes_congr (c := σ b) (d := τ b)]
    · exact .value chunk h₁ h₃ h₄
    · exact fun i h₁ h₂ => (ht b i ⟨rfl, h₁, by rwa [size_chunk_conv]⟩).symm
  | reference h => exact .reference h
  | copy h => exact .copy h

theorem Store.sub (h : Store m ce ty σ b o v σ' X W) : ∀ c i, W c i → X c i := by
  cases h with
  | value => exact fun _ _ h => h
  | copy => exact fun _ _ h => .inr h

theorem Store.frame (h : Store m ce ty σ b o v σ' X W) : ∀ c i, ¬ W c i → σ' c i = σ c i := by
  cases h with
  | value chunk =>
    intro c i hn
    simp only [put, encode_val_length]
    rw [if_neg (by rw [← size_chunk_conv]; exact hn)]
  | copy c q _ _ _ _ _ _ =>
    intro c i hn
    simp only [put, bytes_length]
    have := sizeof_pos ce ty
    rw [if_neg (by rw [Int.toNat_of_nonneg this]; exact hn)]

/-- Only objects of the start are written. -/
theorem Store.old (h : Store m ce ty σ b o v σ' X W) : ∀ c i, W c i → Mem.valid_block m c := by
  cases h with
  | value chunk _ _ _ ha =>
    rintro c i ⟨rfl, h₁, h₂⟩
    exact Mem.perm_valid_block _ _ _ _ _ (ha.1 i ⟨h₁, h₂⟩)
  | copy c q _ _ _ _ _ hw =>
    rintro c i ⟨rfl, h₁, h₂⟩
    exact Mem.perm_valid_block _ _ _ _ _ (hw i ⟨h₁, h₂⟩)

theorem Store.cong (h : Store m ce ty σ b o v σ' X W) (ht : ∀ c i, X c i → τ c i = σ c i) :
    Store m ce ty τ b o v (merge W σ' τ) X W := by
  cases h with
  | value chunk _ h₁ h₃ h₄ =>
    have he : merge (range b (POfs.unsigned o) (size_chunk chunk))
        (put σ b (POfs.unsigned o) (encode_val chunk v)) τ =
          put τ b (POfs.unsigned o) (encode_val chunk v) := by
      funext c i
      simp only [merge, put, encode_val_length, ← size_chunk_conv]
      split <;> rfl
    rw [he]
    exact .value chunk v h₁ h₃ h₄
  | copy c q h₁ h₂ h₃ h₄ h₅ h₆ =>
    have hp := sizeof_pos ce ty
    have hs : bytes (sizeof ce ty).toNat (POfs.unsigned q) (σ c) =
        bytes (sizeof ce ty).toNat (POfs.unsigned q) (τ c) :=
      bytes_congr fun i h₁ h₂ => (ht c i (.inl ⟨rfl, h₁, by omega⟩)).symm
    have he : merge (range b (POfs.unsigned o) (sizeof ce ty))
        (put σ b (POfs.unsigned o) (bytes (sizeof ce ty).toNat (POfs.unsigned q) (σ c))) τ =
          put τ b (POfs.unsigned o) (bytes (sizeof ce ty).toNat (POfs.unsigned q) (τ c)) := by
      rw [hs]
      funext d i
      simp only [merge, put, bytes_length, Int.toNat_of_nonneg hp]
      split <;> rfl
    rw [he]
    exact .copy c q h₁ h₂ h₃ h₄ h₅ h₆

end LCC.Cfrontend.C2CProof.Objects
