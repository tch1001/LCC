/-
  Flat memory that holds a CompCert memory.

  A byte of a stored value is only known when all of the value is loaded
  again with a suitable chunk, so `RepByte` relates a fragment to a byte of
  some register contents that stands for the value.
-/
import LCC.AArch64.Machine.Rights
import LCC.AArch64.Machine.Values
import LCC.Common.Memory

namespace LCC.AArch64.Machine
open Asm

/-- Byte `k` of a register, counted from the low end. -/
def byte (k : Nat) (w : BitVec 64) : BitVec 8 := (w >>> (8 * k)).setWidth 8

/-- A byte of memory that stands for a memory cell. Fragments are numbered
    from the high end of the value. -/
def RepByte (A : Place) : Memval → BitVec 8 → Prop
  | .Undef, _ => True
  | .Byte n, b => b = n
  | .Fragment v q i, b => ∃ w, Rep A v w ∧ b = byte (size_quantity_nat q - 1 - i) w

/-- Successive bytes stand for successive cells. -/
def Bytes (A : Place) : List Memval → Memory → Address → Prop
  | [], _, _ => True
  | v :: l, m, a => RepByte A v (m a) ∧ Bytes A l m (a + 1)

/-- The cell at an offset of a block. -/
def cell (m : Mem) (b : Block) (o : Int) : Memval := ZMap.get o (PMap.get b m.mem_contents)

/-- Addresses of the memory of a program. No pointer reaches a location with a
    negative offset. Only the header of a block of `malloc` has such locations,
    and nothing is said about it. -/
structure Layout (A : Place) (zones : Zones) (m : Mem) : Prop where
  /-- Accessible locations have addresses; so has the end of an object, also
      if only the header is left of it. -/
  placed : ∀ b o, -1 ≤ o → Mem.perm m b o .Cur .Nonempty →
    ∃ a, A b = some a ∧ 0 < a.toNat ∧ a.toNat + o + 1 < 2 ^ 64
  apart : ∀ b b' o o' a a', b ≠ b' → 0 ≤ o → 0 ≤ o' → Mem.perm m b o .Cur .Nonempty → Mem.perm m b' o' .Cur .Nonempty →
    A b = some a → A b' = some a' → (a.toNat : Int) + o ≠ a'.toNat + o'
  /-- The process may read every location, and it may write where the program
      may. -/
  readable : ∀ b o a, 0 ≤ o → Mem.perm m b o .Cur .Nonempty → A b = some a → zones.readable (a + BitVec.ofInt 64 o)
  writable : ∀ b o a, 0 ≤ o → Mem.perm m b o .Cur .Writable → A b = some a → zones.writable (a + BitVec.ofInt 64 o)

def MemRel (A : Place) (m : Mem) (mem : Memory) : Prop :=
  ∀ b o a, 0 ≤ o → A b = some a → Mem.perm m b o .Cur .Readable → RepByte A (cell m b o) (mem (a + BitVec.ofInt 64 o))

variable {A : Place} {zones : Zones} {m m' : Mem} {mem : Memory} {v : Val} {w : BitVec 64}

theorem RepByte.mono {A' : Place} (sub : ∀ b a, A b = some a → A' b = some a) {c : Memval} {b : BitVec 8}
    (h : RepByte A c b) : RepByte A' c b := by
  cases c <;> first | exact h | skip
  obtain ⟨w, hw, rfl⟩ := h
  exact ⟨w, hw.mono sub, rfl⟩

/-! ## Reading bytes -/

theorem byte_getLsbD (k i : Nat) (w : BitVec 64) : (byte k w).getLsbD i = (decide (i < 8) && w.getLsbD (8 * k + i)) := by
  simp [byte, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]

theorem readBytes_testBit (mem : Memory) (a : Address) (n i : Nat) :
    (readBytes mem a n).testBit i = (decide (i < 8 * n) && (mem (a + BitVec.ofNat 64 (i / 8))).getLsbD (i % 8)) := by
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
      rw [ih, show (i - 8) % 8 = i % 8 by omega, show a + 1 + BitVec.ofNat 64 ((i - 8) / 8) = a + BitVec.ofNat 64 (i / 8) by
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

theorem Bytes.get {l : List Memval} {a : Address} (h : Bytes A l mem a) (k : Nat) (lt : k < l.length) :
    RepByte A l[k] (mem (a + BitVec.ofNat 64 k)) := by
  induction l generalizing a k with
  | nil => simp at lt
  | cons v l ih =>
    cases k with
    | zero => simpa using h.1
    | succ k =>
      have := ih h.2 k (by simpa using lt)
      rw [show a + BitVec.ofNat 64 (k + 1) = a + 1 + BitVec.ofNat 64 k by
        rw [show k + 1 = 1 + k by omega, BitVec.ofNat_add, BitVec.add_assoc]; rfl]
      exact this

/-- Integer bytes are read as an integer. -/
theorem Bytes.integer {l : List Memval} {bl : List Byte} {a : Address} (h : Bytes A l mem a)
    (hb : proj_bytes l = some bl) : int_of_bytes bl = readBytes mem a l.length := by
  induction l generalizing bl a with
  | nil => cases hb; rfl
  | cons c l ih =>
    cases c <;> simp only [proj_bytes] at hb <;> try contradiction
    rename_i b
    cases hl : proj_bytes l <;> simp only [hl] at hb <;> cases hb
    obtain ⟨h₁, h₂⟩ := h
    change mem a = b at h₁
    simp only [int_of_bytes, ih h₂ hl, List.length_cons, readBytes, h₁]
    omega

theorem inj_value_rec_get (n : Nat) (v : Val) (q : Quantity) (k : Nat) (h : k < (inj_value_rec n v q).length) :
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

/-- The bytes of a value that was stored whole. -/
theorem Bytes.fragments {q : Quantity} {a : Address} (h : Bytes A (inj_value q v) mem a) (k : Nat)
    (lt : k < size_quantity_nat q) : ∃ w, Rep A v w ∧ mem (a + BitVec.ofNat 64 k) = byte k w := by
  have hl : k < (inj_value q v).length := by rw [length_inj_value]; exact lt
  have := h.get k hl
  unfold inj_value at this
  rw [inj_value_rec_get] at this
  obtain ⟨w, hw, e⟩ := this
  exact ⟨w, hw, by rw [e]; congr 1; omega⟩

/-- All eight bytes of a register. -/
theorem read_word {a : Address} {c : BitVec 64} (h : ∀ k < 8, mem (a + BitVec.ofNat 64 k) = byte k c) :
    BitVec.ofNat 64 (readBytes mem a 8) = c := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_ofNat, readBytes_testBit, h _ (by omega), byte_getLsbD,
    show 8 * (i / 8) + i % 8 = i by omega]
  simp [hi, show i % 8 < 8 by omega]

/-- The low four bytes of a register, read alone or with others. -/
theorem read_low {a : Address} {n : Nat} {c : BitVec 32} (hn : 4 ≤ n)
    (h : ∀ k < 4, ∃ w : BitVec 64, w.setWidth 32 = c ∧ mem (a + BitVec.ofNat 64 k) = byte k w) :
    (BitVec.ofNat 64 (readBytes mem a n)).setWidth 32 = c := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  obtain ⟨w, hw, e⟩ := h (i / 8) (by omega)
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_ofNat, readBytes_testBit, e, byte_getLsbD,
    show 8 * (i / 8) + i % 8 = i by omega, ← hw, BitVec.getLsbD_setWidth]
  simp [hi, show i % 8 < 8 by omega, show i < 64 by omega, show i < 8 * n by omega]

/-- Reading a whole value back. -/
theorem Bytes.whole {q : Quantity} {a : Address} (h : Bytes A (inj_value q v) mem a) :
    match q with
    | .Q64 => Rep A v (BitVec.ofNat 64 (readBytes mem a 8))
    | .Q32 => ∀ n ≥ 4, (∀ i, v = .Vint i → Rep A v (BitVec.ofNat 64 (readBytes mem a n))) ∧
        ∀ f, v = .Vsingle f → Rep A v (BitVec.ofNat 64 (readBytes mem a n)) := by
  have narrow : ∀ c : BitVec 32, (∀ w, Rep A v w → w.setWidth 32 = c) → ∀ n ≥ 4,
      (BitVec.ofNat 64 (readBytes mem a n)).setWidth 32 = c := by
    intro c hc n hn
    refine read_low hn fun k hk => ?_
    obtain ⟨w, hw, e⟩ := h.fragments k (by cases q <;> simp only [size_quantity_nat] <;> omega)
    exact ⟨w, hc w hw, e⟩
  cases q with
  | Q32 =>
    intro n hn
    constructor
    · rintro i rfl
      exact narrow i (fun _ h => h) n hn
    · rintro f rfl
      exact narrow _ (fun _ h => h) n hn
  | Q64 =>
    have wide : ∀ c : BitVec 64, (∀ w, Rep A v w → w = c) → BitVec.ofNat 64 (readBytes mem a 8) = c := by
      intro c hc
      refine read_word fun k hk => ?_
      obtain ⟨w, hw, e⟩ := h.fragments k hk
      rw [e, hc w hw]
    cases v with
    | Vundef => trivial
    | Vint i => exact narrow i (fun _ h => h) 8 (by omega)
    | Vsingle f => exact narrow _ (fun _ h => h) 8 (by omega)
    | Vlong i => exact wide i fun _ h => h
    | Vfloat f => exact wide _ fun _ h => h
    | Vptr b o =>
      obtain ⟨w, ⟨c, hc, rfl⟩, -⟩ := h.fragments 0 (by decide)
      refine ⟨c, hc, wide _ ?_⟩
      rintro _ ⟨c', hc', rfl⟩
      cases hc.symm.trans hc'
      rfl

end LCC.AArch64.Machine
