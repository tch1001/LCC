/- A copy of bytes in both memories. -/
import LCC.AArch64.Machine.CopyRun

namespace LCC.AArch64.Machine
open Asm

variable {A : Place} {zones : Zones} {m m' : Mem} {mem : Memory}

theorem getN_get (c : ZMap.t Memval) (n : Nat) (p : Int) (k : Nat) (h : k < (Mem.getN n p c).length) :
    (Mem.getN n p c)[k] = ZMap.get (p + k) c := by
  induction n generalizing p k with
  | zero => simp [Mem.getN] at h
  | succ n ih =>
    cases k with
    | zero => simp [Mem.getN]
    | succ k =>
      simp only [Mem.getN, List.getElem_cons_succ]
      rw [ih]
      congr 1
      omega

theorem Layout.congr (lay : Layout A zones m) (perm : ∀ b o p, Mem.perm m' b o .Cur p ↔ Mem.perm m b o .Cur p) :
    Layout A zones m' := by
  constructor
  · intro b o pos hp; exact lay.placed b o pos ((perm _ _ _).mp hp)
  · intro b b' o o' a a' ne pos pos' hp hp'; exact lay.apart b b' o o' a a' ne pos pos' ((perm _ _ _).mp hp) ((perm _ _ _).mp hp')
  · intro b o a pos hp; exact lay.readable b o a pos ((perm _ _ _).mp hp)
  · intro b o a pos hp; exact lay.writable b o a pos ((perm _ _ _).mp hp)

theorem offset_ofNat (a : Address) (o : Ptrofs) (k : Nat) :
    a + o + BitVec.ofNat 64 k = a + BitVec.ofInt 64 (POfs.unsigned o + k) := by
  rw [ofInt_add_ofNat, ofInt_unsigned, BitVec.add_assoc]

/-- Copying `sz` bytes on the machine is `loadbytes` followed by `storebytes`. -/
theorem MemRel.copy (rel : MemRel A m mem) (lay : Layout A zones m) {bs bd : Block} {os od : Ptrofs} {sz : Int} {bytes : List Memval}
    {s d : Address} (sep : bs ≠ bd ∨ POfs.unsigned os = POfs.unsigned od ∨ POfs.unsigned os + sz ≤ POfs.unsigned od ∨
      POfs.unsigned od + sz ≤ POfs.unsigned os)
    (hl : Mem.loadbytes m bs (POfs.unsigned os) sz = some bytes) (hs : Mem.storebytes m bd (POfs.unsigned od) bytes = some m')
    (hsrc : A bs = some s) (hdst : A bd = some d) :
    Ranges zones (s + os) (d + od) sz.toNat ∧ MemRel A m' (copied mem (s + os) (d + od) sz.toNat) ∧ Layout A zones m' := by
  have acc := Mem.storebytes_access _ _ _ _ _ hs
  have contents := Mem.storebytes_mem_contents _ _ _ _ _ hs
  have write := Mem.storebytes_range_perm _ _ _ _ _ hs
  have read := Mem.loadbytes_range_perm _ _ _ _ _ hl
  have len := Mem.loadbytes_length _ _ _ _ _ hl
  have perm : ∀ b o p, Mem.perm m' b o .Cur p ↔ Mem.perm m b o .Cur p := by
    intro b o p; unfold Mem.perm; rw [acc]
  have reads : ∀ k < sz.toNat, Mem.perm m bs (POfs.unsigned os + k) .Cur .Readable := fun k hk => read _ (by omega)
  have writes : ∀ k < sz.toNat, Mem.perm m bd (POfs.unsigned od + k) .Cur .Writable := fun k hk => write _ (by omega)
  have some_read : ∀ {b o}, Mem.perm m b o .Cur .Readable → Mem.perm m b o .Cur .Nonempty :=
    fun h => Mem.perm_implies _ _ _ _ _ _ h (by constructor)
  have some_write : ∀ {b o}, Mem.perm m b o .Cur .Writable → Mem.perm m b o .Cur .Nonempty :=
    fun h => Mem.perm_implies _ _ _ _ _ _ h (by constructor)
  have value : ∀ k (h : k < bytes.length), bytes[k] = cell m bs (POfs.unsigned os + k) := by
    intro k h
    have : bytes = Mem.getN sz.toNat (POfs.unsigned os) (PMap.get bs m.mem_contents) := by
      unfold Mem.loadbytes at hl
      split at hl
      · exact (Option.some.inj hl).symm
      · contradiction
    subst this
    exact getN_get _ _ _ _ _
  have from_ : ∀ (o : Ptrofs) (k : Nat), 0 ≤ POfs.unsigned o + k := fun _ _ =>
    Int.add_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  have small : sz.toNat < 2 ^ 64 := by
    by_cases hz : sz.toNat = 0
    · omega
    · have : 0 ≤ POfs.unsigned os := Int.natCast_nonneg _
      obtain ⟨a, -, h₁, h₃⟩ := lay.placed _ _ (by omega) (some_read (reads (sz.toNat - 1) (by omega)))
      omega
  refine ⟨⟨?_, small, ?_, ?_⟩, ?_, lay.congr perm⟩
  · by_cases same : bs = bd ∧ POfs.unsigned os = POfs.unsigned od
    · obtain ⟨rfl, e⟩ := same
      cases hsrc.symm.trans hdst
      left
      rw [← ofInt_unsigned os, ← ofInt_unsigned od, e]
    · right
      intro i hi j hj e
      rw [offset_ofNat, offset_ofNat] at e
      obtain ⟨h₁, h₂⟩ := lay.same hsrc hdst (from_ _ _) (from_ _ _) (some_read (reads i hi)) (some_write (writes j hj)) e
      rcases sep with sep | sep | sep | sep
      · exact sep h₁
      · exact same ⟨h₁, sep⟩
      · omega
      · omega
  · intro i hi
    rw [offset_ofNat]
    exact lay.readable _ _ _ (from_ _ _) (Mem.perm_implies _ _ _ _ _ _ (reads i hi) (by constructor)) hsrc
  · intro i hi
    rw [offset_ofNat]
    exact lay.writable _ _ _ (from_ _ _) (writes i hi) hdst
  · intro b o a pos ha hp
    rw [perm] at hp
    unfold cell
    rw [contents]
    by_cases inside : b = bd ∧ POfs.unsigned od ≤ o ∧ o < POfs.unsigned od + sz.toNat
    · obtain ⟨rfl, lo, hi⟩ := inside
      obtain ⟨k, rfl⟩ : ∃ k : Nat, o = POfs.unsigned od + k := ⟨(o - POfs.unsigned od).toNat, by omega⟩
      cases ha.symm.trans hdst
      have hk : k < sz.toNat := by omega
      rw [PMap.gss, setN_get _ _ _ _ (by omega), ← offset_ofNat, copied_get small hk, value, offset_ofNat]
      exact rel _ _ _ (from_ _ _) hsrc (reads k hk)
    · rw [copied_other]
      · by_cases hb : b = bd
        · subst hb
          have : ¬ (POfs.unsigned od ≤ o ∧ o < POfs.unsigned od + sz.toNat) := fun h => inside ⟨rfl, h⟩
          rw [PMap.gss, Mem.setN_outside _ _ _ _ (by omega)]
          exact rel _ _ _ pos ha hp
        · rw [PMap.gso _ _ _ _ hb]
          exact rel _ _ _ pos ha hp
      · intro i hi e
        rw [offset_ofNat] at e
        obtain ⟨h₁, h₂⟩ := lay.same ha hdst pos (from_ _ _) (some_read hp) (some_write (writes i hi)) e
        exact inside ⟨h₁, by omega, by omega⟩

end LCC.AArch64.Machine
