/-
  Translation validation for ELF64 little-endian AMD64 artifacts.

  Field offsets are from the ELF64 Ehdr, Shdr, Sym and Phdr layouts.
  No shelling out to a disassembler or relying on the producer's exit status.
  Addresses are link-time virtual addresses, before any PIE load bias.
-/
import Std

namespace LCC.Binary

abbrev Bytes := List Nat

/-- Zero outside the file. All public field predicates require their records
    to fit in the file, including the string terminator and symbol extent. -/
def byte (b : ByteArray) (off : Nat) : Nat :=
  if h : off < b.size then b[off].toNat else 0

def word (b : ByteArray) (off : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => byte b off + 256 * word b (off+1) n

def slice (b : ByteArray) (off len : Nat) : Bytes :=
  (List.range len).map fun i => byte b (off+i)

@[simp] theorem slice_length (b : ByteArray) (off len : Nat) :
    (slice b off len).length = len := by simp [slice]

theorem slice_add (b : ByteArray) (off m n : Nat) :
    slice b off (m+n) = slice b off m ++ slice b (off+m) n := by
  simp [slice, List.range_add, List.map_map, Function.comp_def, Nat.add_assoc]

/-- Bridge a list comparison to a fact about the actual file array. -/
theorem slice_get {b : ByteArray} {off n : Nat} {xs : Bytes}
    (fit : off + n ≤ b.size) (eq : slice b off n = xs)
    (i : Nat) (hi : i < xs.length) :
    ∃ h : off+i < b.size, b[off+i].toNat = xs[i] := by
  subst xs
  have h : off + i < b.size := by simp only [slice_length] at hi; omega
  exact ⟨h, by simp [slice, byte, h]⟩

namespace Elf

def shnum (b : ByteArray) := word b 60 2
def phnum (b : ByteArray) := word b 56 2

/-- The ordinary (non-extended) section/program-header numbering profile.
    False denotes an ET_REL object, true an ET_EXEC or PIE-shaped ET_DYN file. -/
abbrev Header (b : ByteArray) (linked : Bool) : Prop :=
  64 ≤ b.size ∧ slice b 0 7 = [127, 69, 76, 70, 2, 1, 1] ∧
  (byte b 7 = 0 ∨ byte b 7 = 3) ∧ byte b 8 = 0 ∧
  word b 18 2 = 62 ∧ word b 20 4 = 1 ∧ word b 48 4 = 0 ∧
  word b 52 2 = 64 ∧ word b 58 2 = 64 ∧
  0 < shnum b ∧ shnum b < 0xff00 ∧
  64 ≤ word b 40 8 ∧ word b 40 8 + 64 * shnum b ≤ b.size ∧
  (if linked then
     (word b 16 2 = 2 ∨ word b 16 2 = 3) ∧
     word b 54 2 = 56 ∧ 0 < phnum b ∧ phnum b < 0xffff ∧
     64 ≤ word b 32 8 ∧ word b 32 8 + 56 * phnum b ≤ b.size
   else word b 16 2 = 1 ∧ phnum b = 0)

structure Section where
  kind : Nat
  flags : Nat
  addr : Nat
  off : Nat
  size : Nat
  link : Nat
  info : Nat
  stride : Nat
deriving Repr, DecidableEq

def sh (b : ByteArray) (i : Nat) : Section :=
  let p := word b 40 8 + 64*i
  ⟨word b (p+4) 4, word b (p+8) 8, word b (p+16) 8,
   word b (p+24) 8, word b (p+32) 8, word b (p+40) 4,
   word b (p+44) 4, word b (p+56) 8⟩

abbrev InFile (b : ByteArray) (i : Nat) : Prop :=
  0 < i ∧ i < shnum b ∧ (sh b i).off + (sh b i).size ≤ b.size

abbrev Table (b : ByteArray) (i : Nat) : Prop :=
  let t := sh b i
  InFile b i ∧ t.kind = 2 ∧ t.stride = 24 ∧ t.size % 24 = 0 ∧
  InFile b t.link ∧ (sh b t.link).kind = 3

/-- A symbol, carrying its table and slot to identify relocation targets. -/
structure Symbol where
  table : Nat
  index : Nat
  nameOff : Nat
  info : Nat
  visibility : Nat
  sec : Nat
  addr : Nat
  size : Nat
deriving Repr, DecidableEq

def sym (b : ByteArray) (t i : Nat) : Symbol :=
  let p := (sh b t).off + 24*i
  ⟨t, i, word b p 4, byte b (p+4), byte b (p+5), word b (p+6) 2,
   word b (p+8) 8, word b (p+16) 8⟩

def Symbol.off (s : Symbol) (b : ByteArray) : Nat :=
  let c := sh b s.sec
  c.off + (s.addr - c.addr)

def Symbol.bytes (s : Symbol) (b : ByteArray) : Bytes :=
  slice b (s.off b) s.size

def spelling (n : String) : Bytes := n.toUTF8.toList.map UInt8.toNat

abbrev Named (b : ByteArray) (s : Symbol) (n : String) : Prop :=
  let t := sh b (sh b s.table).link
  s.nameOff + (spelling n).length + 1 ≤ t.size ∧
  slice b (t.off + s.nameOff) ((spelling n).length + 1) = spelling n ++ [0]

/-- An ordinary local or global STT_FUNC with default visibility, entirely
    contained in a file-backed SHF_ALLOC | SHF_EXECINSTR PROGBITS section. -/
abbrev Function (b : ByteArray) (linked isPublic : Bool) (s : Symbol) : Prop :=
  let c := sh b s.sec
  0 < s.index ∧ s.info = (if isPublic then 18 else 2) ∧ s.visibility = 0 ∧
  InFile b s.sec ∧ c.kind = 1 ∧ c.flags = 6 ∧
  (linked = true ∨ c.addr = 0) ∧ c.addr ≤ s.addr ∧ 0 < s.size ∧
  s.addr + s.size ≤ c.addr + c.size ∧ c.addr + c.size ≤ 2^64 ∧
  s.off b + s.size ≤ b.size

/-- Raw, unique SYMTAB and symbol-name witnesses. No reliance on the search
    order, pretty-printed names, stripped-file heuristics, or section names. -/
def Record (b : ByteArray) (P : Symbol → Prop) (n : String) (s : Symbol) : Prop :=
  spelling n ≠ [] ∧ 0 ∉ spelling n ∧ Table b s.table ∧
  (∀ t < shnum b, (sh b t).kind = 2 → t = s.table) ∧
  s.index < (sh b s.table).size / 24 ∧ s = sym b s.table s.index ∧ Named b s n ∧
  (∀ i < (sh b s.table).size / 24, Named b (sym b s.table i) n → i = s.index) ∧
  P s

abbrev SymbolAt (b : ByteArray) (linked isPublic : Bool) :=
  Record b (Function b linked isPublic)

theorem Record.unique {b : ByteArray} {P : Symbol → Prop} {n : String} {s s' : Symbol}
    (h : Record b P n s) (h' : Record b P n s') : s = s' := by
  obtain ⟨_, _, _, ht, _, he, _, hi, _⟩ := h
  obtain ⟨_, _, ht', _, hi', he', hn', _, _⟩ := h'
  have te := ht _ ht'.1.2.1 ht'.2.1
  rw [te] at hi' he'
  have ie := hi _ hi' (he' ▸ hn')
  rw [ie] at he'
  exact he.trans he'.symm

theorem SymbolAt.unique {b : ByteArray} {l p : Bool} {n : String} {s s' : Symbol}
    (h : SymbolAt b l p n s) (h' : SymbolAt b l p n s') : s = s' :=
  Record.unique h h'

/-- Check an untrusted candidate index by singleton filtering, rejecting
    ambiguity even if one of several matches looks usable. -/
def sole (limit : Nat) (p : Nat → Bool) : Option Nat :=
  match (List.range limit).filter p with
  | [i] => some i
  | _ => none

theorem sole_sound {m i : Nat} {p : Nat → Bool} (h : sole m p = some i) :
    i < m ∧ p i = true ∧ ∀ j < m, p j = true → j = i := by
  unfold sole at h
  split at h
  next j he =>
    cases h
    have hi : i ∈ (List.range m).filter p := by simp [he]
    have hmem := List.mem_filter.mp hi
    refine ⟨List.mem_range.mp hmem.1, hmem.2, ?_⟩
    intro k hk hp
    have h₁ := List.mem_filter.mpr ⟨List.mem_range.mpr hk, hp⟩
    simpa [he] using h₁
  next => contradiction

def lookupWith (b : ByteArray) (P : Symbol → Prop) [DecidablePred P] (n : String) : Option Symbol := do
  if ¬(spelling n ≠ [] ∧ 0 ∉ spelling n) then none else do
  let t ← sole (shnum b) fun t => decide ((sh b t).kind = 2)
  if ¬Table b t then none else do
  let i ← sole ((sh b t).size / 24) fun i => decide (Named b (sym b t i) n)
  if P (sym b t i) then some (sym b t i) else none

theorem lookupWith_sound {b : ByteArray} {P : Symbol → Prop} [DecidablePred P] {n : String} {s : Symbol}
    (h : lookupWith b P n = some s) : Record b P n s := by
  unfold lookupWith at h
  split at h
  · contradiction
  rename_i hnz
  obtain ⟨hn,hz⟩ := Decidable.not_not.mp hnz
  obtain ⟨t,ht,h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · contradiction
  rename_i ht₀
  have htab := Decidable.not_not.mp ht₀
  obtain ⟨i,hi,h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · rename_i hf
    cases h
    have hspec : Record b P n (sym b t i) := by
      obtain ⟨_, _, ht'⟩ := sole_sound ht
      obtain ⟨him, hn', hi'⟩ := sole_sound hi
      refine ⟨hn, hz, htab, fun j hj he => ht' j hj (decide_eq_true he), him,
        rfl, of_decide_eq_true hn', fun j hj he => hi' j hj (decide_eq_true he), hf⟩
    exact hspec
  · contradiction

def lookup (b : ByteArray) (linked isPublic : Bool) (n : String) : Option Symbol :=
  lookupWith b (Function b linked isPublic) n

theorem lookup_sound {b : ByteArray} {l p : Bool} {n : String} {s : Symbol}
    (h : lookup b l p n = some s) : SymbolAt b l p n s :=
  lookupWith_sound (P := Function b l p) h

/-- File-backed PT_LOAD with the required permissions. Both a section and a program header have to
    describe exactly the same bytes at the symbol's virtual address. -/
abbrev Load (b : ByteArray) (i addr off size : Nat) (flags : Nat := 5) : Prop :=
  let p := word b 32 8 + 56*i
  let po := word b (p+8) 8
  let va := word b (p+16) 8
  let fs := word b (p+32) 8
  let ms := word b (p+40) 8
  word b p 4 = 1 ∧ word b (p+4) 4 = flags ∧ po + fs ≤ b.size ∧
  fs ≤ ms ∧ va + ms ≤ 2^64 ∧ po % 4096 = va % 4096 ∧ va ≤ addr ∧
  addr + size ≤ va + fs ∧ off = po + (addr - va)

def Mapped (b : ByteArray) (s : Symbol) : Prop :=
  ∃ i < phnum b, Load b i s.addr (s.off b) s.size

def mapped (b : ByteArray) (s : Symbol) : Bool :=
  (List.range (phnum b)).any fun i => decide (Load b i s.addr (s.off b) s.size)

theorem mapped_iff {b : ByteArray} {s : Symbol} : mapped b s = true ↔ Mapped b s := by
  simp [mapped, Mapped, List.any_eq_true]

/-- For every byte of a validated function there is a corresponding byte in
    the actual file, with the value given by the extracted code. -/
theorem SymbolAt.get {b : ByteArray} {l p : Bool} {n : String} {s : Symbol}
    (h : SymbolAt b l p n s) (i : Nat) (hi : i < (s.bytes b).length) :
    ∃ bound : s.off b + i < b.size, b[s.off b+i].toNat = (s.bytes b)[i] := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, fit⟩ := h
  exact slice_get fit rfl i hi

end Elf
end LCC.Binary
