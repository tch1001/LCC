/- Raw ELF64 Rela tables and signed little-endian PC-relative operands. -/
import LCC.X86.Binary.Elf

namespace LCC.Binary

def digits : Nat → Nat → Bytes
  | 0, _ => []
  | n+1, x => x % 256 :: digits n (x/256)

/-- Unsigned little-endian and two's-complement interpretations. -/
def unsigned : Bytes → Nat
  | [] => 0
  | x :: xs => x + 256 * unsigned xs

def signed (xs : Bytes) : Int :=
  let x : Int := unsigned xs
  let m : Int := (256^xs.length : Nat)
  if 2*x < m then x else x-m

def imm (n : Nat) (x : Int) : Bytes :=
  let m : Int := (256^n : Nat)
  digits n (if x < 0 then (x+m).toNat else x.toNat)

abbrev Fits (n : Nat) (x : Int) : Prop :=
  let m : Int := (256^n : Nat)
  (-m) ≤ 2*x ∧ 2*x < m

@[simp] theorem digits_length (n x : Nat) : (digits n x).length = n := by
  induction n generalizing x <;> simp_all [digits]

@[simp] theorem imm_length (n : Nat) (x : Int) : (imm n x).length = n := by
  simp [imm]

theorem unsigned_digits {n x : Nat} (h : x < 256^n) :
    unsigned (digits n x) = x := by
  induction n generalizing x with
  | zero => simp only [Nat.pow_zero] at h; simp [digits, unsigned]; omega
  | succ n ih =>
    rw [Nat.pow_succ] at h
    have hd : x / 256 < 256^n := (Nat.div_lt_iff_lt_mul (by decide)).mpr h
    rw [digits, unsigned, ih hd]
    exact Nat.mod_add_div x 256

theorem signed_imm {n : Nat} {x : Int} (h : Fits n x) :
    signed (imm n x) = x := by
  unfold Fits at h
  unfold signed
  rw [imm_length]
  unfold imm
  dsimp only at h ⊢
  split
  · rw [unsigned_digits (by omega)]
    split <;> omega
  · rw [unsigned_digits (by omega)]
    split <;> omega

/-- A signed PC-relative displacement reaches the intended target even when
    the same relocation bias is added to both addresses. -/
theorem pc_relative {n pc target : Nat} {bias : Int}
    (h : Fits n (target - (pc : Int))) :
    bias + pc + signed (imm n (target - (pc : Int))) = bias + target := by
  rw [signed_imm h]; omega

namespace Elf

structure Rela where
  place : Nat
  symbol : Nat
  kind : Nat
  addend : Nat
deriving Repr, DecidableEq

def rela (b : ByteArray) (table i : Nat) : Rela :=
  let p := (sh b table).off + i*24
  ⟨word b p 8, word b (p+12) 4, word b (p+8) 4, word b (p+16) 8⟩

/-- Also look for REL records so that a second, implicit-addend table
    targeting this section cannot silently escape validation. -/
abbrev Targets (b : ByteArray) (s : Symbol) (i : Nat) : Prop :=
  let t := sh b i
  (t.kind = 4 ∨ t.kind = 9) ∧ t.info = s.sec

abbrev RelaTable (b : ByteArray) (s : Symbol) (i : Nat) : Prop :=
  let t := sh b i
  InFile b i ∧ t.kind = 4 ∧ t.link = s.table ∧ t.stride = 24 ∧ t.size % 24 = 0

/-- Restrict the whole containing code section to 4-byte PC32 and PLT32
    records so overlap with a function can be tested exactly. -/
abbrev Supported (b : ByteArray) (s : Symbol) (r : Rela) : Prop :=
  (r.kind = 2 ∨ r.kind = 4) ∧ r.place + 4 ≤ (sh b s.sec).size ∧
  0 < r.symbol ∧ r.symbol < (sh b s.table).size / 24

abbrev Overlaps (s : Symbol) (r : Rela) : Prop :=
  s.addr < r.place + 4 ∧ r.place < s.addr + s.size

def RawRow (b : ByteArray) (s : Symbol) (r : Rela) : Prop :=
  ∃ i < shnum b, Targets b s i ∧ ∃ j < (sh b i).size / 24, rela b i j = r

/-- Both directions matter. Every expected relocation has a real Rela row
    and every row that can modify a byte of the function is accounted for. -/
def Relocations (b : ByteArray) (s : Symbol) (rs : List Rela) : Prop :=
  (∀ i < shnum b, Targets b s i → RelaTable b s i) ∧
  (∀ r, RawRow b s r → Supported b s r) ∧
  rs.Nodup ∧ (∀ r, r ∈ rs ↔ RawRow b s r ∧ Overlaps s r)

def tables (b : ByteArray) (s : Symbol) : List Nat :=
  (List.range (shnum b)).filter fun i => decide (Targets b s i)

def rows (b : ByteArray) (s : Symbol) : List Rela :=
  (tables b s).flatMap fun i => (List.range ((sh b i).size / 24)).map (rela b i)

theorem mem_rows {b : ByteArray} {s : Symbol} {r : Rela} :
    r ∈ rows b s ↔ RawRow b s r := by
  simp [rows, tables, RawRow, List.mem_flatMap, and_assoc]

def checkRelocations (b : ByteArray) (s : Symbol) (rs : List Rela) : Bool :=
  (tables b s).all (fun i => decide (RelaTable b s i)) &&
  (rows b s).all (fun r => decide (Supported b s r)) &&
  decide (rs.Nodup) &&
  decide ((rows b s).filter (fun r => decide (Overlaps s r)) = rs)

theorem checkRelocations_sound {b : ByteArray} {s : Symbol} {rs : List Rela}
    (h : checkRelocations b s rs = true) : Relocations b s rs := by
  simp only [checkRelocations, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨ht,hs⟩,hn⟩,rfl⟩ := h
  refine ⟨fun i hi hti => ht i ?_, fun r hr => hs r (mem_rows.mpr hr), hn, ?_⟩
  · exact List.mem_filter.mpr ⟨List.mem_range.mpr hi, decide_eq_true hti⟩
  · intro r
    rw [List.mem_filter, mem_rows, decide_eq_true_eq]

/-- The raw addend is carried as an unsigned 64-bit field in the file. -/
def direct (place index : Nat) : Rela := ⟨place, index, 4, 2^64-4⟩

end Elf
end LCC.Binary
