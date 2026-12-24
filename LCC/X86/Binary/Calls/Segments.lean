/- What the program headers and the dynamic section of a linked image say
   about memory when the program starts: loaded segments, relocations of the
   dynamic linker, and the entries through which external functions are
   called. -/
import LCC.X86.Binary.Calls.Infer
import LCC.X86.Binary.Calls.Start
import LCC.X86.Binary.Validate

namespace LCC.Binary.Calls

open Asm Elf

/-! ## Loaded segments -/

structure Segment where
  kind : Nat
  flags : Nat
  off : Nat
  addr : Nat
  filed : Nat
  size : Nat
  deriving DecidableEq, Repr

/-- Program header number i. -/
def segment (b : ByteArray) (i : Nat) : Segment :=
  let p := word b 32 8 + 56*i
  ⟨word b p 4,word b (p+4) 4,word b (p+8) 8,word b (p+16) 8,word b (p+32) 8,word b (p+40) 8⟩

def segments (b : ByteArray) : List Segment :=
  ((List.range (phnum b)).map (segment b)).filter (·.kind = 1)

def Segment.Contains (g : Segment) (a n : Nat) : Prop := g.addr ≤ a ∧ a + n ≤ g.addr + g.size

instance (g : Segment) (a n : Nat) : Decidable (g.Contains a n) := by unfold Segment.Contains; infer_instance

/-- Initial memory of a segment: the bytes of the file, then zeros. -/
def Segment.byte (g : Segment) (b : ByteArray) (a : Nat) : Nat :=
  if a < g.addr + g.filed then Binary.byte b (g.off + (a - g.addr)) else 0

def Segment.bytes (g : Segment) (b : ByteArray) (a n : Nat) : Bytes :=
  (List.range n).map fun i => g.byte b (a+i)

/-! ## Relocations of the image

The dynamic linker writes eight bytes for each of them before the program
starts. Only those of type R_X86_64_RELATIVE have a value which follows from
the load bias: the sum of the bias and a constant. -/

/-- Eight bytes at a link-time address. -/
def loadedWord (b : ByteArray) (a : Nat) : Nat :=
  match (segments b).find? fun g => decide (g.Contains a 8) with
  | some g => unsigned (g.bytes b a 8)
  | none => 0

/-- Entries of the dynamic section, up to its end mark. -/
def dynamic (b : ByteArray) : List (Nat × Nat) :=
  match ((List.range (phnum b)).map (segment b)).find? fun g => decide (g.kind = 2) with
  | some g => ((List.range (g.filed/16)).map fun i => (word b (g.off + 16*i) 8,word b (g.off + 16*i + 8) 8)).takeWhile
      fun x => decide (x.1 ≠ 0)
  | none => []

def tag (b : ByteArray) (t : Nat) : Option Nat :=
  ((dynamic b).find? fun x => decide (x.1 = t)).map Prod.snd

structure Relocation where
  kind : Nat
  symbol : Nat
  addr : Nat
  addend : Nat
  deriving DecidableEq, Repr

/-- The table with this address and this size in bytes. -/
def relocationsAt (b : ByteArray) : Option Nat → Option Nat → List Relocation
  | some a, some n => (List.range (n/24)).map fun i =>
      ⟨loadedWord b (a + 24*i + 8) % 2^32,loadedWord b (a + 24*i + 8) / 2^32,loadedWord b (a + 24*i),loadedWord b (a + 24*i + 16)⟩
  | _, _ => []

/-- DT_RELA and DT_JMPREL. -/
def relocations (b : ByteArray) : List Relocation :=
  relocationsAt b (tag b 7) (tag b 8) ++ relocationsAt b (tag b 23) (tag b 2)

def relative (b : ByteArray) : List Relocation := (relocations b).filter fun r => decide (r.kind = 8)

def Relocation.covers (a : Nat) (r : Relocation) : Bool := decide (r.addr ≤ a ∧ a < r.addr + 8)

/-- Bytes of the file at a link-time address, after relocation. -/
def relocated (rs : List Relocation) (bias : Nat) : Nat → Bytes → Bytes
  | _, [] => []
  | a, x :: xs => (match rs.find? (Relocation.covers a) with
      | some r => byteOf (bias + r.addend) (a - r.addr)
      | none => x) :: relocated rs bias (a+1) xs

/-- PT_LOAD segments are inside the file and apart from each other. There are
    no relocations of other formats, each writes eight bytes, and no two of
    them write the same byte. -/
def Loadable (b : ByteArray) : Prop :=
  ((∀ g ∈ segments b, g.off + g.filed ≤ b.size ∧ g.filed ≤ g.size ∧ g.addr + g.size ≤ 2^64 ∧
    g.off % 4096 = g.addr % 4096) ∧
  (segments b).Pairwise fun g h => Separate g.addr g.size h.addr h.size) ∧
  (tag b 17 = none ∧ tag b 36 = none ∧ (∀ n ∈ tag b 9, n = 24) ∧ ∀ n ∈ tag b 20, n = 7) ∧
  (∀ r ∈ relocations b, r.kind ∈ [1,6,7,8,37] ∧ (r.kind = 8 → r.symbol = 0)) ∧
  (relocations b).Pairwise fun r s => Separate r.addr 8 s.addr 8

instance (b : ByteArray) : Decidable (Loadable b) := by unfold Loadable; infer_instance

/-- The pieces of a variable are what relocation makes of the file, for
    every load bias. -/
def agrees (rs : List Relocation) : Nat → List Piece → Bytes → Bool
  | _, [], ys => ys.isEmpty
  | a, .byte x :: ps, y :: ys => decide (x = y) && (rs.find? (Relocation.covers a)).isNone && agrees rs (a+1) ps ys
  | _, .byte _ :: _, [] => false
  | a, .word t :: ps, ys => decide (8 ≤ ys.length) &&
      ((List.range 8).all fun i => decide (rs.find? (Relocation.covers (a+i)) = some ⟨8,0,a,t⟩)) &&
      agrees rs (a+8) ps (ys.drop 8)

@[simp] theorem relocated_length (rs bias a xs) : (relocated rs bias a xs).length = xs.length := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => rw [relocated, List.length_cons, ih, List.length_cons]

theorem relocated_append (rs bias a xs ys) :
    relocated rs bias a (xs ++ ys) = relocated rs bias a xs ++ relocated rs bias (a + xs.length) ys := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    rw [List.cons_append, relocated, relocated, ih, List.cons_append, List.length_cons,
      show a + 1 + xs.length = a + (xs.length + 1) by omega]

theorem relocated_get {rs bias a xs} {i : Nat} {r : Relocation} (hi : i < xs.length)
    (h : rs.find? (Relocation.covers (a+i)) = some r) :
    (relocated rs bias a xs)[i]? = some (byteOf (bias + r.addend) (a + i - r.addr)) := by
  induction xs generalizing a i with
  | nil => exact absurd hi (Nat.not_lt_zero _)
  | cons x xs ih =>
    rw [relocated]
    cases i with
    | zero =>
      rw [Nat.add_zero] at h ⊢
      rw [h]
      rfl
    | succ i =>
      rw [List.getElem?_cons_succ, ih (Nat.lt_of_succ_lt_succ hi) (by rwa [show a + 1 + i = a + (i + 1) by omega]),
        show a + 1 + i = a + (i + 1) by omega]

theorem agrees_sound {rs a ps ys} (h : agrees rs a ps ys = true) (bias : Nat) :
    relocated rs bias a ys = ps.flatMap (Piece.load bias) := by
  induction ps generalizing a ys with
  | nil => rw [List.isEmpty_iff.mp h]; rfl
  | cons p ps ih =>
    rw [List.flatMap_cons]
    cases p with
    | byte x =>
      cases ys with
      | nil => exact nomatch h
      | cons y ys =>
        simp only [agrees, Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at h
        obtain ⟨⟨rfl,hn⟩,h⟩ := h
        rw [relocated, hn, ih h]
        rfl
    | word t =>
      simp only [agrees, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
      obtain ⟨⟨len,hw⟩,h⟩ := h
      have h8 : (ys.take 8).length = 8 := by rw [List.length_take]; omega
      rw [← List.take_append_drop 8 ys, relocated_append, h8, ih h]
      congr 1
      apply List.ext_getElem?
      intro i
      by_cases hi : i < 8
      · rw [relocated_get (by omega) (hw i hi), Nat.add_sub_cancel_left]
        exact (digits_get hi).symm
      · rw [List.getElem?_eq_none (by rw [relocated_length]; omega),
          List.getElem?_eq_none (by rw [Piece.load_length]; exact Nat.le_of_not_lt hi)]

/-! ## Entries of external functions

A call to a function of a shared library goes to an entry in the image,
which jumps to an address in a slot of the global offset table. A relocation
for the slot names the function. The dynamic linker fills all slots before
the program starts, or a slot first leads to code which asks for its
relocation by number, so that the first call fills it. -/

/-- File-backed or zero bytes at a link-time address. -/
def loadedBytes (b : ByteArray) (a n : Nat) : Option Bytes :=
  ((segments b).find? fun g => decide (g.Contains a n)).map fun g => g.bytes b a n

/-- The address after ENDBR64, if it is there. -/
def landed (b : ByteArray) (a : Nat) : Nat := if loadedBytes b a 4 = some [0xf3,0x0f,0x1e,0xfa] then a+4 else a

/-- The slot through which an entry jumps: JMP through a RIP-relative
    operand, possibly after ENDBR64. -/
def slotOf (b : ByteArray) (a : Nat) : Option Nat :=
  let a := landed b a
  match loadedBytes b a 6 with
  | some (0xff :: 0x25 :: d) => some (((a + 6 : Nat) : Int) + Binary.signed d).toNat
  | _ => none

/-- Number i of the dynamic symbol table is an undefined function or symbol
    of no type with this name. -/
def Undefined (b : ByteArray) (i : Nat) (n : String) : Prop :=
  ∃ t ∈ tag b 6, ∃ s ∈ tag b 5, 0 < i ∧ tag b 11 = some 24 ∧
    ∃ x ∈ loadedBytes b (t + 24*i) 24, x.getD 4 0 ∈ [16,18] ∧ x.getD 6 0 = 0 ∧ x.getD 7 0 = 0 ∧
      spelling n ≠ [] ∧ 0 ∉ spelling n ∧
      loadedBytes b (s + unsigned (x.take 4)) ((spelling n).length + 1) = some (spelling n ++ [0])

instance (b : ByteArray) (i : Nat) (n : String) : Decidable (Undefined b i n) := by
  unfold Undefined; infer_instance

/-- The image asks for all slots to be filled at the start: DT_BIND_NOW,
    DF_BIND_NOW in DT_FLAGS or DF_1_NOW in DT_FLAGS_1. -/
def eager (b : ByteArray) : Bool :=
  (tag b 24).isSome || (tag b 30).any (fun x => decide (x / 8 % 2 = 1)) ||
    (tag b 0x6ffffffb).any fun x => decide (x % 2 = 1)

/-- The slot first holds the address of `PUSH k; JMP z`, where the code at z
    passes the second word of the table at DT_PLTGOT and jumps through the
    third, which the dynamic linker sets to its resolver. -/
def Resolved (b : ByteArray) (k slot : Nat) : Prop :=
  let a := landed b (loadedWord b slot)
  k < 2^31 ∧ ∃ got ∈ tag b 3, ∃ x ∈ loadedBytes b a 10, x.take 6 = 0x68 :: digits 4 k ++ [0xe9] ∧
    let z := (((a + 10 : Nat) : Int) + Binary.signed (x.drop 6)).toNat
    ∃ y ∈ loadedBytes b z 12, y.take 2 = [0xff,0x35] ∧ ((z + 6 : Nat) : Int) + Binary.signed ((y.drop 2).take 4) = got + 8 ∧
      (y.drop 6).take 2 = [0xff,0x25] ∧ ((z + 12 : Nat) : Int) + Binary.signed (y.drop 8) = got + 16

instance (b : ByteArray) (k slot : Nat) : Decidable (Resolved b k slot) := by unfold Resolved; infer_instance

/-- Relocations for a name: R_X86_64_GLOB_DAT in DT_RELA, always done at the
    start, and R_X86_64_JUMP_SLOT in DT_JMPREL. -/
def slots (b : ByteArray) (n : String) : List Nat :=
  let named (r : Relocation) := decide (r.addend = 0 ∧ Undefined b r.symbol n)
  ((relocationsAt b (tag b 7) (tag b 8)).filter fun r => decide (r.kind = 6) && named r).map Relocation.addr ++
  ((relocationsAt b (tag b 23) (tag b 2)).zipIdx.filter fun x =>
    decide (x.1.kind = 7) && named x.1 && (eager b || decide (Resolved b x.2 x.1.addr))).map fun x => x.1.addr

/-- The first entry of an external function in an executable segment. -/
def door (b : ByteArray) (n : String) : Option Nat :=
  match slots b n with
  | [] => none
  | ss => ((segments b).filter fun g => decide (g.flags = 5)).findSome? fun g =>
      ((List.range g.filed).map (g.addr + ·)).find? fun a =>
        decide (byte b (g.off + (a - g.addr)) ∈ [0xf3,0xff] ∧ ∃ s ∈ slotOf b a, s ∈ ss)

end LCC.Binary.Calls
