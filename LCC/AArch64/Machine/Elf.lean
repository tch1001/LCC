/-
  Static ELF executables for Linux.

  `write` puts a loaded program into an executable file: one segment with
  headers, code and constants, one with the variables. `parse` reads the
  headers as the kernel does. `Started` describes the state in which Linux
  starts a process: segments in memory, control at the entry point, general
  registers zero, and an aligned stack pointer above the program.

  The file that `write` produced is read again and compared with the memory
  of the loaded program, so `started_launch` does not depend on how it was
  written.
-/
import LCC.AArch64.Machine.Loader

namespace LCC.AArch64.Machine.Elf

structure Segment where
  address : Nat
  /-- Position in the file. -/
  offset : Nat
  /-- Number of bytes in the file. The rest of the segment is zero. -/
  stored : Nat
  size : Nat
  deriving Repr, DecidableEq

structure Executable where
  entry : Nat
  segments : List Segment
  deriving Repr, DecidableEq

/-! ## Reading -/

/-- `n` bytes from position `i` of the file, little-endian. -/
def number (f : ByteArray) (i : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => (f.get! i).toNat + number f (i + 1) n * 256

/-- A program header at position `i`. Segments of type PT_LOAD count, PT_NOTE
    and PT_GNU_STACK mean nothing for the memory, and others are refused. -/
def header (f : ByteArray) (i : Nat) : Option (List Segment) :=
  let type := number f i 4
  let s : Segment := ⟨number f (i + 16) 8, number f (i + 8) 8, number f (i + 32) 8, number f (i + 40) 8⟩
  if type = 1 then
    if s.offset + s.stored ≤ f.size ∧ s.stored ≤ s.size ∧ s.address % 4096 = s.offset % 4096 then some [s] else none
  else if type = 4 ∨ type = 0x6474e551 then some []
  else none

/-- The magic number, 64 bits, little-endian, version 1, System V. -/
def ident : List UInt8 := [0x7f, 0x45, 0x4c, 0x46, 2, 1, 1, 0]

/-- An executable file for AArch64. -/
def parse (f : ByteArray) : Option Executable :=
  let start := number f 32 8
  let count := number f 56 2
  if 64 ≤ f.size ∧ (List.range 8).map f.get! = ident ∧ number f 16 2 = 2 ∧ number f 18 2 = 183 ∧ number f 54 2 = 56 ∧
      start + 56 * count ≤ f.size then
    ((List.range count).mapM fun k => header f (start + 56 * k)).map fun l => ⟨number f 24 8, l.flatten⟩
  else none

/-- What a segment puts at an address. -/
def Segment.byte (f : ByteArray) (s : Segment) (x : Nat) : Option (BitVec 8) :=
  if s.address ≤ x ∧ x < s.address + s.size then
    some (if x < s.address + s.stored then (f.get! (s.offset + (x - s.address))).toBitVec else 0)
  else none

/-- The first state of a process that executes the file `f`, with at least
    `size` bytes of stack. -/
structure Started (f : ByteArray) (size : Nat) (s : MState) : Prop where
  loaded : ∃ e, parse f = some e ∧ s.pc = BitVec.ofNat 64 e.entry ∧ ∀ g ∈ e.segments,
    g.address + g.size + size ≤ s.sp.toNat ∧ ∀ (x : Address) b, g.byte f x.toNat = some b → s.mem x = b
  registers : ∀ r, s.x r = 0
  aligned : s.sp.toNat % 16 = 0

/-! ## Writing -/

def bytes (n v : Nat) : List UInt8 := (List.range n).map fun k => UInt8.ofNat (v / 256 ^ k)

def programHeader (type flags offset address stored size align : Nat) : List UInt8 :=
  bytes 4 type ++ bytes 4 flags ++ bytes 8 offset ++ bytes 8 address ++ bytes 8 address ++ bytes 8 stored ++ bytes 8 size ++
    bytes 8 align

/-- The address of the file in memory, and the size of its headers. -/
def imageBase : Nat := 0x400000
def headerSize : Nat := 64 + 3 * 56
def codeStart : Nat := imageBase + headerSize

/-- The bytes of memory from `a` on. -/
def dump (mem : Memory) (a n : Nat) (f : ByteArray) : ByteArray :=
  n.fold (fun k _ f => f.push (.ofBitVec (mem (BitVec.ofNat 64 (a + k))))) f

/-- `n` less the number of zeros at the end. -/
def withoutZeros (mem : Memory) (a : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => if mem (BitVec.ofNat 64 (a + n)) = 0 then withoutZeros mem a n else n + 1

def assemble (r : Loading) : ByteArray :=
  let text := r.mid - imageBase
  let mem := r.start.mem
  let stored := withoutZeros mem r.data (r.limit - r.data)
  let head := ident ++ bytes 8 0 ++ bytes 2 2 ++ bytes 2 183 ++ bytes 4 1 ++ bytes 8 r.start.pc.toNat ++ bytes 8 64 ++
    bytes 8 0 ++ bytes 4 0 ++ bytes 2 64 ++ bytes 2 56 ++ bytes 2 3 ++ bytes 2 64 ++ bytes 2 0 ++ bytes 2 0 ++
    programHeader 1 5 0 imageBase text text 0x10000 ++
    programHeader 1 6 text r.data stored (r.limit - r.data + 16) 0x10000 ++
    programHeader 0x6474e551 6 0 0 0 0 16
  dump mem r.data stored (dump mem codeStart (r.mid - codeStart) ⟨head.toArray⟩)

/-- Every address from `a` to `b` gets its byte from some segment. -/
def covers (f : ByteArray) (segments : List Segment) (mem : Memory) (a b : Nat) : Bool :=
  (List.range (b - a)).all fun k => segments.any fun s => s.byte f (a + k) == some (mem (BitVec.ofNat 64 (a + k)))

def checkFile (r : Loading) (f : ByteArray) : Bool :=
  (parse f).any fun e =>
    BitVec.ofNat 64 e.entry == r.start.pc && covers f e.segments r.start.mem r.lo r.mid &&
      covers f e.segments r.start.mem r.data r.limit && e.segments.any fun s => decide (r.limit ≤ s.address + s.size)

/-- The executable file of a loaded program. -/
def write (r : Loading) : Option ByteArray :=
  let f := assemble r
  if checkFile r f then some f else none

/-! ## Correctness -/

variable {f : ByteArray} {r : Loading} {size : Nat} {s : MState}

theorem covers_ok {l : List Segment} {mem : Memory} {a b : Nat} (h : covers f l mem a b = true)
    (hs : ∀ g ∈ l, ∀ (x : Address) v, g.byte f x.toNat = some v → s.mem x = v) (x : Address) (lower : a ≤ x.toNat)
    (upper : x.toNat < b) : s.mem x = mem x := by
  have := List.all_eq_true.mp h (x.toNat - a) (List.mem_range.mpr (by omega))
  obtain ⟨g, hg, e⟩ := List.any_eq_true.mp this
  rw [show a + (x.toNat - a) = x.toNat by omega, beq_iff_eq, BitVec.ofNat_toNat, BitVec.setWidth_eq] at e
  exact hs g hg x _ e

/-- The kernel starts the file in a state in which the program may start. -/
theorem started_launch (h : write r = some f) (started : Started f size s) : Launch r size s := by
  unfold write at h
  dsimp only at h
  split at h <;> cases h
  rename_i ok
  obtain ⟨⟨e, he, pc, segments⟩, registers, aligned⟩ := started
  rw [checkFile, he] at ok
  simp only [Option.any_some, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨entry, code⟩, data⟩, room⟩ := ok
  obtain ⟨g, hg, le⟩ := List.any_eq_true.mp room
  simp only [decide_eq_true_eq] at le
  have := (segments g hg).1
  have stored := fun g hg => (segments g hg).2
  exact ⟨pc.trans entry, registers 30, aligned, by omega, covers_ok code stored, covers_ok data stored⟩

end LCC.AArch64.Machine.Elf
