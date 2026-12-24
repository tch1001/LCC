/-
  Static ELF executables for Linux.

  `write` puts a loaded program into an executable file: one segment with
  headers, code and constants, one with the variables. `parse` reads the
  headers as the kernel does. `Started` describes the state in which Linux
  starts a process: segments in memory, control at the entry point, and an
  aligned stack pointer above the program. `zones` are
  the rights of the process: those of the segments, and the stack.

  In front of the program there is start-up code, which calls `main` and
  ends the process with its result. A program that calls `malloc` gets a third
  segment, which is the arena.

  The file that `write` produced is read again and compared with the memory
  of the loaded program, so the theorems (`started_launch`, `returned`) do not
  depend on how it was written.
-/
import LCC.AArch64.Machine.Ending
import LCC.AArch64.Machine.HeapCode

namespace LCC.AArch64.Machine.Elf
open Asm Smallstep SystemCalls

structure Segment where
  address : Nat
  /-- Position in the file. -/
  offset : Nat
  /-- Number of bytes in the file. The rest of the segment is zero. -/
  stored : Nat
  size : Nat
  /-- Rights: 1 to execute, 2 to write, 4 to read. -/
  flags : Nat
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
  let s : Segment := ⟨number f (i + 16) 8, number f (i + 8) 8, number f (i + 32) 8, number f (i + 40) 8, number f (i + 4) 4⟩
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

/-- The segment gives the right number `bit` to address `x`. -/
def Segment.permits (s : Segment) (bit : Nat) (x : Address) : Prop :=
  s.flags.testBit bit = true ∧ s.address ≤ x.toNat ∧ x.toNat < s.address + s.size

/-- Rights of a process that executes `f` and has `size` bytes of stack below
    `sp`. Linux gives rights to whole pages, so there are more in reality. -/
def zones (f : ByteArray) (size : Nat) (sp : Address) : Zones where
  readable x := (∃ e, parse f = some e ∧ ∃ g ∈ e.segments, g.permits 2 x) ∨ sp.toNat ≤ x.toNat + size ∧ x.toNat < sp.toNat
  writable x := (∃ e, parse f = some e ∧ ∃ g ∈ e.segments, g.permits 1 x) ∨ sp.toNat ≤ x.toNat + size ∧ x.toNat < sp.toNat
  executable x := ∃ e, parse f = some e ∧ ∃ g ∈ e.segments, g.permits 0 x

/-- The first state of a process that executes the file `f`, with at least
    `size` bytes of stack. -/
structure Started (f : ByteArray) (size : Nat) (s : MState) : Prop where
  loaded : ∃ e, parse f = some e ∧ s.pc = BitVec.ofNat 64 e.entry ∧ ∀ g ∈ e.segments,
    g.address + g.size + size ≤ s.sp.toNat ∧ ∀ (x : Address) b, g.byte f x.toNat = some b → s.mem x = b
  aligned : s.sp.toNat % 16 = 0

/-! ## Writing -/

def bytes (n v : Nat) : List UInt8 := (List.range n).map fun k => UInt8.ofNat (v / 256 ^ k)

def programHeader (type flags offset address stored size align : Nat) : List UInt8 :=
  bytes 4 type ++ bytes 4 flags ++ bytes 8 offset ++ bytes 8 address ++ bytes 8 address ++ bytes 8 stored ++ bytes 8 size ++
    bytes 8 align

/-- The address of the file in memory, and the size of its headers. -/
def imageBase : Nat := 0x400000
def headerSize : Nat := 64 + 4 * 56
/-- The start-up code, and the program. -/
def entryPoint : Nat := imageBase + headerSize
def codeStart : Nat := entryPoint + 32

/-- `bl main; mov x8, #94; svc #0` at address `a` -/
def startWords (a main : Address) : List Word :=
  [(Inst.branch true (((main - a) >>> 2).setWidth 26)).encode, (move 8 94).encode, svc]

/-- `main` returns to the second word. -/
@[reducible] def caller : Caller := ⟨BitVec.ofNat 64 (entryPoint + 4)⟩

/-- The bytes of memory from `a` on. -/
def dump (mem : Memory) (a n : Nat) (f : ByteArray) : ByteArray :=
  n.fold (fun k _ f => f.push (.ofBitVec (mem (BitVec.ofNat 64 (a + k))))) f

/-- `n` less the number of zeros at the end. -/
def withoutZeros (mem : Memory) (a : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => if mem (BitVec.ofNat 64 (a + n)) = 0 then withoutZeros mem a n else n + 1

def assemble (r : Loading) (heap : Bool := false) : ByteArray :=
  let text := r.mid - imageBase
  let mem := r.start.mem
  let stored := withoutZeros mem r.data (r.limit - r.data)
  let start := look (storeWords ∅ (BitVec.ofNat 64 entryPoint) (startWords (BitVec.ofNat 64 entryPoint) r.start.pc))
  let head := ident ++ bytes 8 0 ++ bytes 2 2 ++ bytes 2 183 ++ bytes 4 1 ++ bytes 8 entryPoint ++ bytes 8 64 ++
    bytes 8 0 ++ bytes 4 0 ++ bytes 2 64 ++ bytes 2 56 ++ bytes 2 (if heap then 4 else 3) ++ bytes 2 0 ++ bytes 2 0 ++ bytes 2 0 ++
    programHeader 1 5 0 imageBase text text 0x10000 ++
    programHeader 1 6 text r.data stored (r.limit - r.data + 16) 0x10000 ++
    programHeader 0x6474e551 6 0 0 0 0 16 ++
    (if heap then programHeader 1 6 0 heapBase 0 heapSize 0x10000 else bytes 56 0)
  dump mem r.data stored (dump mem codeStart (r.mid - codeStart) (dump start entryPoint (codeStart - entryPoint) ⟨head.toArray⟩))

/-- `p` holds for all numbers below `n`. -/
def below (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => p n && below p n

theorem below_iff {p : Nat → Bool} {n : Nat} : below p n = true ↔ ∀ k < n, p k = true := by
  induction n with
  | zero => simp [below]
  | succ n ih =>
    simp only [below, Bool.and_eq_true, ih]
    exact ⟨fun h k hk => (Nat.lt_succ_iff_lt_or_eq.mp hk).elim (h.2 k) (· ▸ h.1),
      fun h => ⟨h n (Nat.lt_succ_self n), fun k hk => h k (Nat.lt_succ_of_lt hk)⟩⟩

/-- Every address from `a` to `b` gets its byte from some segment. -/
def covers (f : ByteArray) (segments : List Segment) (mem : Memory) (a b : Nat) : Bool :=
  (b - a) |> below fun k => segments.any fun s => s.byte f (a + k) == some (mem (BitVec.ofNat 64 (a + k)))

/-- One segment has the addresses from `a` to `b`, with the rights `bits`. -/
def grants (segments : List Segment) (bits : List Nat) (a b : Nat) : Bool :=
  segments.any fun s => bits.all s.flags.testBit && decide (s.address ≤ a) && decide (b ≤ s.address + s.size)

/-- The start-up code is there, may run and cannot be changed. -/
def checkStart (r : Loading) (f : ByteArray) (e : Executable) : Bool :=
  let a := BitVec.ofNat 64 entryPoint
  let mem := look (storeWords ∅ a (startWords a r.start.pc))
  e.entry == entryPoint && holdsWords mem a (startWords a r.start.pc) && covers f e.segments mem entryPoint (entryPoint + 12) &&
    grants e.segments [0] entryPoint (entryPoint + 12) &&
    e.segments.all (fun g => !g.flags.testBit 1 || decide (entryPoint + 12 ≤ g.address) || decide (g.address + g.size ≤ entryPoint)) &&
    target a (((r.start.pc - a) >>> 2).setWidth 26) == r.start.pc && r.start.pc != a + 4 && decide (entryPoint + 12 ≤ r.lo)

def checkFile (r : Loading) (f : ByteArray) : Bool :=
  (parse f).any fun e =>
    checkStart r f e && covers f e.segments r.start.mem r.lo r.mid &&
      covers f e.segments r.start.mem r.data r.limit && grants e.segments [0, 2] r.lo r.mid && grants e.segments [1, 2] r.data r.limit

/-- There is an arena apart from the program. Its first eight bytes are zero.
    Nobody may write to address 0. -/
def checkHeap (r : Loading) (f : ByteArray) : Bool :=
  (parse f).any fun e =>
    decide (0 < r.data) && decide (r.mid ≤ heapBase) && decide (r.limit ≤ heapBase) && e.segments.all (fun g => decide (0 < g.address)) &&
      covers f e.segments (fun _ => 0) heapBase (heapBase + 8) && grants e.segments [1, 2] heapBase (heapBase + heapSize)

/-- Linux maps whole pages, of at most 64 KiB. No page has bytes of two
    segments, none is the one with address 0, and a page in memory is one of
    the file. -/
def checkPages (f : ByteArray) : Bool :=
  (parse f).any fun e =>
    !e.segments.isEmpty && e.segments.all (fun g => decide (0x10000 ≤ g.address) && decide (g.address % 0x10000 = g.offset % 0x10000)) &&
      decide (e.segments.Pairwise fun a b =>
        a.address + a.size ≤ b.address / 0x10000 * 0x10000 ∨ b.address + b.size ≤ a.address / 0x10000 * 0x10000)

/-- The segments end below `2 ^ 46`, so there is room for a stack above them. -/
def checkRoom (f : ByteArray) : Bool :=
  (parse f).any fun e => e.segments.all fun g => decide (g.address + g.size ≤ 2 ^ 46)

/-- The executable file of a loaded program, with an arena if it wants one. -/
def write (r : Loading) (heap : Bool := false) : Option ByteArray :=
  let f := assemble r heap
  if checkFile r f && (!heap || checkHeap r f) && checkPages f && checkRoom f then some f else none

/-! ## Correctness -/

variable {f : ByteArray} {r : Loading} {size : Nat} {s s' : MState} {heap : Bool}

theorem covers_ok {l : List Segment} {mem : Memory} {a b : Nat} (h : covers f l mem a b = true)
    (hs : ∀ g ∈ l, ∀ (x : Address) v, g.byte f x.toNat = some v → s.mem x = v) (x : Address) (lower : a ≤ x.toNat)
    (upper : x.toNat < b) : s.mem x = mem x := by
  have := below_iff.mp h (x.toNat - a) (by omega)
  obtain ⟨g, hg, e⟩ := List.any_eq_true.mp this
  rw [show a + (x.toNat - a) = x.toNat by omega, beq_iff_eq, BitVec.ofNat_toNat, BitVec.setWidth_eq] at e
  exact hs g hg x _ e

theorem grants_ok {l : List Segment} {bits : List Nat} {a b : Nat} (h : grants l bits a b = true) :
    ∃ g ∈ l, b ≤ g.address + g.size ∧ ∀ bit ∈ bits, ∀ x : Address, a ≤ x.toNat → x.toNat < b → g.permits bit x := by
  obtain ⟨g, hg, h⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨flags, lower⟩, upper⟩ := h
  exact ⟨g, hg, upper, fun bit hb x h₁ h₂ => ⟨flags bit hb, by omega, by omega⟩⟩

theorem write_ok (h : write r heap = some f) : checkFile r f = true := by
  unfold write at h
  dsimp only at h
  split at h <;> cases h
  rename_i ok
  exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1).1

theorem write_heap (h : write r true = some f) : checkHeap r f = true := by
  unfold write at h
  dsimp only at h
  split at h <;> cases h
  rename_i ok
  exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1).2

theorem write_pages (h : write r heap = some f) : checkPages f = true := by
  unfold write at h
  dsimp only at h
  split at h <;> cases h
  rename_i ok
  exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2

theorem write_room (h : write r heap = some f) : checkRoom f = true := by
  unfold write at h
  dsimp only at h
  split at h <;> cases h
  rename_i ok
  exact (Bool.and_eq_true_iff.mp ok).2

theorem bytes_covered {mem : Memory} {a : Address} {n : Nat} (small : a.toNat + n < 2 ^ 64)
    (h : ∀ x : Address, a.toNat ≤ x.toNat → x.toNat < a.toNat + n → s.mem x = mem x) {k size : Nat} (hk : k + size ≤ n) :
    readBytes s.mem (a + BitVec.ofNat 64 k) size = readBytes mem (a + BitVec.ofNat 64 k) size := by
  refine readBytes_congr fun j hj => ?_
  have e : (a + BitVec.ofNat 64 k + BitVec.ofNat 64 j).toNat = a.toNat + k + j := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  exact h _ (by omega) (by omega)

/-- The start-up code of the file in memory. -/
theorem started_stub (h : write r heap = some f) (started : Started f size s) :
    s.pc = BitVec.ofNat 64 entryPoint ∧ Stub (zones f size s.sp) s.mem s.pc (startWords s.pc r.start.pc) ∧
      target s.pc (((r.start.pc - s.pc) >>> 2).setWidth 26) = r.start.pc ∧ r.start.pc ≠ s.pc + 4 ∧ entryPoint + 12 ≤ r.lo := by
  have ok := write_ok h
  obtain ⟨⟨e, he, pc, segments⟩, -⟩ := started
  rw [checkFile, he] at ok
  simp only [Option.any_some, Bool.and_eq_true] at ok
  have ok := ok.1.1.1.1
  simp only [checkStart, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq, List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨entry, words⟩, covered⟩, runs⟩, apart⟩, reach⟩, ne⟩, le⟩ := ok
  rw [entry] at pc
  rw [pc]
  have same := fun x : Address => covers_ok covered (fun g hg => (segments g hg).2) x
  have start : (BitVec.ofNat 64 entryPoint).toNat = entryPoint := by decide
  have low : entryPoint = 4194592 := by decide
  have here : ∀ k, k < 12 → (BitVec.ofNat 64 entryPoint + BitVec.ofNat 64 k).toNat = entryPoint + k := by
    intro k hk
    rw [BitVec.toNat_add, start, BitVec.toNat_ofNat]
    omega
  refine ⟨rfl, ⟨fun k x hx => ?_, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_⟩, reach, ne, le⟩
  · have lt : k < 3 := (List.getElem?_eq_some_iff.mp hx).1
    rw [bytes_covered (n := 12) (by rw [start]; omega) (fun x h₁ h₂ => same x (by omega) (by omega)) (by omega)]
    exact holdsWords_ok words k x hx
  · have lt : k < 3 := hk
    rw [here _ (by omega)]
    omega
  · have lt : k < 12 := hk
    have at_ := here k lt
    rintro (⟨e', he', g, hg, flag, h₁, h₂⟩ | ⟨h₁, h₂⟩)
    · cases he.symm.trans he'
      have := apart g hg
      simp only [flag, Bool.not_true, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq] at this
      omega
    · obtain ⟨g, hg, upper, -⟩ := grants_ok runs
      have := (segments g hg).1
      omega
  · have lt : k < 12 := hk
    obtain ⟨g, hg, -, code⟩ := grants_ok runs
    exact ⟨e, he, g, hg, code 0 (by simp) _ (by rw [here k lt]; omega) (by rw [here k lt]; omega)⟩

/-- The kernel starts the file in a state from which one instruction leads to
    a state in which the program may start. -/
theorem started_launch (h : write r heap = some f) (started : Started f size s) :
    ∃ s', ProcessStep (zones f size s.sp) s E0 s' ∧ s'.sp = s.sp ∧ s.pc ≠ caller.address ∧ s'.pc ≠ caller.address ∧
      @Launch caller r size s' := by
  obtain ⟨pc, stub, reach, ne, le⟩ := started_stub h started
  have ok := write_ok h
  obtain ⟨⟨e, he, -, segments⟩, aligned⟩ := started
  rw [checkFile, he] at ok
  simp only [Option.any_some, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨-, code⟩, data⟩, -⟩, writable⟩ := ok
  obtain ⟨g, hg, room, -⟩ := grants_ok writable
  have := (segments g hg).1
  have stored := fun g hg => (segments g hg).2
  have ret : s.pc + 4 = caller.address := by rw [pc]; decide
  refine ⟨_, stub.instruction (k := 0) rfl (by simp) rfl (.quiet rfl), rfl, ?_, ?_, ?_⟩
  · rw [pc]; decide
  · rw [← ret]
    exact fun e => ne (reach.symm.trans e)
  · letI := caller
    refine ⟨reach, ret, ?_, aligned, show r.limit + size ≤ s.sp.toNat by omega, covers_ok code stored, covers_ok data stored⟩
    intro inside
    have inside : Reserved r.lo r.mid (s.pc + 4) := inside
    rw [ret] at inside
    have := inside.1
    have : (caller.address).toNat = 4194596 := by decide
    have : entryPoint = 4194592 := by decide
    omega

theorem Process.fixed {zones : Zones} {s s' : MState} {t : Trace} (h : Star (fun _ : Unit => ProcessStep zones) () s t s')
    (x : Address) (hx : zones.fixed x) : s'.mem x = s.mem x := by
  induction h with
  | refl => rfl
  | step h _ _ ih => exact ih.trans (h.fixed hx)

/-- After the return of `main` the process ends with its result. -/
theorem returned (h : write r heap = some f) (started : Started f size s) {t : Trace} {s' : MState}
    (run : Star (fun _ : Unit => ProcessStep (zones f size s.sp)) () s t s') (pc : s'.pc = caller.address) :
    ∃ s'', (∀ n, ¬ Ends (zones f size s.sp) s' n) ∧ ProcessStep (zones f size s.sp) s' E0 s'' ∧
      Ends (zones f size s.sp) s'' (lowByte ((s'.x 0).setWidth 32)) := by
  obtain ⟨start, stub, -⟩ := started_stub h started
  have stub := stub.congr (Process.fixed run)
  have pc : s'.pc = s.pc + BitVec.ofNat 64 (4 * 1) := by rw [pc, start]; decide
  have word : fetch s' = (move 8 94).encode := by rw [fetch, pc]; exact stub.word 1 _ rfl
  refine ⟨{ s' with x := upd s'.x 8 94, pc := s'.pc + 4 }, fun n ends => ?_,
    stub.instruction (x := move 8 94) (k := 1) rfl pc rfl (.quiet rfl), ?_⟩
  · cases ends with
    | intro _ word' _ => exact absurd (word.symm.trans word') (by decide)
  · have pc' : s'.pc + 4 = s.pc + BitVec.ofNat 64 (4 * 2) := by rw [pc]; exact four _ _
    have word : fetch { s' with x := upd s'.x 8 94, pc := s'.pc + 4 } = svc := by
      rw [fetch]
      dsimp only
      rw [pc']
      exact stub.word 2 _ rfl
    rw [low_of]
    refine .intro ⟨Stub.code (s := { s' with x := upd s'.x 8 94, pc := s'.pc + 4 }) (k := 2) stub (show 2 < 3 by decide) pc', fun y hy => ?_⟩ word rfl
    rw [word, show decode svc = none by decide] at hy
    contradiction

/-- The file gives the rights that the program needs. -/
theorem written_zones (h : write r heap = some f) (sp : Address) : (r.zones size sp).Le (zones f size sp) := by
  have ok := write_ok h
  cases he : parse f with
  | none => rw [checkFile, he] at ok; contradiction
  | some e =>
    rw [checkFile, he] at ok
    simp only [Option.any_some, Bool.and_eq_true] at ok
    obtain ⟨⟨-, text⟩, writable⟩ := ok
    obtain ⟨g, hg, -, code⟩ := grants_ok text
    obtain ⟨g', hg', -, data⟩ := grants_ok writable
    refine ⟨?_, ?_, ?_⟩
    · rintro x (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | stack)
      · exact .inl ⟨e, he, g, hg, code 2 (by simp) x h₁ h₂⟩
      · exact .inl ⟨e, he, g', hg', data 2 (by simp) x h₁ h₂⟩
      · exact .inr stack
    · rintro x (⟨h₁, h₂⟩ | stack)
      · exact .inl ⟨e, he, g', hg', data 1 (by simp) x h₁ h₂⟩
      · exact .inr stack
    · rintro x ⟨h₁, h₂⟩
      exact ⟨e, he, g, hg, code 0 (by simp) x h₁ h₂⟩

/-- The first instruction, a call, has no effect on memory. -/
theorem started_memory (h : write r heap = some f) (started : Started f size s) (first : ProcessStep (zones f size s.sp) s E0 s') :
    s'.mem = s.mem := by
  obtain ⟨-, stub, -⟩ := started_stub h started
  have call := stub.instruction (k := 0) rfl (by simp) rfl (.quiet rfl)
  cases (first.determ (symbols := LCC.Genv.to_senv (LCC.Genv.empty_genv [] : Asm.Genv)) call).2 rfl
  rfl

/-- The process has the arena. -/
theorem written_heap (h : write r true = some f) (started : Started f size s) :
    s.mem arena = 0 ∧ cellOf s.mem = 0 ∧ ¬ (zones f size s.sp).writable 0 ∧ r.mid ≤ heapBase ∧ r.limit ≤ heapBase ∧ 0 < r.data ∧
      heapBase + heapSize + size ≤ s.sp.toNat ∧
      ∀ x : Address, heapBase ≤ x.toNat → x.toNat < heapBase + heapSize → (zones f size s.sp).readable x ∧ (zones f size s.sp).writable x := by
  have ok := write_heap h
  obtain ⟨⟨e, he, -, segments⟩, -⟩ := started
  rw [checkHeap, he] at ok
  simp only [Option.any_some, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨data, mid⟩, limit⟩, low⟩, covered⟩, writable⟩ := ok
  obtain ⟨g, hg, upper, own⟩ := grants_ok writable
  have room := (segments g hg).1
  have base : heapBase = 2 ^ 36 := rfl
  have zero : ∀ k < 8, s.mem (arena + BitVec.ofNat 64 k) = 0 := by
    intro k hk
    have e : (arena + BitVec.ofNat 64 k).toNat = heapBase + k := by
      rw [BitVec.toNat_add, arena_toNat, BitVec.toNat_ofNat]
      omega
    exact covers_ok covered (fun g hg => (segments g hg).2) _ (by omega) (by omega)
  refine ⟨by simpa using zero 0 (by decide), read_word fun k hk => ?_, ?_, mid, limit, data, by omega, fun x h₁ h₂ => ?_⟩
  · rw [zero k hk]
    simp [byte]
  · have null : (0 : Address).toNat = 0 := rfl
    rintro (⟨e', he', g', hg', -, h₁, -⟩ | ⟨h₁, -⟩)
    · cases he.symm.trans he'
      have := low g' hg'
      omega
    · omega
  · exact ⟨.inl ⟨e, he, g, hg, own 2 (by simp) x h₁ h₂⟩, .inl ⟨e, he, g, hg, own 1 (by simp) x h₁ h₂⟩⟩

end LCC.AArch64.Machine.Elf
