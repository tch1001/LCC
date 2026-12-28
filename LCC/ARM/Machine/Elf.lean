/- Static ELF executables for Linux on 32-bit ARM. This follows
   `LCC/AArch64/Machine/Elf.lean`.

   `write` puts a loaded program and its start-up code into an executable
   file: one segment with headers and code, one with the variables. `parse`
   reads the headers as the kernel does. `Started` describes the state in
   which Linux starts a process, and `zones` the rights of the process.

   The file is read again and compared with the memory of the loaded program,
   so the theorem (`started`) does not depend on how it was written. -/
import LCC.ARM.Machine.Loader
import LCC.ARM.Machine.Process

namespace LCC.ARM.A32.Elf
open LCC.Smallstep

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
  let s : Segment := ⟨number f (i + 8) 4, number f (i + 4) 4, number f (i + 16) 4, number f (i + 20) 4, number f (i + 24) 4⟩
  if type = 1 then
    if s.offset + s.stored ≤ f.size ∧ s.stored ≤ s.size ∧ s.address % 4096 = s.offset % 4096 then some [s] else none
  else if type = 4 ∨ type = 0x6474e551 then some []
  else none

/-- The magic number, 32 bits, little-endian, version 1, System V. -/
def ident : List UInt8 := [0x7f, 0x45, 0x4c, 0x46, 1, 1, 1, 0]

/-- An executable file for ARM. The entry point is a multiple of four, so the
    process starts with A32 code. -/
def parse (f : ByteArray) : Option Executable :=
  let start := number f 28 4
  let count := number f 44 2
  if 52 ≤ f.size ∧ (List.range 8).map f.get! = ident ∧ number f 16 2 = 2 ∧ number f 18 2 = 40 ∧ number f 42 2 = 32 ∧
      number f 24 4 % 4 = 0 ∧ start + 32 * count ≤ f.size then
    ((List.range count).mapM fun k => header f (start + 32 * k)).map fun l => ⟨number f 24 4, l.flatten⟩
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
  fixed x := ¬ ((∃ e, parse f = some e ∧ ∃ g ∈ e.segments, g.permits 1 x) ∨ sp.toNat ≤ x.toNat + size ∧ x.toNat < sp.toNat)
  code x := ∃ e, parse f = some e ∧ ∃ g ∈ e.segments, g.permits 0 x
  readable x := (∃ e, parse f = some e ∧ ∃ g ∈ e.segments, g.permits 2 x) ∨ sp.toNat ≤ x.toNat + size ∧ x.toNat < sp.toNat

/-- The first state of a process that executes the file `f`, with at least
    `size` bytes of stack: segments in memory, control at the entry point, and
    an aligned stack pointer above the program. -/
structure Started (f : ByteArray) (size : Nat) (s : MState) : Prop where
  loaded : ∃ e, parse f = some e ∧ s.pc = BitVec.ofNat 32 e.entry ∧ ∀ g ∈ e.segments,
    g.address + g.size + size ≤ (s.x 13).toNat ∧ ∀ (x : Address) b, g.byte f x.toNat = some b → s.mem x = b
  aligned : (s.x 13).toNat % 8 = 0

/-! ## Writing -/

def bytes (n v : Nat) : List UInt8 := (List.range n).map fun k => UInt8.ofNat (v / 256 ^ k)

def programHeader (type offset address stored size flags align : Nat) : List UInt8 :=
  [type, offset, address, address, stored, size, flags, align].flatMap (bytes 4)

/-- The address of the file in memory, and the size of its headers. -/
def imageBase : Nat := 0x10000
def headerSize : Nat := 52 + 3 * 32
/-- The start-up code, and the program. -/
def entryPoint : Nat := imageBase + headerSize
def codeStart : Nat := entryPoint + 12

/-- `bl main; mov r7, #248; svc #0`. It is in memory from `entryPoint` on. -/
def startCode (main : Address) : Option (List Item) :=
  (distance (BitVec.ofNat 32 entryPoint) main).map fun d => [.inst 14 (.branch true d), .inst 14 moveNumber, .data svc]

/-- `main` returns to the second word. -/
@[reducible] def caller : Caller := ⟨BitVec.ofNat 32 (entryPoint + 4)⟩

/-- The bytes of memory from `a` on. -/
def dump (mem : Memory) (a n : Nat) (f : ByteArray) : ByteArray :=
  n.fold (fun k _ f => f.push (.ofBitVec (mem (BitVec.ofNat 32 (a + k))))) f

/-- `n` less the number of zeros at the end. -/
def withoutZeros (mem : Memory) (a : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => if mem (BitVec.ofNat 32 (a + n)) = 0 then withoutZeros mem a n else n + 1

def assemble (r : Loading) (start : List Item) : ByteArray :=
  let text := r.mid - imageBase
  let mem := r.start.mem
  let stored := withoutZeros mem r.data (r.limit - r.data)
  let start := look (storeCode ∅ (BitVec.ofNat 32 entryPoint) start)
  let head := ident ++ bytes 8 0 ++ bytes 2 2 ++ bytes 2 40 ++ bytes 4 1 ++ bytes 4 entryPoint ++ bytes 4 52 ++
    bytes 4 0 ++ bytes 4 0x05000000 ++ bytes 2 52 ++ bytes 2 32 ++ bytes 2 3 ++ bytes 2 40 ++ bytes 2 0 ++ bytes 2 0 ++
    programHeader 1 0 imageBase text text 5 0x10000 ++
    programHeader 1 text r.data stored (r.limit - r.data + 16) 6 0x10000 ++
    programHeader 0x6474e551 0 0 0 0 6 16
  dump mem r.data stored (dump mem codeStart (r.mid - codeStart) (dump start entryPoint 12 ⟨head.toArray⟩))

/-- Every address from `a` to `b` gets its byte from some segment. -/
def covers (f : ByteArray) (segments : List Segment) (mem : Memory) (a b : Nat) : Bool :=
  (List.range (b - a)).all fun k => segments.any fun s => s.byte f (a + k) == some (mem (BitVec.ofNat 32 (a + k)))

/-- One segment has the addresses from `a` to `b`, with the rights `bits`. -/
def grants (segments : List Segment) (bits : List Nat) (a b : Nat) : Bool :=
  segments.any fun s => bits.all s.flags.testBit && decide (s.address ≤ a) && decide (b ≤ s.address + s.size)

def checkFile (r : Loading) (start : List Item) (f : ByteArray) : Bool :=
  (parse f).any fun e =>
    let a := BitVec.ofNat 32 entryPoint
    let mem := look (storeCode ∅ a start)
    e.entry == entryPoint && holdsCode mem a start && covers f e.segments mem entryPoint (entryPoint + 12) &&
    covers f e.segments r.start.mem r.lo r.mid && covers f e.segments r.start.mem r.data r.limit &&
    decide (entryPoint + 12 ≤ r.lo) && decide (r.lo ≤ r.mid) && grants e.segments [0, 2] entryPoint r.mid && grants e.segments [1, 2] r.data r.limit &&
    -- Nothing can be written where the code lies.
    e.segments.all fun g => !g.flags.testBit 1 || decide (r.mid ≤ g.address) || decide (g.address + g.size ≤ entryPoint)

/-- The executable file of a loaded program. -/
def write (r : Loading) : Option ByteArray :=
  (startCode r.start.pc).bind fun start =>
    let f := assemble r start
    if checkFile r start f then some f else none

/-! ## Correctness -/

theorem distance_some {a b : Address} {d : BitVec 24} (h : distance a b = some d) : a + 8 + d.signExtend 32 <<< 2 = b := by
  unfold distance at h
  dsimp only at h
  split at h <;> cases h
  assumption

theorem returns : aligned caller.address 4 = true ∧ aligned (caller.address + 4) 4 = true := by
  have h₁ : caller.address.toNat = 65688 := by decide
  have h₂ : (caller.address + 4).toNat = 65692 := by decide
  rw [aligned, aligned, h₁, h₂]
  decide

variable {t : Target} {f : ByteArray} {r : Loading} {size : Nat} {s : MState}

theorem covers_ok {l : List Segment} {mem : Memory} {a b : Nat} (h : covers f l mem a b = true)
    (hs : ∀ g ∈ l, ∀ (x : Address) v, g.byte f x.toNat = some v → s.mem x = v) (x : Address) (lower : a ≤ x.toNat)
    (upper : x.toNat < b) : s.mem x = mem x := by
  have := List.all_eq_true.mp h (x.toNat - a) (List.mem_range.mpr (by omega))
  obtain ⟨g, hg, e⟩ := List.any_eq_true.mp this
  rw [show a + (x.toNat - a) = x.toNat by omega, beq_iff_eq, BitVec.ofNat_toNat, BitVec.setWidth_eq] at e
  exact hs g hg x _ e

theorem grants_ok {l : List Segment} {bits : List Nat} {a b : Nat} (h : grants l bits a b = true) :
    ∃ g ∈ l, b ≤ g.address + g.size ∧ ∀ bit ∈ bits, ∀ x : Address, a ≤ x.toNat → x.toNat < b → g.permits bit x := by
  obtain ⟨g, hg, h⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨flags, lower⟩, upper⟩ := h
  exact ⟨g, hg, upper, fun bit hb x h₁ h₂ => ⟨flags bit hb, by omega, by omega⟩⟩

/-- The kernel starts the file in a state from which one instruction leads to
    a state in which the program may start, and which has what is needed for
    the end of the process. -/
theorem started_launch (h : write r = some f) (started : Started f size s) :
    ∃ s', @Wrapped caller t (zones f size (s.x 13)) s s' ∧ @Launch caller (zones f size (s.x 13)) r size s' := by
  obtain ⟨start, hs, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split at h <;> cases h
  rename_i ok
  generalize assemble r start = f at ok started
  obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp hs
  obtain ⟨⟨e, he, pc, segments⟩, aligned⟩ := started
  rw [checkFile, he] at ok
  simp only [Option.any_some, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨entry, words⟩, covered⟩, code⟩, data⟩, le⟩, le'⟩, runs⟩, writes⟩, apart⟩ := ok
  rw [entry] at pc
  have stored := fun g hg => (segments g hg).2
  have words := holdsCode_ok words
  have first : (BitVec.ofNat 32 entryPoint).toNat = entryPoint := by decide
  have value : entryPoint = 65684 := by decide
  obtain ⟨g, hg, upper, exec⟩ := grants_ok runs
  obtain ⟨g', hg', upper', write⟩ := grants_ok writes
  have room := (segments g hg).1
  have room' := (segments g' hg').1
  have here : ∀ k, k < 12 → (BitVec.ofNat 32 entryPoint + BitVec.ofNat 32 k).toNat = entryPoint + k := by
    intro k hk
    rw [BitVec.toNat_add, first, BitVec.toNat_ofNat]
    omega
  have word : ∀ k x, [Item.inst 14 (.branch true d), .inst 14 moveNumber, .data svc][k]? = some x →
      BitVec.ofNat 32 (readBytes s.mem (BitVec.ofNat 32 entryPoint + BitVec.ofNat 32 (4 * k)) 4) = x.word := by
    intro k x hx
    have lt : k < 3 := (List.getElem?_eq_some_iff.mp hx).1
    rw [← words k x hx, readBytes_congr]
    intro j hj
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have := here (4 * k + j) (by omega)
    exact covers_ok covered stored _ (by omega) (by omega)
  have text : ∀ x : Address, entryPoint ≤ x.toNat → x.toNat < r.mid → (zones f size (s.x 13)).text x := by
    refine fun x h₁ h₂ => ⟨⟨e, he, g, hg, exec 0 (by simp) x h₁ h₂⟩, ?_, .inl ⟨e, he, g, hg, exec 2 (by simp) x h₁ h₂⟩⟩
    rintro (⟨e', he', g₂, hg₂, flag, h₃, h₄⟩ | ⟨h₃, -⟩)
    · cases he.symm.trans he'
      have := apart g₂ hg₂
      simp only [flag, Bool.not_true, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq] at this
      omega
    · omega
  have reach : BitVec.ofNat 32 entryPoint + 8 + d.signExtend 32 <<< 2 = r.start.pc := distance_some hd
  have second : caller.address = BitVec.ofNat 32 entryPoint + BitVec.ofNat 32 (4 * 1) := by decide
  have third : caller.address + 4 = BitVec.ofNat 32 entryPoint + BitVec.ofNat 32 (4 * 2) := by decide
  have move : BitVec.ofNat 32 (readBytes s.mem caller.address 4) = moveNumber.encode 14 := by
    rw [second]; exact word 1 _ rfl
  have call : BitVec.ofNat 32 (readBytes s.mem (caller.address + 4) 4) = svc := by
    rw [third]; exact word 2 _ rfl
  have fetched : fetch s = (Inst.branch true d).encode 14 := by
    rw [fetch, pc, ← BitVec.add_zero (BitVec.ofNat 32 entryPoint)]
    exact word 0 _ rfl
  refine ⟨{ s.setR 14 (s.pc + 4) with pc := r.start.pc }, ?_, ?_⟩
  · refine @Wrapped.mk caller t _ s _ ?_ rfl (fun k hk => ?_) (fun c i e => ?_) returns move call fun k hk => ?_
    · rw [advance_always (by rw [pc]; decide) fetched, exec_branch, ← reach, ← pc]
      rfl
    · rw [pc]
      have := here k (by omega)
      exact (text _ (by omega) (by omega)).1
    · rw [fetched, decode_encode _ (by decide)] at e
      cases e
      exact ⟨fun _ _ => rfl, .none rfl⟩
    · have e : caller.address + BitVec.ofNat 32 k = BitVec.ofNat 32 entryPoint + BitVec.ofNat 32 (4 + k) := by
        rw [BitVec.ofNat_add, ← BitVec.add_assoc]; rfl
      rw [e]
      have := here (4 + k) (by omega)
      exact text _ (by omega) (by omega)
  · refine @Launch.mk caller _ r size _ rfl ?_ aligned ?_ (covers_ok code stored) (covers_ok data stored) ⟨fun x h₁ h₂ => ?_, fun x h₁ h₂ => ⟨fun fixed => ?_, ?_⟩, fun x h₁ h₂ => ⟨fun fixed => ?_, ?_⟩⟩
    · change s.pc + 4 = _
      rw [pc]; decide
    · change _ ≤ (s.x 13).toNat
      omega
    · exact text x (by omega) h₂
    · exact fixed (.inl ⟨e, he, g', hg', write 1 (by simp) x h₁ h₂⟩)
    · exact .inl ⟨e, he, g', hg', write 2 (by simp) x h₁ h₂⟩
    · exact fixed (.inr ⟨h₁, h₂⟩)
    · exact .inr ⟨h₁, h₂⟩

/-! ## A first state exists

    `Started` is a premise of the theorems about processes. It can be met: by
    the integration lane of round 3, moved here from its audit. -/

/-- The parts of the file are at different places in memory, with room for
    `N` bytes of stack above them below the highest aligned address. No
    state is `Started` for a file whose stack does not fit like this. -/
def startable (f : ByteArray) (N : Nat) : Bool :=
  (parse f).any fun e => decide (e.segments.Pairwise fun a b =>
      a.address + a.size ≤ b.address ∨ b.address + b.size ≤ a.address) &&
    e.segments.all fun g => decide (g.address + g.size + N ≤ 2 ^ 32 - 8)

theorem segment_unique {f : ByteArray} {l : List Segment} {g : Segment} {x : Nat} {v : BitVec 8}
    (apart : l.Pairwise fun (a b : Segment) => a.address + a.size ≤ b.address ∨ b.address + b.size ≤ a.address)
    (hg : g ∈ l) (h : g.byte f x = some v) : l.findSome? (·.byte f x) = some v := by
  induction apart with
  | nil => contradiction
  | @cons a l other _ ih =>
    rw [List.findSome?_cons]
    rcases List.mem_cons.mp hg with rfl | hg
    · rw [h]
    · have : a.byte f x = none := by
        have range : ∀ (g : Segment) v, g.byte f x = some v → g.address ≤ x ∧ x < g.address + g.size := by
          intro g v h
          unfold Segment.byte at h
          split at h
          · assumption
          · contradiction
        cases h' : a.byte f x with
        | none => rfl
        | some w =>
          have := range g v h
          have := range a w h'
          rcases other g hg with o | o <;> omega
      rw [this]
      exact ih hg

/-- `Started` is not empty: there is a first state for every file with
    separate segments that end `N` bytes below the highest aligned address. -/
theorem started_exists {f : ByteArray} {N : Nat} (h : startable f N) : ∃ s, Started f N s := by
  obtain ⟨e, he, h⟩ := (Option.any_eq_true ..).mp h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  let s : MState := ⟨fun _ => BitVec.ofNat 32 (2 ^ 32 - 8), BitVec.ofNat 32 e.entry, fun _ => 0,
    ⟨false, false, false, false⟩, ⟨false, false, false, false⟩,
    fun x => (e.segments.findSome? (·.byte f x.toNat)).getD 0⟩
  refine ⟨s, ⟨e, he, rfl, fun g hg => ⟨h.2 g hg, fun x v hv => ?_⟩⟩,
    show (BitVec.ofNat 32 (2 ^ 32 - 8)).toNat % 8 = 0 by decide⟩
  change (e.segments.findSome? (·.byte f x.toNat)).getD 0 = v
  rw [segment_unique h.1 hg hv]
  rfl

/-- The bound of `startable` is needed: a file that a process can start with
    `N` bytes of stack has room for them below the highest aligned address. -/
theorem started_room {f : ByteArray} {N : Nat} {s : MState} (h : Started f N s) :
    ∃ e, parse f = some e ∧ ∀ g ∈ e.segments, g.address + g.size + N ≤ 2 ^ 32 - 8 := by
  obtain ⟨e, he, -, hg⟩ := h.loaded
  refine ⟨e, he, fun g hg' => ?_⟩
  have := (hg g hg').1
  have al := h.aligned
  have lt := (s.x 13).isLt
  omega

end LCC.ARM.A32.Elf
