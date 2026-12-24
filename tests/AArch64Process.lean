/-
  Runs an executable file in the model of the process theorems, so that the
  model can be compared with Linux on whole programs (tests/aarch64-process.py).

    aarch64-process FILE.elf STACK [INPUT [LIMIT]]

  The process starts as `Elf.Started` says, with STACK bytes of stack and
  garbage in the registers. Each step is one of `Machine.ProcessStep`: the
  rights are `Elf.zones` of the file (`allowed_iff`), an instruction is
  `Machine.advance`, and a system call is one of `Machine.Kernel`, with a kernel
  that writes every byte, reads the bytes of INPUT and answers 0 at its end.

  The bytes that the process writes go to stdout. The last line of stderr is
  `exit STATUS`, `fault at PC: REASON` where the model has no step, or `limit`
  after LIMIT steps (default 20,000,000); the number of steps follows.

  The state of the model is made of functions. The driver keeps the registers
  in arrays and the written bytes in a table, and gives the model functions
  that read them. After an instruction it copies the registers and the bytes
  at the addresses of `touches`; `exec_writes` says that no other byte changes.
-/
import LCC.AArch64.Machine.Elf
import LCC.AArch64.Machine.Process
import Std.Data.HashMap

namespace LCC.AArch64.ProcessTest
open Machine

instance (g : Elf.Segment) (bit : Nat) (x : Address) : Decidable (g.permits bit x) := by
  unfold Elf.Segment.permits; infer_instance

/-! ## Rights -/

/-- The rights `Elf.zones f N sp` for a file that `Elf.parse` reads as `e`:
    bit 0 to execute, 1 to write, 2 to read. -/
def may (e : Elf.Executable) (N : Nat) (sp : Address) (bit : Nat) (x : Address) : Bool :=
  e.segments.any (fun g => decide (g.permits bit x)) || (bit != 0 && decide (sp.toNat ≤ x.toNat + N ∧ x.toNat < sp.toNat))

variable {f : ByteArray} {e : Elf.Executable} {N : Nat} {sp x : Address} {s : MState}

theorem executable_iff (h : Elf.parse f = some e) : (Elf.zones f N sp).executable x ↔ may e N sp 0 x = true := by
  simp [Elf.zones, may, h]

theorem writable_iff (h : Elf.parse f = some e) : (Elf.zones f N sp).writable x ↔ may e N sp 1 x = true := by
  simp [Elf.zones, may, h]

theorem readable_iff (h : Elf.parse f = some e) : (Elf.zones f N sp).readable x ↔ may e N sp 2 x = true := by
  simp [Elf.zones, may, h]

def within (e : Elf.Executable) (N : Nat) (sp : Address) (t : Touch) : Bool :=
  (List.range t.size).all fun k => may e N sp (if t.write then 1 else 2) (t.address + BitVec.ofNat 64 k)

theorem within_iff (h : Elf.parse f = some e) (t : Touch) : within e N sp t = true ↔ t.within (Elf.zones f N sp) := by
  simp only [within, List.all_eq_true, List.mem_range, Touch.within]
  refine forall_congr' fun k => forall_congr' fun _ => ?_
  cases t.write
  · simpa using (readable_iff h).symm
  · simpa using (writable_iff h).symm

/-- `Allowed (Elf.zones f N sp) s`, where `i` is `decode (fetch s)`. -/
def allowed (e : Elf.Executable) (N : Nat) (sp : Address) (s : MState) (i : Option Inst) : Bool :=
  (List.range 4).all (fun k => may e N sp 0 (s.pc + BitVec.ofNat 64 k)) &&
    match i with
    | some i => (touches i s).all (within e N sp)
    | none => true

theorem allowed_iff (h : Elf.parse f = some e) : allowed e N sp s (decode (fetch s)) = true ↔ Allowed (Elf.zones f N sp) s := by
  simp only [allowed, Bool.and_eq_true, List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨code, safe⟩
    refine ⟨fun k hk => (executable_iff h).mpr (code k hk), fun i hi t ht => ?_⟩
    rw [hi] at safe
    exact (within_iff h t).mp (List.all_eq_true.mp safe t ht)
  · rintro ⟨code, safe⟩
    refine ⟨fun k hk => (executable_iff h).mp (code k hk), ?_⟩
    split
    · rename_i i hi
      exact List.all_eq_true.mpr fun t ht => (within_iff h t).mpr (safe i hi t ht)
    · rfl

/-! ## Steps -/

/-- What the process does next. -/
inductive Next where
  | instruction (s : MState) (written : List Touch)
  | write (byte : BitVec 8) (s : MState)
  | read (s : MState)
  | exit (status : BitVec 8)
  | fault (why : String)

/-- The answer of the kernel to `read`: the next byte, or 256 at the end. -/
def answer (input : Option UInt8) : Int32 :=
  match input with
  | some b => BitVec.ofNat 32 b.toNat
  | none => 256

/-- The memory after `read` with the answer `r`, as in `Kernel.read`. -/
def stored (r : Int32) (s : MState) : Memory := if r.toNat < 256 then upd s.mem (s.x 1) (r.setWidth 8) else s.mem

/-- One step of `ProcessStep (Elf.zones f N sp)`, where `input` is the next
    byte that the kernel has for `read`, if any. The states of the system
    calls are those of `Kernel.write` with the answer 1, of `Kernel.read` with
    the byte or with 256 at the end, and `Kernel.exit` ends the run. -/
def next (e : Elf.Executable) (N : Nat) (sp : Address) (input : Option UInt8) (s : MState) : Next :=
  let word := fetch s
  let i := decode word
  if !allowed e N sp s i then .fault "an access without the right"
  else if word = svc then
    if s.x 8 = 64 ∧ s.x 0 = 1 ∧ s.x 2 = 1 then
      if may e N sp 2 (s.x 1) then
        let r : Int32 := 1
        .write (s.mem (s.x 1)) { s with x := upd s.x 0 (r.signExtend 64), pc := s.pc + 4 }
      else .fault "write from a byte that the process may not read"
    else if s.x 8 = 63 ∧ s.x 0 = 0 ∧ s.x 2 = 1 then
      if may e N sp 1 (s.x 1) then
        let r := answer input
        .read { s with x := upd s.x 0 (readResult r), pc := s.pc + 4, mem := stored r s }
      else .fault "read into a byte that the process may not write"
    else if s.x 8 = 94 then .exit ((s.x 0).setWidth 8)
    else .fault s!"system call {(s.x 8).toNat}"
  else if s.pc.toNat % 4 = 0 then
    match i with
    | some i => match exec i s with
      | some s' => .instruction s' ((touches i s).filter (·.write))
      | none => .fault "an undefined instruction"
    | none => .fault "no instruction"
  else .fault "the program counter is no multiple of 4"

/-! Each result of `next` is a step of the process in the model. -/

theorem next_instruction (h : Elf.parse f = some e) {input : Option UInt8} {s' : MState} {w : List Touch}
    (hn : next e N sp input s = .instruction s' w) : ProcessStep (Elf.zones f N sp) s E0 s' := by
  simp only [next] at hn
  repeat' split at hn
  all_goals cases hn
  rename_i ok _ aligned _ _ decoded _ step
  exact .instruction ((allowed_iff h).mp (by simpa using ok)) (by simp [advance, aligned, decoded, step])

theorem next_write (h : Elf.parse f = some e) {input : Option UInt8} {s' : MState} {byte : BitVec 8}
    (hn : next e N sp input s = .write byte s') :
    byte = s.mem (s.x 1) ∧
      ProcessStep (Elf.zones f N sp) s [.Event_syscall "putchar" [.EVint ((s.mem (s.x 1)).setWidth 32)] (.EVint 1)] s' := by
  simp only [next] at hn
  repeat' split at hn
  all_goals cases hn
  rename_i ok word number buffer
  exact ⟨rfl, .service ((allowed_iff h).mp (by simpa using ok)) word
    (.write 1 number.1 number.2.1 number.2.2 ((readable_iff h).mpr buffer))⟩

theorem next_read (h : Elf.parse f = some e) {input : Option UInt8} {s' : MState}
    (hn : next e N sp input s = .read s') :
    ProcessStep (Elf.zones f N sp) s [.Event_syscall "getchar" [] (.EVint (answer input))] s' := by
  simp only [next] at hn
  repeat' split at hn
  all_goals cases hn
  rename_i ok word _ number buffer
  exact .service ((allowed_iff h).mp (by simpa using ok)) word
    (.read _ number.1 number.2.1 number.2.2 ((writable_iff h).mpr buffer))

theorem next_exit (h : Elf.parse f = some e) {input : Option UInt8} {status : BitVec 8}
    (hn : next e N sp input s = .exit status) :
    status = (s.x 0).setWidth 8 ∧ ∀ r : Int32, ProcessStep (Elf.zones f N sp) s
      [.Event_syscall "exit" [.EVint (((s.x 0).setWidth 8).setWidth 32)] (.EVint r)] { s with pc := s.pc + 4 } := by
  simp only [next] at hn
  repeat' split at hn
  all_goals cases hn
  rename_i ok word _ _ number
  exact ⟨rfl, fun r => .service ((allowed_iff h).mp (by simpa using ok)) word (.exit r number)⟩

#print axioms allowed_iff
#print axioms next_instruction
#print axioms next_write
#print axioms next_read
#print axioms next_exit

/-! ## The run -/

abbrev Table := Std.HashMap UInt64 (BitVec 8)

/-- A state without functions: the registers in arrays, and the bytes that
    were written in a table. -/
structure Fast where
  xs : Array (BitVec 64)
  ds : Array (BitVec 64)
  bytes : Table
  sp : BitVec 64
  pc : Address
  flags : Flags

/-- The state of the model that reads the arrays and the table. `base` is
    the memory at the start. -/
def Fast.state (base : Memory) (a : Fast) : MState :=
  let xs := a.xs
  let ds := a.ds
  let bytes := a.bytes
  { x := fun r => xs[r.toNat]!, sp := a.sp, pc := a.pc, d := fun r => ds[r.toNat]!, flags := a.flags
    mem := fun x => match bytes[x.toNat.toUInt64]? with
      | some b => b
      | none => base x }

/-- The numbers of the registers. A constant, since `BitVec.ofNat` is slow. -/
def registers : Array Reg := Array.ofFn fun i : Fin 32 => BitVec.ofNat 5 i

/-- `n` bytes of `s` from the address `x`. -/
def cells (s : MState) (x : Address) : Nat → List (UInt64 × BitVec 8)
  | 0 => []
  | n + 1 => (x.toNat.toUInt64, s.mem x) :: cells s (x + 1) n

/-- The registers of `s`, and the bytes of `s` at the written addresses, as
    plain data. The table changes only afterwards, when no state refers to it
    any more, so that it is updated in place. -/
def read (s : MState) (written : List (Address × Nat)) : Fast × List (UInt64 × BitVec 8) :=
  (⟨registers.map s.x, registers.map s.d, {}, s.sp, s.pc, s.flags⟩, written.flatMap fun (x, n) => cells s x n)

def store (bytes : Table) (pairs : List (UInt64 × BitVec 8)) : Table := pairs.foldl (fun t (k, b) => t.insert k b) bytes

partial def run (e : Elf.Executable) (N : Nat) (sp : Address) (base : Memory) (input : ByteArray) (limit : Nat)
    (steps position : Nat) (a : Fast) (out : ByteArray) : String × Nat × ByteArray :=
  if steps ≥ limit then ("limit", steps, out)
  else
    let given := if position < input.size then some (input.get! position) else none
    let s := a.state base
    let bytes := a.bytes
    match next e N sp given s with
    | .instruction s' written =>
      let (r, pairs) := read s' (written.map fun t => (t.address, t.size))
      run e N sp base input limit (steps + 1) position { r with bytes := store bytes pairs } out
    | .write byte s' =>
      let (r, _) := read s' []
      run e N sp base input limit (steps + 1) position { r with bytes := bytes } (out.push byte.toNat.toUInt8)
    | .read s' =>
      let (r, pairs) := read s' [(s.x 1, 1)]
      run e N sp base input limit (steps + 1) (position + 1) { r with bytes := store bytes pairs } out
    | .exit status => (s!"exit {status.toNat}", steps, out)
    | .fault why => (s!"fault at {s.pc.toNat}: {why}", steps, out)

/-- The first stack pointer: a multiple of 16 above all segments, as on Linux. -/
def top : Address := 0x7ffffff0000

def main (args : List String) : IO UInt32 := do
  let file :: stack :: rest := args | do IO.eprintln "usage: aarch64-process FILE.elf STACK [INPUT [LIMIT]]"; return 2
  let f ← IO.FS.readBinFile file
  let N := stack.toNat!
  let input ← match rest with
    | path :: _ => IO.FS.readBinFile path
    | [] => pure .empty
  let limit := match rest with
    | [_, n] => n.toNat!
    | _ => 20000000
  let some e := Elf.parse f | do IO.eprintln "no executable file for the model"; return 2
  -- `Elf.Started f N s`: the bytes of the segments, the entry point, and the stack above them.
  if !e.segments.all (fun g => g.address + g.size + N ≤ top.toNat) then IO.eprintln "the segments are not below the stack"; return 2
  let base : Memory := fun x => (e.segments.findSome? fun g => g.byte f x.toNat).getD 0
  let a : Fast := ⟨Array.ofFn fun i : Fin 32 => 0x5a5a5a5a00000000 + BitVec.ofNat 64 i,
    Array.ofFn fun i : Fin 32 => 0x7ff4dead00000000 + BitVec.ofNat 64 i, {}, top, BitVec.ofNat 64 e.entry, ⟨true, false, true, false⟩⟩
  let (verdict, steps, out) := run e N top base input limit 0 0 a .empty
  (← IO.getStdout).write out
  IO.eprintln s!"{verdict} after {steps} steps"
  return 0

end LCC.AArch64.ProcessTest

def main (args : List String) : IO UInt32 := LCC.AArch64.ProcessTest.main args
