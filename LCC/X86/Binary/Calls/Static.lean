/- A static certificate for a table of functions with stack frames. It is
   checked once per instruction, never by running the program, so neither
   recursion nor loops need fuel. Each line gives the frame size, where
   registers of the caller are saved and which still hold their value, and
   which registers and slots hold neither a stack nor a code address.
   Accesses through such an address are accesses to a variable and never
   reach the stack. Other accesses through registers are accepted on lines
   marked as guarded, where the run of the Asm has to satisfy a condition. -/
import LCC.X86.Binary.Calls.Stale
import LCC.X86.AsmexpandProof.Raw

namespace LCC.Binary.Calls

open Asm

/-- RBX, RBP and R12 to R15 belong to the caller. -/
def callee : List Reg := [3,5,12,13,14,15]

/-- What is known before an instruction. Offsets are relative to RSP. -/
structure Abs where
  /-- Bytes between RSP and the return address. -/
  frame : Nat
  /-- Slots holding the entry value of a register. -/
  saved : List (Reg × Nat)
  /-- Registers holding their entry value. -/
  kept : List Reg
  /-- RAX points just above the return address. -/
  link : Bool
  /-- The slot where that address was saved. -/
  slot : Option Nat
  /-- Registers not holding an address. -/
  plain : List Reg
  /-- Registers holding no address, or one of a variable. -/
  clean : List Reg
  /-- Slots of eight bytes without any other address. -/
  spill : List Nat
  /-- Offsets of the data whose address may be taken. -/
  area : Nat × Nat
  /-- Registers whose upper half is zero. -/
  short : List Reg := []
  /-- The flags of the machine need not be those of Asm. -/
  stale : Bool := true
  /-- Registers which hold the address of so many bytes in the data of an
      active frame: of this function or of a suspended caller. -/
  wide : List (Reg × Nat) := []
  deriving DecidableEq, Repr

def Abs.entry (given : List Reg) (brief : List Reg := []) (wide : List (Reg × Nat) := []) : Abs :=
  ⟨0,[],callee,false,none,[],given,[],(0,0),brief,true,wide⟩

/-- Every range of B is a part of a range of A, and is not empty. -/
def Abs.Covers (A B : Abs) : Prop := ∀ x ∈ B.wide, 0 < x.2 ∧ ∃ y ∈ A.wide, y.1 = x.1 ∧ x.2 ≤ y.2

instance (A B : Abs) : Decidable (A.Covers B) := by unfold Abs.Covers; infer_instance

/-- Everything B claims is among the claims of A. -/
def Abs.Entails (A B : Abs) : Prop :=
  B.frame = A.frame ∧ (∀ x ∈ B.saved, x ∈ A.saved) ∧ (∀ r ∈ B.kept, r ∈ A.kept) ∧
    (B.link = true → A.link = true) ∧ (B.slot = none ∨ B.slot = A.slot) ∧
    (∀ r ∈ B.plain, r ∈ A.plain) ∧ (∀ r ∈ B.clean, r ∈ A.clean) ∧ (∀ o ∈ B.spill, o ∈ A.spill) ∧
    B.area = A.area ∧ (∀ r ∈ B.short, r ∈ A.short) ∧ (A.stale = true → B.stale = true)

instance (A B : Abs) : Decidable (A.Entails B) := by unfold Abs.Entails; infer_instance

/-- No tracked slot is in the data area. -/
def Abs.Open (A : Abs) : Prop :=
  A.area.2 ≤ A.frame ∧ (∀ x ∈ A.saved, x.2 + 8 ≤ A.area.1 ∨ A.area.2 ≤ x.2) ∧
    (∀ o ∈ A.slot, o + 8 ≤ A.area.1 ∨ A.area.2 ≤ o) ∧ ∀ o ∈ A.spill, o + 8 ≤ A.area.1 ∨ A.area.2 ≤ o

instance (A : Abs) : Decidable A.Open := by unfold Abs.Open; infer_instance

/-- Slots lie in the frame, and only registers of the caller are tracked. -/
def Abs.Formed (A : Abs) : Prop :=
  (∀ x ∈ A.saved, x.2 + 8 ≤ A.frame) ∧ (∀ o ∈ A.slot, o + 8 ≤ A.frame) ∧
    (∀ r ∈ A.kept, r ∈ callee) ∧ A.frame < 2147483648 ∧ (∀ o ∈ A.spill, o + 8 ≤ A.frame) ∧ A.Open

instance (A : Abs) : Decidable A.Formed := by unfold Abs.Formed; infer_instance

/-- A range of the frame disjoint from all tracked slots. -/
def Abs.Clear (A : Abs) (o n : Nat) : Prop :=
  o + n ≤ A.frame ∧ (∀ x ∈ A.saved, o + n ≤ x.2 ∨ x.2 + 8 ≤ o) ∧
    ∀ p ∈ A.slot, o + n ≤ p ∨ p + 8 ≤ o

instance (A : Abs) (o n : Nat) : Decidable (A.Clear o n) := by unfold Abs.Clear; infer_instance

structure Line where
  instr : Asm.Instruction
  /-- Nothing is claimed for code that control does not reach. -/
  abs : Option Abs
  /-- Offset in the function body of the first machine instruction. -/
  pc : Nat
  /-- Offsets of all machine instructions of this line. -/
  emits : List Nat
  /-- The run has to satisfy a condition before this line. -/
  guard : Bool := false
  /-- Line and the next one copy bytes: one step of `Raw.semantics`, with the
      machine instructions of both. Control does not reach the next line. -/
  mark : Bool := false

/-- Conversions between floating-point and unsigned 64-bit numbers. Their
    code is a part of the image and comes from the compiler's library, which
    is written in assembly language. The numbers are distances to constants. -/
inductive Helper where
  | utod | utof
  | dtou (compare sub add : Int)
  deriving DecidableEq, Repr

/-- An external function, and the link-time address where calls to it go. -/
structure Import where
  id : Ident
  block : LCC.Block
  addr : Nat
  name : String
  sig : Signature
  /-- The function is this one, and its code is at the address. -/
  helper : Option Helper := none
  deriving DecidableEq

/-- Among functions without code in the image, `malloc` and `free` are special. -/
def Import.ef (x : Import) : ExternalFunction :=
  if x.helper.isSome then .EF_runtime x.name x.sig else
    if x.name = "malloc" then .EF_malloc else if x.name = "free" then .EF_free else .EF_external x.name x.sig

/-- What a function guarantees about RAX on return. -/
structure Yield where
  /-- It holds no address of the stack and no return address. -/
  clean : Bool := false
  /-- Its upper half is zero. -/
  short : Bool := false
  deriving DecidableEq, Repr

/-- The second guarantee includes the first. -/
def Yield.Within (x y : Yield) : Prop := (x.clean = true → y.clean = true) ∧ (x.short = true → y.short = true)

instance (x y : Yield) : Decidable (x.Within y) := by unfold Yield.Within; infer_instance

theorem Yield.Within.refl (x : Yield) : x.Within x := ⟨id,id⟩

/-- External functions return numbers, and the ABI leaves the upper half of
    32-bit results open. -/
def Yield.outside : Yield := ⟨true,false⟩

/-- What is known about the result of an external function. `malloc` returns
    a new block, but another function may return an address in the stack that
    it got as an argument. -/
def Import.result (x : Import) : Yield := if x.sig.sig_res = .Xptr ∧ x.name ≠ "malloc" then {} else .outside

theorem Import.result_short (x : Import) : x.result.short = false := by
  unfold Import.result
  split <;> rfl

/-- The facts at a return support the guarantee. -/
def Yield.Kept (y : Yield) (A : Abs) : Prop :=
  (y.clean = true → (0 : Reg) ∈ A.clean) ∧ (y.short = true → (0 : Reg) ∈ A.short)

instance (y : Yield) (A : Abs) : Decidable (y.Kept A) := by unfold Yield.Kept; infer_instance

structure Fn where
  id : Ident
  block : LCC.Block
  /-- Link-time address and bytes of the whole symbol. -/
  addr : Nat
  body : Bytes
  /-- Bytes of stack arguments read by the function. -/
  args : Nat
  /-- Registers promised clean by every caller. -/
  given : List Reg
  result : Yield
  lines : List Line
  /-- Some instruction contains the link-time address of a symbol. -/
  fixed : Bool := false
  /-- External functions which it may call. -/
  imports : List Import := []
  /-- Read-only constants which belong to no variable, by link-time address. -/
  pool : List (Nat × Bytes) := []
  /-- Registers whose upper halves are zero at every call. -/
  brief : List Reg := []
  /-- Registers which at every call hold the address of so many bytes in the
      data of an active frame. -/
  wide : List (Reg × Nat) := []

/-- Bytes which never change. -/
def Fn.texts (f : Fn) : List (Nat × Bytes) := (f.addr,f.body) :: f.pool

theorem Fn.main_text (f : Fn) : (f.addr,f.body) ∈ f.texts := .head _

/-- Initial contents of a variable: one byte, or eight bytes which hold the
    loaded address of something at the given link-time address. -/
inductive Piece where
  | byte (x : Nat)
  | word (a : Nat)
  deriving DecidableEq, Repr

def Piece.size : Piece → Nat
  | .byte _ => 1
  | .word _ => 8

def Piece.load (bias : Nat) : Piece → Bytes
  | .byte x => [x]
  | .word a => digits 8 (bias + a)

/-- A global variable: initializer, link-time address and contents. -/
structure Var where
  id : Ident
  block : LCC.Block
  addr : Nat
  init : List InitData
  pieces : List Piece
  /-- A constant which shares bytes with another one, as the linker merges
      strings. Then two blocks of Asm memory have common addresses. -/
  shared : Bool := false

/-- Whether the block is such a constant. -/
def joined (V : List Var) (b : LCC.Block) : Bool := V.any fun v => decide (v.block = b) && v.shared
def Var.size (v : Var) : Nat := (v.pieces.map Piece.size).sum

/-- The bytes at program start. -/
def Var.load (v : Var) (bias : Nat) : Bytes := v.pieces.flatMap (Piece.load bias)

theorem Piece.load_length (p : Piece) (bias : Nat) : (p.load bias).length = p.size := by
  cases p
  · rfl
  · exact digits_length ..

@[simp] theorem Var.load_length (v : Var) (bias : Nat) : (v.load bias).length = v.size := by
  unfold Var.load Var.size
  rw [List.length_flatMap]
  congr 1
  exact List.map_congr_left fun p _ => p.load_length bias

/-- No part is an address, so that the bytes do not depend on the load bias. -/
def Var.flat (v : Var) : Bool := v.pieces.all fun | .byte _ => true | .word _ => false

/-- Two constants have the same bytes at common addresses. -/
def Var.meets (v v' : Var) : Bool :=
  v.flat && v'.flat && (List.range v.size).all fun i =>
    decide (v.addr + i < v'.addr ∨ v'.addr + v'.size ≤ v.addr + i ∨
      (v.load 0)[i]? = (v'.load 0)[v.addr + i - v'.addr]?)

theorem Var.flat_load {v : Var} (h : v.flat = true) (bias : Nat) : v.load bias = v.load 0 := by
  unfold Var.load
  rw [List.flatMap_def, List.flatMap_def]
  refine congrArg List.flatten (List.map_congr_left fun p hp => ?_)
  have := List.all_eq_true.mp h p hp
  cases p with
  | byte => rfl
  | word => exact nomatch this

theorem Var.meets_get {v v' : Var} (h : v.meets v' = true) (bias : Nat) {a : Nat} (h1 : v.addr ≤ a)
    (h2 : a < v.addr + v.size) (h1' : v'.addr ≤ a) (h2' : a < v'.addr + v'.size) :
    (v.load bias)[a - v.addr]? = (v'.load bias)[a - v'.addr]? := by
  obtain ⟨hf,h⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hf,hf'⟩ := Bool.and_eq_true_iff.mp hf
  have := of_decide_eq_true (List.all_eq_true.mp h (a - v.addr) (List.mem_range.mpr (by omega)))
  rw [flat_load hf, flat_load hf']
  rcases this with h | h | h
  · omega
  · omega
  · rwa [show v.addr + (a - v.addr) = a by omega] at h

def Fn.code (f : Fn) : Asm.code := f.lines.map Line.instr

/-- Decode from the bytes of the linked image. -/
def Fn.fetch (f : Fn) (pc : Nat) : Option Instruction := decode.run ((f.body.drop pc).take 15)

/-- Instructions and their positions. -/
def Helper.code : Helper → List (Nat × Instruction)
  | .dtou a b c =>
    [(0,⟨8,.constantV none 0 a⟩),(8,⟨2,.jmp (some 3) 6⟩),
      (10,⟨5,.vector (.toInt true true 0 0)⟩),(15,⟨1,.ret⟩),
      (16,⟨8,.constantV (some .sub) 0 b⟩),(24,⟨5,.vector (.toInt true true 0 0)⟩),
      (29,⟨7,.constant (some .add) 0 c⟩),(36,⟨1,.ret⟩)]
  | k =>
    let double := decide (k = .utod)
    [(0,⟨3,.alu true .test 7 (.reg 7)⟩),(3,⟨2,.jmp (some 8) 10⟩),
      (5,⟨4,.vector (.xor 0 0)⟩),(9,⟨5,.vector (.ofInt double true 0 7)⟩),(14,⟨1,.ret⟩),
      (15,⟨3,.mov true 0 7⟩),(18,⟨3,.shift true .shr 0 (.imm 1)⟩),(21,⟨4,.alu true .and 7 (.imm 1)⟩),
      (25,⟨3,.alu true .or 0 (.reg 7)⟩),(28,⟨4,.vector (.xor 0 0)⟩),(32,⟨5,.vector (.ofInt double true 0 0)⟩),
      (37,⟨4,.vector (.arith double .add 0 0)⟩),(41,⟨1,.ret⟩)]

/-- Addresses and contents of the constants. -/
def Helper.words (addr : Nat) : Helper → List (Int × Nat)
  | .dtou a b c => [(addr+8+a,0x43e0000000000000),(addr+24+b,0x43e0000000000000),(addr+36+c,0x8000000000000000)]
  | _ => []

def Helper.name : Helper → String
  | .utod => "__compcert_i64_utod"
  | .utof => "__compcert_i64_utof"
  | .dtou .. => "__compcert_i64_dtou"

def Helper.sig : Helper → Signature
  | .utod => ⟨[.Xlong],.Xfloat,cc_default⟩
  | .utof => ⟨[.Xlong],.Xsingle,cc_default⟩
  | .dtou .. => ⟨[.Xfloat],.Xlong,cc_default⟩

/-- A text at the address of an external function, as a function. -/
def Fn.leaf (f : Fn) (x : Import) (body : Bytes) : Fn := { f with addr := x.addr, body := body }

/-- The text of the image at the address is the code of this function, with
    its constants. -/
def Helper.Sound (k : Helper) (f : Fn) (x : Import) : Prop :=
  x.name = k.name ∧ x.sig = k.sig ∧
    (∃ c ∈ f.pool, c.1 = x.addr ∧ ∀ l ∈ k.code, (f.leaf x c.2).fetch l.1 = some l.2) ∧
    ∀ w ∈ k.words x.addr, ∃ c ∈ f.pool, (c.1 : Int) = w.1 ∧ c.2 = digits 8 w.2

instance (k : Helper) (f : Fn) (x : Import) : Decidable (k.Sound f x) := by unfold Helper.Sound; infer_instance

/-- An instruction is the wanted operation. A 64-bit immediate may be in the
    pool, and `next` is the position after the instruction. -/
def Fn.means (f : Fn) (next : Nat) (op want : Op) : Bool :=
  decide (op = want) || match op with
    | .constant _ _ disp => f.pool.any fun c => decide ((f.addr : Int) + next + disp = c.1 ∧ 8 ≤ c.2.length ∧
        op.fill (BitVec.ofNat 64 (unsigned ((c.2.take 8).map (· % 256)))) = want)
    | _ => false

/-- The given operations are found one after the other. -/
def Fn.follows (f : Fn) : List Op → Nat → Option (List Nat × Nat)
  | [], pc => some ([],pc)
  | op :: ops, pc =>
    match f.fetch pc with
    | some i => if f.means (pc+i.size) i.op op then (f.follows ops (pc+i.size)).map fun p => (pc :: p.1,p.2) else none
    | none => none

/-- Control may reach line k with these facts and this address. -/
def Fn.Reaches (f : Fn) (k : Nat) (A : Abs) (pc : Int) : Prop :=
  ∃ l B, f.lines[k]? = some l ∧ l.abs = some B ∧ (l.pc : Int) = pc ∧ A.Entails B ∧ B.wide = []

def Fn.reaches (f : Fn) (k : Nat) (A : Abs) (pc : Int) : Bool :=
  match f.lines[k]? with
  | some ⟨_,some B,p,_,_,_⟩ => decide ((p : Int) = pc ∧ A.Entails B ∧ B.wide = [])
  | _ => false

theorem Fn.reaches_sound {f : Fn} {k A pc} (h : f.reaches k A pc = true) : f.Reaches k A pc := by
  unfold Fn.reaches at h
  split at h
  next hl => exact ⟨_,_,hl,rfl,of_decide_eq_true h⟩
  next => contradiction

/-- The same, where the line may keep ranges of data which A has. `Reaches`
    is for instructions after which no such range is claimed. -/
def Fn.Flows (f : Fn) (k : Nat) (A : Abs) (pc : Int) : Prop :=
  ∃ l B, f.lines[k]? = some l ∧ l.abs = some B ∧ (l.pc : Int) = pc ∧ A.Entails B ∧ A.Covers B

def Fn.flows (f : Fn) (k : Nat) (A : Abs) (pc : Int) : Bool :=
  match f.lines[k]? with
  | some ⟨_,some B,p,_,_,_⟩ => decide ((p : Int) = pc ∧ A.Entails B ∧ A.Covers B)
  | _ => false

theorem Fn.flows_sound {f : Fn} {k A pc} (h : f.flows k A pc = true) : f.Flows k A pc := by
  unfold Fn.flows at h
  split at h
  next hl => exact ⟨_,_,hl,rfl,of_decide_eq_true h⟩
  next => contradiction

/-! ## Transfer -/

/-- The address just above the return address, as computed by a prologue. -/
def Abs.links (A : Abs) : Asm.Instruction → Bool
  | .Pleaq .RAX (.Addrmode (some .RSP) none (.inl d)) => decide (d = A.frame + 8)
  | _ => false

/-- Registers which get a result that is never an address. -/
def integral : Asm.Instruction → List Ireg
  | .Pmovl_ri d _ | .Pmovq_ri d _ | .Pmovsl_rr d _ | .Pmovzl_rr d _ | .Pmovzb_rr d _
  | .Pmovsb_rr d _ | .Pmovzw_rr d _ | .Pmovsw_rr d _ | .Pmovls_rr d
  | .Pleal d _ | .Paddl_ri d _ | .Psubl_rr d _ | .Pnegl d | .Pnotl d
  | .Pimull_rr d _ | .Pimulq_rr d _ | .Pimull_ri d _ | .Pimulq_ri d _
  | .Pxorl_r d | .Pxorq_r d | .Psall_rcl d | .Psalq_rcl d | .Pshrl_rcl d | .Pshrq_rcl d
  | .Psarl_rcl d | .Psarq_rcl d | .Psalq_ri d _ | .Pshrq_ri d _ | .Psarq_ri d _
  | .Psall_ri d _ | .Pshrl_ri d _ | .Psarl_ri d _ | .Prorl_ri d _ | .Prorq_ri d _
  | .Pandl_ri d _ | .Pandl_rr d _ | .Porl_ri d _ | .Porl_rr d _ | .Pxorl_ri d _ | .Pxorl_rr d _
  | .Pandq_ri d _ | .Pandq_rr d _ | .Porq_ri d _ | .Porq_rr d _ | .Pxorq_ri d _ | .Pxorq_rr d _
  | .Pbswap32 d | .Pbswap64 d | .Pnegq d | .Pnotq d | .Psetcc _ d | .Pshld_ri d _ _
  | .Pcvttsd2si_rf d _ | .Pcvttsd2sl_rf d _ | .Pcvttss2si_rf d _ | .Pcvttss2sl_rf d _ => [d]
  | .Pcltd | .Pcqto => [.RDX]
  | .Pimull_r _ | .Pimulq_r _ | .Pmull_r _ | .Pmulq_r _
  | .Pdivl _ | .Pdivq _ | .Pidivl _ | .Pidivq _ => [.RAX,.RDX]
  | _ => []

/-- Registers taking part in an address. -/
def parts : Addrmode → List Ireg
  | .Addrmode b x _ => b.toList ++ x.toList.map Prod.fst

/-- Instructions whose result points where one of their operands points. -/
def derived : Asm.Instruction → Option (Ireg × List Ireg)
  | .Pmov_rr d s => some (d,[s])
  | .Pleaq d (.Addrmode b x (.inl n)) => some (d,parts (.Addrmode b x (.inl n)))
  | .Paddq_ri d _ | .Psubq_ri d _ | .Psubq_rr d _ => some (d,[d])
  | .Pcmov _ d s => some (d,[d,s])
  | _ => none

/-- Ranges of data whose address an instruction computes: an address in the
    data of the frame, or a copy of such an address. -/
def Abs.aims (A : Abs) : Asm.Instruction → List (Reg × Nat)
  | .Pleaq d (.Addrmode (some .RSP) none (.inl (.ofNat c))) =>
    if A.area.1 ≤ c ∧ c < A.area.2 then [(num d,A.area.2 - c)] else []
  | .Pmov_rr d s => (A.wide.filter fun x => decide (x.1 = num s)).map fun x => (num d,x.2)
  | _ => []

def Abs.after (A : Abs) (i : Asm.Instruction) (ops : List Op) : Abs :=
  let t := touched i ops
  let ints := (integral i).map num
  { A with
    wide := A.aims i ++ A.wide.filter (·.1 ∉ t)
    kept := A.kept.filter (· ∉ t)
    link := A.links i || (A.link && decide ((0 : Reg) ∉ t))
    plain := ints ++ ((derived i).filter fun x => decide (∀ r ∈ x.2, num r ∈ A.plain)).toList.map (num ·.1) ++
      A.plain.filter (· ∉ t)
    clean := ints ++ ((derived i).filter fun x => decide (∀ r ∈ x.2, num r ∈ A.clean)).toList.map (num ·.1) ++
      A.clean.filter (· ∉ t)
    short := ops.foldl Op.short A.short
    stale := A.stale && retains i }

/-- Access through RSP at the given offset, or in the caller's frame. -/
def Abs.loaded (A : Abs) (ch : MemoryChunk) (d : Ireg) (o : Option Nat) : Abs :=
  let other (rs : List Reg) := rs.filter (· ≠ num d)
  { A with
    kept := if ch = .Many64 ∧ ∃ x ∈ A.saved, x.1 = num d ∧ some x.2 = o then num d :: A.kept else other A.kept
    link := if d = .RAX then decide (ch = .Mint64 ∧ o.isSome ∧ A.slot = o) else A.link
    plain := (if small ch then [num d] else []) ++ other A.plain
    clean := (if small ch ∨ ∃ p ∈ A.spill, some p = o then [num d] else []) ++ other A.clean
    short := (if (piece ch).1 ≠ .b8 then [num d] else []) ++ other A.short
    stale := false
    wide := A.wide.filter (·.1 ≠ num d) }

/-- Access to a variable, or its address. -/
def Abs.fetched (A : Abs) (ch : MemoryChunk) (d : Ireg) : Abs :=
  let other (rs : List Reg) := rs.filter (· ≠ num d)
  { A with
    kept := other A.kept
    link := A.link && decide (d ≠ .RAX)
    plain := (if small ch then [num d] else []) ++ other A.plain
    clean := num d :: other A.clean
    short := (if (piece ch).1 ≠ .b8 then [num d] else []) ++ other A.short
    stale := false
    wide := A.wide.filter (·.1 ≠ num d) }

/-- The address of a variable, by an instruction which keeps the flags. -/
def Abs.located (A : Abs) (d : Ireg) : Abs := { A.fetched .Mint64 d with stale := A.stale }

def Abs.stored (A : Abs) (ch : MemoryChunk) (r : Ireg) (o : Nat) : Abs :=
  { A with
    saved := if ch = .Many64 ∧ num r ∈ A.kept then (num r,o) :: A.saved else A.saved
    slot := if ch = .Mint64 ∧ r = .RAX ∧ A.link = true ∧ A.slot = none then some o else A.slot
    spill := if small ch then A.spill else if num r ∈ A.clean then o :: A.spill
      else A.spill.filter fun p => decide (o + 8 ≤ p ∨ p + 8 ≤ o)
    stale := false }

/-- After a store of a value about which nothing is known. -/
def Abs.spilled (A : Abs) (ch : MemoryChunk) (o : Nat) : Abs :=
  { A with
    spill := if small ch then A.spill else A.spill.filter fun p => decide (o + 8 ≤ p ∨ p + 8 ≤ o)
    stale := false }

/-- After a load or store which leaves all other facts. -/
def Abs.fresh (A : Abs) : Abs := { A with stale := false }

/-- After a call only the registers of the caller are known, and RAX if the
    callee promises it. -/
def Abs.called (A : Abs) (result : Yield) : Abs :=
  { A with
    link := false
    plain := A.plain.filter (· ∈ callee)
    clean := (if result.clean = true then [0] else []) ++ A.clean.filter (· ∈ callee)
    short := (if result.short = true then [0] else []) ++ A.short.filter (· ∈ callee)
    stale := true
    wide := [] }

/-- After the frame is given back. -/
def Abs.released (A : Abs) : Abs :=
  { A with frame := 0, saved := [], slot := none, spill := [], area := (0,0), stale := false, wide := [] }

/-- After a jump table, which uses RAX and RDX. -/
def Abs.tabled (A : Abs) : Abs :=
  { A with
    link := false
    plain := A.plain.filter fun r => decide (r ≠ 0 ∧ r ≠ 2)
    clean := A.clean.filter fun r => decide (r ≠ 0 ∧ r ≠ 2)
    short := A.short.filter fun r => decide (r ≠ 0 ∧ r ≠ 2)
    stale := true
    wide := [] }

/-- After a string move, which uses RCX, RSI and RDI. REP leaves zero in RCX. -/
def Abs.moved (A : Abs) (rep : Bool) : Abs :=
  let other (rs : List Reg) := (if rep then [1] else []) ++ rs.filter fun r => decide (r ≠ 1 ∧ r ≠ 6 ∧ r ≠ 7)
  { A with
    plain := other A.plain
    clean := other A.clean
    short := other A.short
    wide := [] }

/-- The offset of an operand of the form `o(%rsp)`. -/
def own : Addrmode → Option Nat
  | .Addrmode (some .RSP) none (.inl (.ofNat o)) => some o
  | _ => none

theorem own_inv {a o} (h : own a = some o) : a = .Addrmode (some .RSP) none (.inl (o : Int)) := by
  unfold own at h
  split at h
  · cases h; rfl
  · contradiction

/-- An address in a variable. -/
def Abs.Known (A : Abs) (a : Addrmode) : Prop := ∀ r ∈ parts a, num r ∈ A.clean

instance (A : Abs) (a : Addrmode) : Decidable (A.Known a) := by unfold Abs.Known; infer_instance

/-- The n bytes at an operand lie in the data to which its register points. -/
def Abs.Aimed (A : Abs) (n : Nat) : Addrmode → Prop
  | .Addrmode (some r) none (.inl (.ofNat c)) => ∃ x ∈ A.wide, x.1 = num r ∧ c + n ≤ x.2
  | _ => False

instance (A : Abs) (n : Nat) (a : Addrmode) : Decidable (A.Aimed n a) := by unfold Abs.Aimed; split <;> infer_instance

/-- The frame has the n bytes at an operand, or a variable has them, or the
    data of an active frame. -/
def Abs.Sourced (A : Abs) (n : Nat) (a : Addrmode) : Prop :=
  (∃ o ∈ own a, o + n ≤ A.frame) ∨ A.Known a ∨ A.Aimed n a

/-- A range of the frame which may be overwritten. -/
def Abs.target (A : Abs) (n : Nat) (b : Addrmode) : Option Nat := (own b).filter fun o => decide (A.Clear o n)

/-- The n bytes at b may be overwritten with those at a. Variables get those
    of variables only. -/
def Abs.Targeted (A : Abs) (n : Nat) (a b : Addrmode) : Prop :=
  (A.target n b).isSome = true ∨ A.Known a ∧ A.Known b ∨ A.Aimed n b

instance (A : Abs) (n : Nat) (a : Addrmode) : Decidable (A.Sourced n a) := by unfold Abs.Sourced; infer_instance

instance (A : Abs) (n : Nat) (a b : Addrmode) : Decidable (A.Targeted n a b) := by
  unfold Abs.Targeted; infer_instance

/-- After n bytes were loaded into a register. They need not be a value. -/
def Abs.passed (A : Abs) (r : Ireg) (n : Size) : Abs :=
  let other (rs : List Reg) := rs.filter (· ≠ num r)
  { A with
    kept := other A.kept
    link := A.link && decide (r ≠ .RAX)
    plain := num r :: other A.plain
    clean := num r :: other A.clean
    short := if n = .b8 then other A.short else if n = .b4 then num r :: other A.short else A.short
    wide := A.wide.filter (·.1 ≠ num r) }

/-- After n bytes were overwritten. `known` ones are from a variable. -/
def Abs.covered (A : Abs) (n : Nat) (target : Option Nat) (known : Bool) : Abs :=
  match target with
  | none => A
  | some o => { A with
      spill := (if known ∧ n = 8 then [o] else []) ++ A.spill.filter fun p => decide (o + n ≤ p ∨ p + 8 ≤ o) }

/-- After a load of n bytes at a, and a store of them at b. -/
def Abs.through (A : Abs) (r : Ireg) (n : Size) (a b : Addrmode) : Abs :=
  let B := (A.passed r n).covered n.bytes (A.target n.bytes b) (decide (A.Known a))
  { B with wide := if (A.target n.bytes b).isSome then B.wide else [] }

/-- String moves, with REP or not, and the size of an element. -/
def strings : Asm.Instruction → Option (Bool × Size)
  | .Prep_movsl => some (true,.b4)
  | .Pmovsw => some (false,.b2)
  | .Pmovsb => some (false,.b1)
  | _ => none

inductive Access where
  | load (d : Ireg) (ch : MemoryChunk)
  | store (r : Ireg) (ch : MemoryChunk)

def access : Asm.Instruction → Option (Access × Addrmode)
  | .Pmovl_rm d a => some (.load d .Mint32,a)
  | .Pmovq_rm d a => some (.load d .Mint64,a)
  | .Pmov_rm_a d a => some (.load d .Many64,a)
  | .Pmovzb_rm d a => some (.load d .Mint8unsigned,a)
  | .Pmovsb_rm d a => some (.load d .Mint8signed,a)
  | .Pmovzw_rm d a => some (.load d .Mint16unsigned,a)
  | .Pmovsw_rm d a => some (.load d .Mint16signed,a)
  | .Pmovb_mr a r => some (.store r .Mint8unsigned,a)
  | .Pmovw_mr a r => some (.store r .Mint16unsigned,a)
  | .Pmovl_mr a r => some (.store r .Mint32,a)
  | .Pmovq_mr a r => some (.store r .Mint64,a)
  | .Pmov_mr_a a r => some (.store r .Many64,a)
  | _ => none

/-- The same for vector registers. The flag marks a load. -/
def accessV : Asm.Instruction → Option (Bool × Freg × MemoryChunk × Addrmode)
  | .Pmovsd_fm d a => some (true,d,.Mfloat64,a)
  | .Pmovss_fm d a => some (true,d,.Mfloat32,a)
  | .Pmovsd_fm_a d a => some (true,d,.Many64,a)
  | .Pmovsd_mf a r => some (false,r,.Mfloat64,a)
  | .Pmovss_mf a r => some (false,r,.Mfloat32,a)
  | .Pmovsd_mf_a a r => some (false,r,.Many64,a)
  | _ => none

def moveV (load : Bool) (ch : MemoryChunk) (r : Freg) : Move :=
  if load then .loadV (piece ch).1 (fnum r) else .storeV (piece ch).1 (fnum r)

/-- Instructions with a constant operand in memory: the machine form, and
    how many bytes of the operand matter, with their value. -/
def pooled : Asm.Instruction → Option (Move × Size × Word)
  | .Pmovsd_fi d x => some (.loadV .b8 (fnum d),.b8,Float.to_bits x)
  | .Pmovss_fi d x => some (.loadV .b4 (fnum d),.b4,(Float32'.to_bits x).setWidth 64)
  | .Pnegd d => some (.mask true (fnum d),.b8,0x8000000000000000)
  | .Pabsd d => some (.mask false (fnum d),.b8,0x7fffffffffffffff)
  | .Pnegs d => some (.mask true (fnum d),.b4,0x80000000)
  | .Pabss d => some (.mask false (fnum d),.b4,0x7fffffff)
  | _ => none

/-- Calls and jumps through a register. The flag marks a jump. -/
def indirect : Asm.Instruction → Option (Ireg × Bool)
  | .Pcall_r r _ => some (r,false)
  | .Pjmp_r r _ => some (r,true)
  | _ => none

/-- The machine forms of loads and stores through registers. -/
def loadOp (ch : MemoryChunk) (d : Reg) (x : Address) : Op :=
  match ch with
  | .Mint32 => .load false d x
  | .Mint64 | .Many64 => .load true d x
  | _ => .move (.load (piece ch).1 (piece ch).2 d) x

def storeOp (ch : MemoryChunk) (x : Address) (r : Reg) : Op :=
  match ch with
  | .Mint32 => .store false x r
  | .Mint64 | .Many64 => .store true x r
  | _ => .move (.store (piece ch).1 r) x

/-- The facts at a call support what the function assumes about registers. -/
def Meets (g : Fn) (A : Abs) : Prop :=
  (∀ r ∈ g.given, r ∈ A.clean) ∧ (∀ r ∈ g.brief, r ∈ A.short) ∧
    ∀ x ∈ g.wide, 0 < x.2 ∧ x.1 ≠ rsp ∧ ∃ y ∈ A.wide, y.1 = x.1 ∧ x.2 ≤ y.2

instance (g : Fn) (A : Abs) : Decidable (Meets g A) := by unfold Meets; infer_instance

/-- A direct transfer from the end `pc` of an instruction to a function. -/
def Target (f g : Fn) (pc : Nat) (disp : Int) (args : Nat) (A : Abs) : Prop :=
  (f.addr : Int) + pc + disp = g.addr ∧ g.args ≤ args ∧ Meets g A

instance (f g : Fn) (pc : Nat) (disp : Int) (args : Nat) (A : Abs) : Decidable (Target f g pc disp args A) := by
  unfold Target; infer_instance

/-- A direct transfer to an external function. -/
def Leaves (f : Fn) (x : Import) (pc : Nat) (disp : Int) : Prop := (f.addr : Int) + pc + disp = x.addr

instance (f : Fn) (x : Import) (pc : Nat) (disp : Int) : Decidable (Leaves f x pc disp) := by
  unfold Leaves; infer_instance

/-- The link-time address of a variable or function. -/
def Named (T : List Fn) (V : List Var) (id : Ident) (a : Nat) : Prop :=
  (∃ v ∈ V, v.id = id ∧ v.addr = a) ∨ ∃ g ∈ T, g.id = id ∧ g.addr = a

def named (T : List Fn) (V : List Var) (id : Ident) : Option Nat :=
  match V.find? fun v => decide (v.id = id) with
  | some v => some v.addr
  | none => (T.find? fun g => decide (g.id = id)).map Fn.addr

theorem named_sound {T V id a} (h : named T V id = some a) : Named T V id a := by
  unfold named at h
  split at h
  · next v hv =>
    have hb := List.find?_some (p := fun v : Var => decide (v.id = id)) hv
    exact .inl ⟨v,List.mem_of_find?_eq_some hv,of_decide_eq_true hb,Option.some.inj h⟩
  · obtain ⟨g,hg,he⟩ := Option.map_eq_some_iff.mp h
    have hb := List.find?_some (p := fun g : Fn => decide (g.id = id)) hg
    exact .inr ⟨g,List.mem_of_find?_eq_some hg,of_decide_eq_true hb,he⟩

/-- A RIP-relative operand of an instruction ending at `pc` denotes the
    given offset from a symbol. -/
def Refers (T : List Fn) (V : List Var) (f : Fn) (id : Ident) (o : Ptrofs) (pc : Nat) (disp : Int) : Prop :=
  ∃ a, Named T V id a ∧ BitVec.ofInt 64 ((f.addr : Int) + pc + disp) = BitVec.ofNat 64 a + o

def refers (T : List Fn) (V : List Var) (f : Fn) (id : Ident) (o : Ptrofs) (pc : Nat) (disp : Int) : Bool :=
  match named T V id with
  | some a => decide (BitVec.ofInt 64 ((f.addr : Int) + pc + disp) = BitVec.ofNat 64 a + o)
  | none => false

theorem refers_sound {T V f id o pc disp} (h : refers T V f id o pc disp = true) :
    Refers T V f id o pc disp := by
  unfold refers at h
  split at h
  · next a ha => exact ⟨a,named_sound ha,of_decide_eq_true h⟩
  · contradiction

/-- Accesses to memory refer to variables only. -/
theorem Refers.variable {T V f id o pc disp} (h : Refers [] V f id o pc disp) : Refers T V f id o pc disp := by
  obtain ⟨a,ha,he⟩ := h
  exact ⟨a,.inl (ha.resolve_right fun ⟨_,h,_⟩ => nomatch h),he⟩

/-- Evidence that the address of an operand is in a variable. -/
inductive Global (T : List Fn) (V : List Var) (f : Fn) (A : Abs) (next : Nat) (m : Move) : Addrmode → Op → Prop
  | data {a x} (place : address a = some x) (clean : ∀ r ∈ parts a, num r ∈ A.clean) :
      Global T V f A next m a (.move m x)
  | symbol {id o disp} (place : Refers T V f id o next disp) :
      Global T V f A next m (.Addrmode none none (.inr (id,o))) (.rip m disp)

/-- An operation on the memory at an operand, by an instruction which ends at
    `next`. -/
inductive Operand (T : List Fn) (V : List Var) (f : Fn) (next : Nat) (m : Move) : Addrmode → Op → Prop
  | direct {a x} (place : address a = some x) : Operand T V f next m a (m.at x)
  | symbol {id o disp} (place : Refers T V f id o next disp) :
      Operand T V f next m (.Addrmode none none (.inr (id,o))) (.rip m disp)

/-- Evidence that n bytes at an operand can be read: in the frame, in the
    arguments of the function, or in a variable. -/
inductive Local (T : List Fn) (V : List Var) (f : Fn) (A : Abs) (next : Nat) (n : Nat) (m : Move) : Addrmode → Op → Prop
  | own {o : Nat} (inside : o + n ≤ A.frame) :
      Local T V f A next n m (.Addrmode (some .RSP) none (.inl o)) (.move m ⟨some rsp,none,o⟩)
  | argument {o : Nat} (linked : A.link = true) (inside : o + n ≤ f.args) :
      Local T V f A next n m (.Addrmode (some .RAX) none (.inl o)) (.move m ⟨some 0,none,o⟩)
  | global {a op} (h : Global T V f A next m a op) : Local T V f A next n m a op

/-- The operand of an instruction ending at `next` is a constant. -/
def Holds (f : Fn) (next : Nat) (disp : Int) (n : Nat) (x : Word) : Prop :=
  ∃ c ∈ f.pool, (f.addr : Int) + next + disp = c.1 ∧ c.2.take n = digits n x.toNat

instance (f : Fn) (next : Nat) (disp : Int) (n : Nat) (x : Word) : Decidable (Holds f next disp n x) := by
  unfold Holds; infer_instance

/-- Whether every function returns a clean RAX. -/
def common (T : List Fn) : Yield := ⟨T.all (·.result.clean),T.all (·.result.short)⟩

/-- Restored registers and frame, as required to leave a function. -/
def Abs.Restored (A : Abs) : Prop := A.frame = 0 ∧ ∀ r ∈ callee, r ∈ A.kept

instance (A : Abs) : Decidable A.Restored := by unfold Abs.Restored; infer_instance

/-- The registers of a jump table: index, address and loaded word. -/
def Temporaries (r t1 t2 : Reg) : Prop := (t1 = 0 ∨ t1 = 2) ∧ (t2 = 0 ∨ t2 = 2) ∧ t1 ≠ t2 ∧ t1 ≠ r ∧ r ≠ rsp

instance (r t1 t2 : Reg) : Decidable (Temporaries r t1 t2) := by unfold Temporaries; infer_instance

/-- Entry of a jump table: the signed distance from the table to the goal. -/
def entryOf (bs : Bytes) (i : Nat) : Int := (BitVec.ofNat 32 (unsigned (((bs.drop (4*i)).take 4).map (· % 256)))).toInt

/-- Compared addresses, and those whose difference is taken, are clean. Two
    of them are not constants which may share bytes. -/
def settled (V : List Var) (A : Abs) (i : Asm.Instruction) : Bool :=
  (sources i).all (fun r => decide (num r ∈ A.clean ∨ num r ∈ A.plain)) &&
    match i with
    | .Pcmpq_rr a b => decide (num a ∈ A.plain ∨ num b ∈ A.plain) || V.all fun v => !joined V v.block
    | _ => true

/-- Evidence for one line: the bytes at its address decode to the machine
    form of the instruction, and every successor accepts the new facts. -/
inductive Certified (T : List Fn) (V : List Var) (f : Fn) (k : Nat) (A : Abs) (pc : Nat) (guard : Bool) :
    List Nat → Asm.Instruction → Prop
  | plain {i ops emits pc'} (low : lower i = some ops) (code : f.follows ops pc = some (emits,pc'))
      (sp : rsp ∉ touched i ops) (blind : A.stale = true → consults i = false)
      (integers : ∀ r ∈ scalars i, num r ∈ A.plain)
      (next : f.Flows (k+1) (A.after i ops) pc') : Certified T V f k A pc guard emits i
  | enter {n : LCC.Int64} {size area} (code : f.fetch pc = some ⟨size,.alu true .sub rsp (.imm (I64.signed n))⟩)
      (small : n.toNat < 2147483648) (bare : A.frame = 0 ∧ A.saved = [] ∧ A.slot = none ∧ A.spill = [])
      (next : f.Flows (k+1) { A with
        frame := n.toNat, area := area, stale := false, wide := A.wide.filter (·.1 ≠ rsp) } (pc+size)) :
      Certified T V f k A pc guard [pc] (.Psubq_ri .RSP n)
  | leave {n : LCC.Int64} {size} (code : f.fetch pc = some ⟨size,.alu true .add rsp (.imm (I64.signed n))⟩)
      (small : n.toNat < 2147483648) (whole : A.frame = n.toNat)
      (next : f.Reaches (k+1) A.released (pc+size)) :
      Certified T V f k A pc guard [pc] (.Paddq_ri .RSP n)
  | own {i d ch o size} (form : access i = some (.load d ch,.Addrmode (some .RSP) none (.inl (o : Nat))))
      (code : f.fetch pc = some ⟨size,loadOp ch (num d) ⟨some rsp,none,(o : Nat)⟩⟩)
      (inside : o + width ch ≤ A.frame) (sp : d ≠ .RSP)
      (next : f.Flows (k+1) (A.loaded ch d (some o)) (pc+size)) : Certified T V f k A pc guard [pc] i
  | argument {i d ch o size} (form : access i = some (.load d ch,.Addrmode (some .RAX) none (.inl (o : Nat))))
      (code : f.fetch pc = some ⟨size,loadOp ch (num d) ⟨some 0,none,(o : Nat)⟩⟩)
      (linked : A.link = true) (inside : o + width ch ≤ f.args) (sp : d ≠ .RSP)
      (next : f.Flows (k+1) (A.loaded ch d none) (pc+size)) : Certified T V f k A pc guard [pc] i
  | store {i r ch o size} (form : access i = some (.store r ch,.Addrmode (some .RSP) none (.inl (o : Nat))))
      (code : f.fetch pc = some ⟨size,storeOp ch ⟨some rsp,none,(o : Nat)⟩ (num r)⟩)
      (clear : A.Clear o (width ch))
      (next : f.Flows (k+1) (A.stored ch r o) (pc+size)) : Certified T V f k A pc guard [pc] i
  | read {i d ch a x size} (form : access i = some (.load d ch,a)) (place : address a = some x)
      (code : f.fetch pc = some ⟨size,loadOp ch (num d) x⟩) (clean : ∀ r ∈ parts a, num r ∈ A.clean)
      (sp : d ≠ .RSP) (next : f.Flows (k+1) (A.fetched ch d) (pc+size)) : Certified T V f k A pc guard [pc] i
  | write {i r ch a x size} (form : access i = some (.store r ch,a)) (place : address a = some x)
      (code : f.fetch pc = some ⟨size,storeOp ch x (num r)⟩) (clean : ∀ r ∈ parts a, num r ∈ A.clean)
      (source : small ch = true ∨ num r ∈ A.clean)
      (next : f.Flows (k+1) A.fresh (pc+size)) : Certified T V f k A pc guard [pc] i
  | readVar {i d ch id o disp size}
      (form : access i = some (.load d ch,.Addrmode none none (.inr (id,o))))
      (code : f.fetch pc = some ⟨size,.rip (.load (piece ch).1 (piece ch).2 (num d)) disp⟩)
      (place : Refers T V f id o (pc+size) disp)
      (sp : d ≠ .RSP) (next : f.Flows (k+1) (A.fetched ch d) (pc+size)) : Certified T V f k A pc guard [pc] i
  | writeVar {i r ch id o disp size}
      (form : access i = some (.store r ch,.Addrmode none none (.inr (id,o))))
      (code : f.fetch pc = some ⟨size,.rip (.store (piece ch).1 (num r)) disp⟩)
      (place : Refers T V f id o (pc+size) disp) (source : small ch = true ∨ num r ∈ A.clean)
      (next : f.Flows (k+1) A.fresh (pc+size)) : Certified T V f k A pc guard [pc] i
  | variable {d id o disp size} (code : f.fetch pc = some ⟨size,.rip (.lea (num d)) disp⟩)
      (place : Refers T V f id o (pc+size) disp) (sp : d ≠ .RSP)
      (next : f.Flows (k+1) (A.located d) (pc+size)) :
      Certified T V f k A pc guard [pc] (.Pleaq d (.Addrmode none none (.inr (id,o))))
  | symbol {d id disp size} (code : f.fetch pc = some ⟨size,.rip (.lea (num d)) disp⟩)
      (place : Refers T V f id POfs.zero (pc+size) disp) (sp : d ≠ .RSP)
      (next : f.Flows (k+1) (A.fetched .Mint64 d) (pc+size)) :
      Certified T V f k A pc guard [pc] (.Pmov_rs d id)
  | absolute {d id a size} (code : f.fetch pc = some ⟨size,.literal (num d) (BitVec.ofNat 64 a)⟩)
      (place : Named T V id a) (fixed : f.fixed = true) (sp : d ≠ .RSP)
      (next : f.Flows (k+1) (A.fetched .Mint64 d) (pc+size)) :
      Certified T V f k A pc guard [pc] (.Pmov_rs d id)
  /-- The address of a symbol which the image does not define, from the global
      offset table. Nothing is known about it. -/
  | outside {d id disp size} (code : f.fetch pc = some ⟨size,.rip (.load .b8 false (num d)) disp⟩)
      (undefined : ∀ v ∈ V, v.id ≠ id) (sp : d ≠ .RSP)
      (next : f.Flows (k+1) (A.loaded .Mint64 d none) (pc+size)) :
      Certified T V f k A pc guard [pc] (.Pmov_rs d id)
  /-- Truncation has no machine instruction. The run shows that the upper half
      is zero already, as a jump table needs it. -/
  | narrow {d} (checked : guard = true) (sp : d ≠ .RSP)
      (next : f.Flows (k+1) (({ A with short := num d :: A.short } : Abs).after (.Pmovls_rr d) []) pc) :
      Certified T V f k A pc guard [] (.Pmovls_rr d)
  | readAny {i d ch a x size} (checked : guard = true ∨ A.Aimed (width ch) a) (form : access i = some (.load d ch,a))
      (place : address a = some x) (code : f.fetch pc = some ⟨size,loadOp ch (num d) x⟩) (sp : d ≠ .RSP)
      (next : f.Flows (k+1) (A.loaded ch d none) (pc+size)) : Certified T V f k A pc guard [pc] i
  | writeAny {i r ch a x size} (checked : guard = true ∨ A.Aimed (width ch) a) (form : access i = some (.store r ch,a))
      (place : address a = some x) (code : f.fetch pc = some ⟨size,storeOp ch x (num r)⟩)
      (next : f.Flows (k+1) A.fresh (pc+size)) : Certified T V f k A pc guard [pc] i
  | loadV {i d ch a op size} (form : accessV i = some (true,d,ch,a)) (code : f.fetch pc = some ⟨size,op⟩)
      (place : Local T V f A (pc+size) (width ch) (moveV true ch d) a op)
      (next : f.Flows (k+1) A.fresh (pc+size)) : Certified T V f k A pc guard [pc] i
  | spillV {i r ch o size} (form : accessV i = some (false,r,ch,.Addrmode (some .RSP) none (.inl (o : Nat))))
      (code : f.fetch pc = some ⟨size,.move (moveV false ch r) ⟨some rsp,none,(o : Nat)⟩⟩)
      (clear : A.Clear o (width ch))
      (next : f.Flows (k+1) (A.spilled ch o) (pc+size)) : Certified T V f k A pc guard [pc] i
  | storeV {i r ch a op size} (form : accessV i = some (false,r,ch,a)) (code : f.fetch pc = some ⟨size,op⟩)
      (place : Global T V f A (pc+size) (moveV false ch r) a op) (source : small ch = true)
      (next : f.Flows (k+1) A.fresh (pc+size)) : Certified T V f k A pc guard [pc] i
  | anyV {i load r ch a x size} (checked : guard = true ∨ A.Aimed (width ch) a) (form : accessV i = some (load,r,ch,a))
      (place : address a = some x) (code : f.fetch pc = some ⟨size,.move (moveV load ch r) x⟩)
      (next : f.Flows (k+1) A.fresh (pc+size)) : Certified T V f k A pc guard [pc] i
  | constant {i m n x disp size} (form : pooled i = some (m,n,x)) (code : f.fetch pc = some ⟨size,.rip m disp⟩)
      (place : Calls.Holds f (pc+size) disp n.bytes x) (next : f.Flows (k+1) A (pc+size)) :
      Certified T V f k A pc guard [pc] i
  | string {i rep n size} (checked : guard = true) (form : strings i = some (rep,n))
      (code : f.fetch pc = some ⟨size,.movs rep n⟩) (count : rep = true → (1 : Reg) ∈ A.short)
      (next : f.Reaches (k+1) (A.moved rep) (pc+size)) : Certified T V f k A pc guard [pc] i
  | compare {i ops emits pc'} (checked : guard = true ∨ settled V A i = true) (kind : scalars i ≠ []) (low : lower i = some ops)
      (code : f.follows ops pc = some (emits,pc')) (sp : rsp ∉ touched i ops)
      (blind : A.stale = true → consults i = false) (next : f.Flows (k+1) (A.after i ops) pc') : Certified T V f k A pc guard emits i
  | jump {l t size disp} (code : f.fetch pc = some ⟨size,.jmp none disp⟩)
      (label : label_pos l 0 f.code = some (t : Nat))
      (next : f.Flows t A (pc+size+disp)) : Certified T V f k A pc guard [pc] (.Pjmp_l l)
  | branch {c l t size disp} (code : f.fetch pc = some ⟨size,.jmp (some (cc c)) disp⟩)
      (label : label_pos l 0 f.code = some (t : Nat)) (known : A.stale = false)
      (next : f.Flows t A (pc+size+disp)) (other : f.Flows (k+1) A (pc+size)) :
      Certified T V f k A pc guard [pc] (.Pjcc c l)
  | call {g sg size disp} (code : f.fetch pc = some ⟨size,.call disp⟩) (member : g ∈ T)
      (goal : Target f g (pc+size) disp A.frame A)
      (next : f.Reaches (k+1) (A.called g.result) (pc+size)) : Certified T V f k A pc guard [pc] (.Pcall_s g.id sg)
  | tail {g sg size disp} (code : f.fetch pc = some ⟨size,.jmp none disp⟩) (member : g ∈ T)
      (goal : Target f g (pc+size) disp f.args A) (result : f.result.Within g.result)
      (restored : A.Restored) : Certified T V f k A pc guard [pc] (.Pjmp_s g.id sg)
  | callOut {x : Import} {sg size disp} (code : f.fetch pc = some ⟨size,.call disp⟩) (member : x ∈ f.imports)
      (goal : Leaves f x (pc+size) disp) (next : f.Reaches (k+1) (A.called x.result) (pc+size)) :
      Certified T V f k A pc guard [pc] (.Pcall_s x.id sg)
  | tailOut {x : Import} {sg size disp} (code : f.fetch pc = some ⟨size,.jmp none disp⟩) (member : x ∈ f.imports)
      (goal : Leaves f x (pc+size) disp) (result : f.result.Within x.result) (restored : A.Restored) :
      Certified T V f k A pc guard [pc] (.Pjmp_s x.id sg)
  | callAny {r sg size} (checked : guard = true) (code : f.fetch pc = some ⟨size,.callReg (num r)⟩)
      (clean : num r ∈ A.clean) (next : f.Reaches (k+1) (A.called (common T)) (pc+size)) :
      Certified T V f k A pc guard [pc] (.Pcall_r r sg)
  | tailAny {r sg size} (checked : guard = true) (code : f.fetch pc = some ⟨size,.jmpReg (num r)⟩)
      (clean : num r ∈ A.clean) (result : f.result.Within (common T))
      (restored : A.Restored) : Certified T V f k A pc guard [pc] (.Pjmp_r r sg)
  | table {r : Ireg} {tbl t1 t2 disp n1 n2 n3 n4} {c : Nat × Bytes} (lea : f.fetch pc = some ⟨n1,.rip (.lea t1) disp⟩)
      (load : f.fetch (pc+n1) = some ⟨n2,.widen t2 ⟨some t1,some (num r,4),0⟩⟩)
      (add : f.fetch (pc+n1+n2) = some ⟨n3,.alu true .add t1 (.reg t2)⟩)
      (jump : f.fetch (pc+n1+n2+n3) = some ⟨n4,.jmpReg t1⟩) (temps : Temporaries (num r) t1 t2)
      (small : num r ∈ A.short) (entry : c ∈ f.pool) (place : (f.addr : Int) + (pc+n1 : Nat) + disp = c.1)
      (whole : 4*tbl.length ≤ c.2.length)
      (goals : ∀ i l, tbl[i]? = some l → ∃ t : Nat, label_pos l 0 f.code = some (t : Nat) ∧
        f.Reaches t A.tabled (c.1 + entryOf c.2 i - f.addr)) :
      Certified T V f k A pc guard [pc,pc+n1,pc+n1+n2,pc+n1+n2+n3] (.Pjmptbl r tbl)
  | ret {size} (code : f.fetch pc = some ⟨size,.ret⟩) (restored : A.Restored)
      (result : f.result.Kept A) : Certified T V f k A pc guard [pc] .Pret

/-! ## Checking -/

def certifyPlain (f : Fn) (k : Nat) (A : Abs) (pc : Nat) (emits : List Nat) (i : Asm.Instruction) : Bool :=
  match lower i with
  | some ops =>
    match f.follows ops pc with
    | some (es,pc') => decide (es = emits ∧ rsp ∉ touched i ops ∧ (A.stale = true → consults i = false) ∧
        ∀ r ∈ scalars i, num r ∈ A.plain) &&
        f.flows (k+1) (A.after i ops) pc'
    | none => false
  | none => false

/-- The same without the condition on operands, which is `settled` or depends
    on the run. -/
def certifyCompare (f : Fn) (k : Nat) (A : Abs) (pc : Nat) (emits : List Nat) (i : Asm.Instruction) : Bool :=
  match lower i with
  | some ops =>
    match f.follows ops pc with
    | some (es,pc') => decide (es = emits ∧ rsp ∉ touched i ops ∧ (A.stale = true → consults i = false) ∧
        scalars i ≠ []) &&
        f.flows (k+1) (A.after i ops) pc'
    | none => false
  | none => false

/-- A jump through a table, which follows the code of all functions. -/
def certifyTable (f : Fn) (A : Abs) (pc : Nat) (emits : List Nat) : Asm.Instruction → Bool
  | .Pjmptbl r tbl =>
    match f.fetch pc with
    | some ⟨n1,.rip (.lea t1) disp⟩ =>
      match f.fetch (pc+n1) with
      | some ⟨n2,.widen t2 a⟩ =>
        match f.fetch (pc+n1+n2) with
        | some ⟨n3,op3⟩ =>
          match f.fetch (pc+n1+n2+n3), f.pool.find? fun c =>
            decide ((f.addr : Int) + (pc+n1 : Nat) + disp = c.1 ∧ 4*tbl.length ≤ c.2.length) with
          | some ⟨_,op4⟩, some c =>
            decide (emits = [pc,pc+n1,pc+n1+n2,pc+n1+n2+n3] ∧ a = ⟨some t1,some (num r,4),0⟩ ∧
              op3 = .alu true .add t1 (.reg t2) ∧ op4 = .jmpReg t1 ∧ Temporaries (num r) t1 t2 ∧ num r ∈ A.short) &&
            tbl.zipIdx.all fun l => match label_pos l.1 0 f.code with
              | some t => decide (0 ≤ t) && f.reaches t.toNat A.tabled (c.1 + entryOf c.2 l.2 - f.addr)
              | none => false
          | _, _ => false
        | none => false
      | _ => false
    | _ => false
  | _ => false

/-- Accesses to the frame and to the arguments of the function. -/
def certifyStack (f : Fn) (k : Nat) (A : Abs) (pc : Nat) (i : Asm.Instruction) : Bool :=
  match access i, f.fetch pc with
  | some (.load d ch,.Addrmode (some b) none (.inl o)), some ⟨size,op⟩ =>
    decide (0 ≤ o ∧ d ≠ .RSP ∧ op = loadOp ch (num d) ⟨some (num b),none,o⟩) &&
    if b = .RSP then decide (o.toNat + width ch ≤ A.frame) &&
      f.flows (k+1) (A.loaded ch d (some o.toNat)) (pc+size)
    else decide (b = .RAX ∧ A.link = true ∧ o.toNat + width ch ≤ f.args) &&
      f.flows (k+1) (A.loaded ch d none) (pc+size)
  | some (.store r ch,.Addrmode (some .RSP) none (.inl o)), some ⟨size,op⟩ =>
    decide (0 ≤ o ∧ A.Clear o.toNat (width ch) ∧ op = storeOp ch ⟨some rsp,none,o⟩ (num r)) &&
      f.flows (k+1) (A.stored ch r o.toNat) (pc+size)
  | _, _ => false

/-- Accesses to variables. -/
def certifyData (T : List Fn) (V : List Var) (f : Fn) (k : Nat) (A : Abs) (pc : Nat) (i : Asm.Instruction) : Bool :=
  match f.fetch pc with
  | none => false
  | some ⟨size,op⟩ =>
    match access i with
    | some (.load d ch,.Addrmode none none (.inr (id,o))) =>
      match op with
      | .rip m disp => decide (m = .load (piece ch).1 (piece ch).2 (num d) ∧ d ≠ .RSP) &&
          refers [] V f id o (pc+size) disp && f.flows (k+1) (A.fetched ch d) (pc+size)
      | _ => false
    | some (.store r ch,.Addrmode none none (.inr (id,o))) =>
      match op with
      | .rip m disp => decide (m = .store (piece ch).1 (num r) ∧ (small ch = true ∨ num r ∈ A.clean)) &&
          refers [] V f id o (pc+size) disp && f.flows (k+1) A.fresh (pc+size)
      | _ => false
    | some (.load d ch,a) =>
      match address a with
      | some x => decide (op = loadOp ch (num d) x ∧ d ≠ .RSP ∧ ∀ r ∈ parts a, num r ∈ A.clean) &&
          f.flows (k+1) (A.fetched ch d) (pc+size)
      | none => false
    | some (.store r ch,a) =>
      match address a with
      | some x => decide (op = storeOp ch x (num r) ∧ (∀ r ∈ parts a, num r ∈ A.clean) ∧
            (small ch = true ∨ num r ∈ A.clean)) && f.flows (k+1) A.fresh (pc+size)
      | none => false
    | none =>
      match i, op with
      | .Pleaq d (.Addrmode none none (.inr (id,o))), .rip m disp => decide (m = .lea (num d) ∧ d ≠ .RSP) &&
          refers T V f id o (pc+size) disp && f.flows (k+1) (A.located d) (pc+size)
      | .Pmov_rs d id, .rip m disp =>
        if m = .load .b8 false (num d) then
          decide (d ≠ .RSP ∧ ∀ v ∈ V, v.id ≠ id) && f.flows (k+1) (A.loaded .Mint64 d none) (pc+size)
        else decide (m = .lea (num d) ∧ d ≠ .RSP) &&
          refers T V f id POfs.zero (pc+size) disp && f.flows (k+1) (A.fetched .Mint64 d) (pc+size)
      | .Pmov_rs d id, .literal r n =>
        match named T V id with
        | some a => decide (r = num d ∧ n = BitVec.ofNat 64 a ∧ f.fixed = true ∧ d ≠ .RSP) &&
            f.flows (k+1) (A.fetched .Mint64 d) (pc+size)
        | none => false
      | _, _ => false

def certifyString (f : Fn) (k : Nat) (A : Abs) (pc : Nat) (i : Asm.Instruction) : Bool :=
  match strings i, f.fetch pc with
  | some (rep,n), some ⟨size,op⟩ => decide (op = .movs rep n ∧ (rep = true → (1 : Reg) ∈ A.short)) &&
      f.reaches (k+1) (A.moved rep) (pc+size)
  | _, _ => false

theorem certifyString_sound {T V f k A pc i} (h : certifyString f k A pc i = true) :
    Certified T V f k A pc true [pc] i := by
  unfold certifyString at h
  split at h <;> try contradiction
  next hi hf =>
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨rfl,hc⟩,hn⟩ := h
  exact .string rfl hi hf hc (Fn.reaches_sound hn)

def certifyNarrow (f : Fn) (k : Nat) (A : Abs) (pc : Nat) (emits : List Nat) (i : Asm.Instruction) : Bool :=
  match i with
  | .Pmovls_rr d => decide (emits = [] ∧ d ≠ .RSP) &&
      f.flows (k+1) (({ A with short := num d :: A.short } : Abs).after (.Pmovls_rr d) []) pc
  | _ => false

theorem certifyNarrow_sound {T V f k A pc emits i} (h : certifyNarrow f k A pc emits i = true) :
    Certified T V f k A pc true emits i := by
  unfold certifyNarrow at h
  split at h <;> try contradiction
  obtain ⟨h,hn⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨rfl,sp⟩ := of_decide_eq_true h
  exact .narrow rfl sp (Fn.flows_sound hn)

/-- Accesses through any register, for guarded lines, and for registers
    which are known to point to data of an active frame. -/
def certifyAny (f : Fn) (k : Nat) (A : Abs) (pc : Nat) (guard : Bool) (i : Asm.Instruction) : Bool :=
  match access i, f.fetch pc with
  | some (.load d ch,a), some ⟨size,op⟩ =>
    match address a with
    | some x => decide ((guard = true ∨ A.Aimed (width ch) a) ∧ op = loadOp ch (num d) x ∧ d ≠ .RSP) &&
        f.flows (k+1) (A.loaded ch d none) (pc+size)
    | none => false
  | some (.store r ch,a), some ⟨size,op⟩ =>
    match address a with
    | some x => decide ((guard = true ∨ A.Aimed (width ch) a) ∧ op = storeOp ch x (num r)) &&
        f.flows (k+1) A.fresh (pc+size)
    | none => false
  | _, _ => false

def certifyGlobal (V : List Var) (f : Fn) (A : Abs) (next : Nat) (m : Move) (a : Addrmode) (op : Op) : Bool :=
  match a, op with
  | .Addrmode none none (.inr (id,o)), .rip m' disp => decide (m' = m) && refers [] V f id o next disp
  | a, op =>
    match address a with
    | some x => decide (op = .move m x ∧ ∀ r ∈ parts a, num r ∈ A.clean)
    | none => false

def certifyLocal (V : List Var) (f : Fn) (A : Abs) (next n : Nat) (m : Move) (a : Addrmode) (op : Op) : Bool :=
  certifyGlobal V f A next m a op ||
    match a with
    | .Addrmode (some .RSP) none (.inl o) => decide (0 ≤ o ∧ o.toNat + n ≤ A.frame ∧ op = .move m ⟨some rsp,none,o⟩)
    | .Addrmode (some .RAX) none (.inl o) =>
      decide (0 ≤ o ∧ A.link = true ∧ o.toNat + n ≤ f.args ∧ op = .move m ⟨some 0,none,o⟩)
    | _ => false

/-- Loads, stores and constants of vector registers. -/
def certifyV (V : List Var) (f : Fn) (k : Nat) (A : Abs) (pc : Nat) (guard : Bool) (i : Asm.Instruction) : Bool :=
  match f.fetch pc with
  | none => false
  | some ⟨size,op⟩ =>
    match accessV i, pooled i with
    | some (true,d,ch,a), _ => certifyLocal V f A (pc+size) (width ch) (moveV true ch d) a op &&
        f.flows (k+1) A.fresh (pc+size) || any f k A pc guard size op true d ch a
    | some (false,r,ch,a), _ => small ch && certifyGlobal V f A (pc+size) (moveV false ch r) a op &&
        f.flows (k+1) A.fresh (pc+size) || any f k A pc guard size op false r ch a ||
        match a with
        | .Addrmode (some .RSP) none (.inl o) => decide (0 ≤ o ∧ A.Clear o.toNat (width ch) ∧
            op = .move (moveV false ch r) ⟨some rsp,none,o⟩) && f.flows (k+1) (A.spilled ch o.toNat) (pc+size)
        | _ => false
    | none, some (m,n,x) =>
      match op with
      | .rip m' disp => decide (m' = m ∧ Calls.Holds f (pc+size) disp n.bytes x) && f.flows (k+1) A (pc+size)
      | _ => false
    | none, none => false
where
  any (f : Fn) (k : Nat) (A : Abs) (pc : Nat) (guard : Bool) (size : Nat) (op : Op) (load : Bool) (r : Freg)
      (ch : MemoryChunk) (a : Addrmode) : Bool :=
    match address a with
    | some x => decide (guard = true ∨ A.Aimed (width ch) a) && decide (op = .move (moveV load ch r) x) &&
        f.flows (k+1) A.fresh (pc+size)
    | none => false

inductive Control where
  | enter (n : LCC.Int64) | leave (n : LCC.Int64)
  | jump (l : label) | branch (c : Testcond) (l : label)
  | call (id : Ident) (sg : Signature) | tail (id : Ident) (sg : Signature)
  | callAny (r : Ireg) (sg : Signature) | tailAny (r : Ireg) (sg : Signature)
  | ret

def Control.instr : Control → Asm.Instruction
  | .enter n => .Psubq_ri .RSP n
  | .leave n => .Paddq_ri .RSP n
  | .jump l => .Pjmp_l l
  | .branch c l => .Pjcc c l
  | .call id sg => .Pcall_s id sg
  | .tail id sg => .Pjmp_s id sg
  | .callAny r sg => .Pcall_r r sg
  | .tailAny r sg => .Pjmp_r r sg
  | .ret => .Pret

def control : Asm.Instruction → Option Control
  | .Psubq_ri r n => if r = .RSP then some (.enter n) else none
  | .Paddq_ri r n => if r = .RSP then some (.leave n) else none
  | .Pjmp_l l => some (.jump l)
  | .Pjcc c l => some (.branch c l)
  | .Pcall_s id sg => some (.call id sg)
  | .Pjmp_s id sg => some (.tail id sg)
  | .Pcall_r r sg => some (.callAny r sg)
  | .Pjmp_r r sg => some (.tailAny r sg)
  | .Pret => some .ret
  | _ => none

theorem control_sound {i c} (h : control i = some c) : i = c.instr := by
  cases i
  case Psubq_ri r n | Paddq_ri r n =>
    simp only [control] at h
    split at h
    · next e => cases h; subst e; rfl
    · contradiction
  case Pjmp_l | Pjcc | Pcall_s | Pjmp_s | Pcall_r | Pjmp_r | Pret => cases h; rfl
  all_goals exact nomatch h

def certifyControl (T : List Fn) (f : Fn) (k : Nat) (A : Abs) (pc size : Nat) (op : Op) (guard : Bool) :
    Control → Bool
  | .enter n => decide (op = .alu true .sub rsp (.imm (I64.signed n)) ∧ n.toNat < 2147483648 ∧
      A.frame = 0 ∧ A.saved = [] ∧ A.slot = none ∧ A.spill = []) &&
      f.flows (k+1) { A with
        frame := n.toNat, area := (f.lines[k+1]?.bind Line.abs).elim (0,0) Abs.area, stale := false,
        wide := A.wide.filter (·.1 ≠ rsp) } (pc+size)
  | .leave n => decide (op = .alu true .add rsp (.imm (I64.signed n)) ∧ n.toNat < 2147483648 ∧
      A.frame = n.toNat) &&
      f.reaches (k+1) A.released (pc+size)
  | .jump l =>
    match op, label_pos l 0 f.code with
    | .jmp none disp, some t => decide (0 ≤ t) && f.flows t.toNat A (pc+size+disp)
    | _, _ => false
  | .branch c l =>
    match op, label_pos l 0 f.code with
    | .jmp (some n) disp, some t => decide (n = cc c ∧ 0 ≤ t ∧ A.stale = false) &&
        f.flows t.toNat A (pc+size+disp) && f.flows (k+1) A (pc+size)
    | _, _ => false
  | .call id _ =>
    match op, T.find? fun g => decide (g.id = id) with
    | .call disp, some g => decide (Target f g (pc+size) disp A.frame A) &&
        f.reaches (k+1) (A.called g.result) (pc+size)
    | .call disp, none =>
      match f.imports.find? fun x => decide (x.id = id) with
      | some x => decide (Leaves f x (pc+size) disp) && f.reaches (k+1) (A.called x.result) (pc+size)
      | none => false
    | _, _ => false
  | .tail id _ =>
    match op, T.find? fun g => decide (g.id = id) with
    | .jmp none disp, some g => decide (Target f g (pc+size) disp f.args A ∧
        f.result.Within g.result ∧ A.Restored)
    | .jmp none disp, none =>
      match f.imports.find? fun x => decide (x.id = id) with
      | some x => decide (Leaves f x (pc+size) disp ∧ f.result.Within x.result ∧ A.Restored)
      | none => false
    | _, _ => false
  | .callAny r _ => decide (op = .callReg (num r) ∧ guard = true ∧ num r ∈ A.clean) &&
      f.reaches (k+1) (A.called (common T)) (pc+size)
  | .tailAny r _ => decide (op = .jmpReg (num r) ∧ guard = true ∧ num r ∈ A.clean ∧
      f.result.Within (common T) ∧ A.Restored)
  | .ret => decide (op = .ret ∧ A.Restored ∧ f.result.Kept A)

def certify (T : List Fn) (V : List Var) (f : Fn) (k : Nat) (A : Abs) (l : Line) : Bool :=
  certifyTable f A l.pc l.emits l.instr ||
  certifyPlain f k A l.pc l.emits l.instr ||
    l.guard && certifyNarrow f k A l.pc l.emits l.instr ||
    (l.guard || settled V A l.instr) && certifyCompare f k A l.pc l.emits l.instr ||
    decide (l.emits = [l.pc]) &&
      (certifyStack f k A l.pc l.instr || certifyData T V f k A l.pc l.instr ||
        certifyV V f k A l.pc l.guard l.instr ||
        certifyAny f k A l.pc l.guard l.instr || l.guard && certifyString f k A l.pc l.instr ||
        match f.fetch l.pc, control l.instr with
        | some i, some c => certifyControl T f k A l.pc i.size i.op l.guard c
        | _, _ => false)

theorem certifyPlain_sound {T V f k A pc guard emits i} (h : certifyPlain f k A pc emits i = true) :
    Certified T V f k A pc guard emits i := by
  unfold certifyPlain at h
  split at h <;> try contradiction
  next ops hl =>
  split at h <;> try contradiction
  next es pc' hf =>
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨rfl,sp,hb,hs⟩,hn⟩ := h
  exact .plain hl hf sp hb hs (Fn.flows_sound hn)

theorem certifyCompare_sound {T V f k A pc guard emits i} (checked : guard = true ∨ settled V A i = true)
    (h : certifyCompare f k A pc emits i = true) : Certified T V f k A pc guard emits i := by
  unfold certifyCompare at h
  split at h <;> try contradiction
  next ops hl =>
  split at h <;> try contradiction
  next es pc' hf =>
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨rfl,sp,hb,hs⟩,hn⟩ := h
  exact .compare checked hs hl hf sp hb (Fn.flows_sound hn)

theorem certifyTable_sound {T V f k A pc guard emits i} (h : certifyTable f A pc emits i = true) :
    Certified T V f k A pc guard emits i := by
  unfold certifyTable at h
  split at h <;> try contradiction
  next r tbl =>
  split at h <;> try contradiction
  next n1 t1 disp h1 =>
  split at h <;> try contradiction
  next n2 t2 a h2 =>
  split at h <;> try contradiction
  next n3 op3 h3 =>
  split at h <;> try contradiction
  next n4 op4 c h4 hc =>
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨rfl,rfl,rfl,rfl,ht,hs⟩,hg⟩ := h
  have hp := of_decide_eq_true (List.find?_some (p := fun c : Nat × Bytes =>
    decide ((f.addr : Int) + (pc+n1 : Nat) + disp = c.1 ∧ 4*tbl.length ≤ c.2.length)) hc)
  refine .table h1 h2 h3 h4 ht hs (List.mem_of_find?_eq_some hc) hp.1 hp.2 fun i l hl => ?_
  have := List.all_eq_true.mp hg (l,i) (List.mem_zipIdx_iff_getElem?.mpr hl)
  dsimp only at this
  split at this <;> try contradiction
  next t ht =>
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  obtain ⟨t,rfl⟩ := Int.eq_ofNat_of_zero_le this.1
  exact ⟨t,ht,Fn.reaches_sound this.2⟩

theorem certifyAny_sound {T V f k A pc guard i} (h : certifyAny f k A pc guard i = true) :
    Certified T V f k A pc guard [pc] i := by
  unfold certifyAny at h
  split at h <;> try contradiction
  all_goals
    next ha hf =>
    split at h <;> try contradiction
    next x hx =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    first
      | (obtain ⟨⟨hg,rfl,sp⟩,hn⟩ := h
         exact .readAny hg ha hx hf sp (Fn.flows_sound hn))
      | (obtain ⟨⟨hg,rfl⟩,hn⟩ := h
         exact .writeAny hg ha hx hf (Fn.flows_sound hn))

theorem certifyStack_sound {T V f k A pc guard i} (h : certifyStack f k A pc i = true) :
    Certified T V f k A pc guard [pc] i := by
  unfold certifyStack at h
  split at h <;> try contradiction
  · next d ch b o size op ha hf =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨lo,sp,rfl⟩,h⟩ := h
    obtain ⟨o,rfl⟩ := Int.eq_ofNat_of_zero_le lo
    split at h
    · next hb =>
      subst hb
      simp only [Bool.and_eq_true, decide_eq_true_eq, Int.toNat_natCast] at h
      exact .own ha hf h.1 sp (Fn.flows_sound h.2)
    · simp only [Bool.and_eq_true, decide_eq_true_eq, Int.toNat_natCast] at h
      obtain ⟨⟨rfl,hl,hi⟩,hn⟩ := h
      exact .argument ha hf hl hi sp (Fn.flows_sound hn)
  · next r ch o size op ha hf =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨lo,hc,rfl⟩,hn⟩ := h
    obtain ⟨o,rfl⟩ := Int.eq_ofNat_of_zero_le lo
    exact .store ha hf hc (Fn.flows_sound hn)

theorem certifyData_sound {T V f k A pc guard i} (h : certifyData T V f k A pc i = true) :
    Certified T V f k A pc guard [pc] i := by
  unfold certifyData at h
  split at h <;> try contradiction
  next size op hf =>
  split at h
  · next d ch id o ha =>
    split at h <;> try contradiction
    next m disp =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨rfl,sp⟩,hr⟩,hn⟩ := h
    exact .readVar ha hf (refers_sound hr).variable sp (Fn.flows_sound hn)
  · next r ch id o ha =>
    split at h <;> try contradiction
    next m disp =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨rfl,hs⟩,hr⟩,hn⟩ := h
    exact .writeVar ha hf (refers_sound hr).variable hs (Fn.flows_sound hn)
  · next d ch a ha =>
    split at h <;> try contradiction
    next x hx =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨rfl,sp,hc⟩,hn⟩ := h
    exact .read ha hx hf hc sp (Fn.flows_sound hn)
  · next r ch a ha =>
    split at h <;> try contradiction
    next x hx =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨rfl,hc,hs⟩,hn⟩ := h
    exact .write ha hx hf hc hs (Fn.flows_sound hn)
  · split at h <;> try contradiction
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨rfl,sp⟩,hr⟩,hn⟩ := h
      exact .variable hf (refers_sound hr) sp (Fn.flows_sound hn)
    · split at h
      · next hm =>
        subst hm
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact .outside hf h.1.2 h.1.1 (Fn.flows_sound h.2)
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨⟨rfl,sp⟩,hr⟩,hn⟩ := h
        exact .symbol hf (refers_sound hr) sp (Fn.flows_sound hn)
    · split at h <;> try contradiction
      next a ha =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨rfl,rfl,hx,sp⟩,hn⟩ := h
      exact .absolute hf (named_sound ha) hx sp (Fn.flows_sound hn)

theorem certifyGlobal_sound {T V f A next m a op} (h : certifyGlobal V f A next m a op = true) :
    Global T V f A next m a op := by
  unfold certifyGlobal at h
  split at h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl,h⟩ := h
    exact .symbol (refers_sound h).variable
  · split at h <;> try contradiction
    next x hx =>
    obtain ⟨rfl,hc⟩ := of_decide_eq_true h
    exact .data hx hc

theorem certifyLocal_sound {T V f A next n m a op} (h : certifyLocal V f A next n m a op = true) :
    Local T V f A next n m a op := by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact .global (certifyGlobal_sound h)
  · split at h <;> try contradiction
    · obtain ⟨lo,hi,rfl⟩ := of_decide_eq_true h
      obtain ⟨o,rfl⟩ := Int.eq_ofNat_of_zero_le lo
      exact .own hi
    · obtain ⟨lo,hl,hi,rfl⟩ := of_decide_eq_true h
      obtain ⟨o,rfl⟩ := Int.eq_ofNat_of_zero_le lo
      exact .argument hl hi

theorem certifyV_sound {T V f k A pc guard i} (h : certifyV V f k A pc guard i = true) :
    Certified T V f k A pc guard [pc] i := by
  have any : ∀ {size op load r ch a}, accessV i = some (load,r,ch,a) → f.fetch pc = some ⟨size,op⟩ →
      certifyV.any f k A pc guard size op load r ch a = true → Certified T V f k A pc guard [pc] i := by
    intro size op load r ch a ha hf h
    unfold certifyV.any at h
    split at h <;> try contradiction
    next x hx =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hg,rfl⟩,hn⟩ := h
    exact .anyV hg ha hx hf (Fn.flows_sound hn)
  unfold certifyV at h
  split at h <;> try contradiction
  next size op hf =>
  split at h
  · next ha =>
    rcases Bool.or_eq_true_iff.mp h with h | h
    · obtain ⟨h,hn⟩ := Bool.and_eq_true_iff.mp h
      exact .loadV ha hf (certifyLocal_sound h) (Fn.flows_sound hn)
    · exact any ha hf h
  · next ha =>
    rcases Bool.or_eq_true_iff.mp h with h | h
    · rcases Bool.or_eq_true_iff.mp h with h | h
      · obtain ⟨h,hn⟩ := Bool.and_eq_true_iff.mp h
        obtain ⟨hs,h⟩ := Bool.and_eq_true_iff.mp h
        exact .storeV ha hf (certifyGlobal_sound h) hs (Fn.flows_sound hn)
      · exact any ha hf h
    · split at h <;> try contradiction
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨lo,hc,rfl⟩,hn⟩ := h
      obtain ⟨o,rfl⟩ := Int.eq_ofNat_of_zero_le lo
      exact .spillV ha hf hc (Fn.flows_sound hn)
  · next hp =>
    split at h <;> try contradiction
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨rfl,hc⟩,hn⟩ := h
    exact .constant hp hf hc (Fn.flows_sound hn)
  · contradiction

theorem certifyControl_sound {T V f k A pc guard size op c} (hf : f.fetch pc = some ⟨size,op⟩)
    (h : certifyControl T f k A pc size op guard c = true) : Certified T V f k A pc guard [pc] c.instr := by
  cases c <;> simp only [certifyControl] at h
  case enter | leave =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨rfl,hn,hb⟩,hg⟩ := h
    first
      | exact .enter hf hn hb (Fn.flows_sound hg)
      | exact .leave hf hn hb (Fn.reaches_sound hg)
  case jump =>
    split at h <;> try contradiction
    next hl =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨lo,hg⟩ := h
    obtain ⟨t,rfl⟩ := Int.eq_ofNat_of_zero_le lo
    exact .jump hf hl (Fn.flows_sound hg)
  case branch =>
    split at h <;> try contradiction
    next hl =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨rfl,lo,hs⟩,hg⟩,ho⟩ := h
    obtain ⟨t,rfl⟩ := Int.eq_ofNat_of_zero_le lo
    exact .branch hf hl hs (Fn.flows_sound hg) (Fn.flows_sound ho)
  case call =>
    split at h <;> try contradiction
    · next g hg =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have hid := List.find?_some (p := fun g : Fn => decide (g.id = _)) hg
      rw [← of_decide_eq_true hid]
      exact .call hf (List.mem_of_find?_eq_some hg) h.1 (Fn.reaches_sound h.2)
    · split at h <;> try contradiction
      next x hx =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have hid := List.find?_some (p := fun x : Import => decide (x.id = _)) hx
      rw [← of_decide_eq_true hid]
      exact .callOut hf (List.mem_of_find?_eq_some hx) h.1 (Fn.reaches_sound h.2)
  case tail =>
    split at h <;> try contradiction
    · next g hg =>
      simp only [decide_eq_true_eq] at h
      have hid := List.find?_some (p := fun g : Fn => decide (g.id = _)) hg
      rw [← of_decide_eq_true hid]
      exact .tail hf (List.mem_of_find?_eq_some hg) h.1 h.2.1 h.2.2
    · split at h <;> try contradiction
      next x hx =>
      simp only [decide_eq_true_eq] at h
      have hid := List.find?_some (p := fun x : Import => decide (x.id = _)) hx
      rw [← of_decide_eq_true hid]
      exact .tailOut hf (List.mem_of_find?_eq_some hx) h.1 h.2.1 h.2.2
  case callAny =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨rfl,hg,hc⟩,hn⟩ := h
    exact .callAny hg hf hc (Fn.reaches_sound hn)
  case tailAny =>
    simp only [decide_eq_true_eq] at h
    obtain ⟨rfl,hg,hc,hr,hs⟩ := h
    exact .tailAny hg hf hc hr hs
  case ret =>
    simp only [decide_eq_true_eq] at h
    obtain ⟨rfl,h,hr⟩ := h
    exact .ret hf h hr

theorem certify_sound {T V f k A l} (h : certify T V f k A l = true) :
    Certified T V f k A l.pc l.guard l.emits l.instr := by
  unfold certify at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · rcases Bool.or_eq_true_iff.mp h with h | h
    · rcases Bool.or_eq_true_iff.mp h with h | h
      · rcases Bool.or_eq_true_iff.mp h with h | h
        · exact certifyTable_sound h
        · exact certifyPlain_sound h
      · obtain ⟨hg,h⟩ := Bool.and_eq_true_iff.mp h
        rw [hg]
        exact certifyNarrow_sound h
    · obtain ⟨hg,h⟩ := Bool.and_eq_true_iff.mp h
      exact certifyCompare_sound (Bool.or_eq_true_iff.mp hg) h
  obtain ⟨he,h⟩ := Bool.and_eq_true_iff.mp h
  rw [of_decide_eq_true he]
  rcases Bool.or_eq_true_iff.mp h with h | h
  · rcases Bool.or_eq_true_iff.mp h with h | h
    · rcases Bool.or_eq_true_iff.mp h with h | h
      · rcases Bool.or_eq_true_iff.mp h with h | h
        · rcases Bool.or_eq_true_iff.mp h with h | h
          · exact certifyStack_sound h
          · exact certifyData_sound h
        · exact certifyV_sound h
      · exact certifyAny_sound h
    · obtain ⟨hg,h⟩ := Bool.and_eq_true_iff.mp h
      rw [hg]
      exact certifyString_sound h
  · split at h <;> try contradiction
    next hf hc =>
    rw [control_sound hc]
    exact certifyControl_sound hf h

/-- A line which copies n bytes through a register together with the next
    one. The register is not used in the second address. -/
inductive Paired (T : List Fn) (V : List Var) (f : Fn) (k : Nat) (A : Abs) (pc : Nat) (guard : Bool) :
    List Nat → Asm.Instruction → Asm.Instruction → Prop
  | mk {i i' r a b m1 m2 op1 op2} {n : Size} (form : AsmexpandProof.Raw.pair i i' = some (r,a,b,n.bytes))
      (load : f.fetch pc = some ⟨m1,op1⟩) (source : Operand T V f (pc+m1) (.take n (num r)) a op1)
      (store : f.fetch (pc+m1) = some ⟨m2,op2⟩) (target : Operand T V f (pc+m1+m2) (.store n (num r)) b op2)
      (sp : r ≠ .RSP) (free : r ∉ parts b) (evidence : guard = true ∨ A.Sourced n.bytes a ∧ A.Targeted n.bytes a b)
      (next : f.Flows (k+2) (A.through r n a b) (pc+m1+m2)) : Paired T V f k A pc guard [pc,pc+m1] i i'

def Size.of : Nat → Option Size
  | 1 => some .b1 | 2 => some .b2 | 4 => some .b4 | 8 => some .b8 | _ => none

theorem Size.of_bytes {n k} (h : Size.of k = some n) : n.bytes = k := by
  unfold Size.of at h
  split at h <;> first | (cases h; rfl) | contradiction

def certifyOperand (V : List Var) (f : Fn) (next : Nat) (m : Move) (a : Addrmode) (op : Op) : Bool :=
  match address a with
  | some x => decide (op = m.at x)
  | none => match a, op with
    | .Addrmode none none (.inr (id,o)), .rip m' disp => decide (m' = m) && refers [] V f id o next disp
    | _, _ => false

theorem certifyOperand_sound {T V f next m a op} (h : certifyOperand V f next m a op = true) : Operand T V f next m a op := by
  unfold certifyOperand at h
  split at h
  · next hx =>
    rw [of_decide_eq_true h]
    exact .direct hx
  · split at h <;> try contradiction
    obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
    rw [of_decide_eq_true h1]
    exact .symbol (refers_sound h2).variable

def certifyPair (V : List Var) (f : Fn) (k : Nat) (A : Abs) (pc : Nat) (guard : Bool) (emits : List Nat)
    (i i' : Asm.Instruction) : Bool :=
  match AsmexpandProof.Raw.pair i i', f.fetch pc with
  | some (r,a,b,w), some ⟨m1,op1⟩ =>
    match Size.of w, f.fetch (pc+m1) with
    | some n, some ⟨m2,op2⟩ =>
      certifyOperand V f (pc+m1) (.take n (num r)) a op1 && certifyOperand V f (pc+m1+m2) (.store n (num r)) b op2 &&
        decide (r ≠ .RSP ∧ r ∉ parts b ∧ emits = [pc,pc+m1] ∧
          (guard = true ∨ A.Sourced n.bytes a ∧ A.Targeted n.bytes a b)) &&
        f.flows (k+2) (A.through r n a b) (pc+m1+m2)
    | _, _ => false
  | _, _ => false

theorem certifyPair_sound {T V f k A pc guard emits i i'} (h : certifyPair V f k A pc guard emits i i' = true) :
    Paired T V f k A pc guard emits i i' := by
  unfold certifyPair at h
  split at h <;> try contradiction
  next hp hf =>
  split at h <;> try contradiction
  next hw hf' =>
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1,h2⟩,h3,h4,rfl,h5⟩,h6⟩ := h
  rw [← Size.of_bytes hw] at hp
  exact .mk hp hf (certifyOperand_sound h1) hf' (certifyOperand_sound h2) h3 h4 h5 (Fn.flows_sound h6)

/-- All lines of one function, and the facts at its first instruction. -/
structure Fn.Sound (T : List Fn) (V : List Var) (f : Fn) : Prop where
  entry : f.Flows 0 (.entry f.given f.brief f.wide) 0
  line : ∀ (k : Nat) l A, f.lines[k]? = some l → l.abs = some A → A.Formed ∧
    (l.mark = false → Certified T V f k A l.pc l.guard l.emits l.instr) ∧
    (l.mark = true → ∃ l', f.lines[k+1]? = some l' ∧ Paired T V f k A l.pc l.guard l.emits l.instr l'.instr)

def Fn.sound (T : List Fn) (V : List Var) (f : Fn) : Bool :=
  f.flows 0 (.entry f.given f.brief f.wide) 0 && f.lines.zipIdx.all fun l =>
    match l.1.abs with
    | some A => decide A.Formed && if l.1.mark then
          match f.lines[l.2+1]? with
          | some l' => certifyPair V f l.2 A l.1.pc l.1.guard l.1.emits l.1.instr l'.instr
          | none => false
        else certify T V f l.2 A l.1
    | none => true

theorem Fn.sound_sound {T : List Fn} {V : List Var} {f : Fn} (h : f.sound T V = true) : f.Sound T V := by
  simp only [Fn.sound, Bool.and_eq_true] at h
  obtain ⟨he,hl⟩ := h
  refine ⟨Fn.flows_sound he,?_⟩
  intro k l A h hA
  have := List.all_eq_true.mp hl (l,k) (List.mem_zipIdx_iff_getElem?.mpr h)
  simp only [hA, Bool.and_eq_true, decide_eq_true_eq] at this
  obtain ⟨formed,h⟩ := this
  refine ⟨formed,fun hm => ?_,fun hm => ?_⟩
  · rw [hm, if_neg (by decide)] at h
    exact certify_sound h
  · rw [hm, if_pos rfl] at h
    split at h <;> try contradiction
    next l' hl' => exact ⟨l',hl',certifyPair_sound h⟩

end LCC.Binary.Calls
