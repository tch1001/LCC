/- A static certificate for a table of functions with stack frames. It is
   checked once per instruction, never by running the program, so neither
   recursion nor loops need fuel. Each line gives the frame size, where
   registers of the caller are saved and which still hold their value, and
   which registers and slots hold neither a stack nor a code address.
   Accesses through such an address are accesses to a variable and never
   reach the stack. Other accesses through registers are accepted on lines
   marked as guarded, where the run of the Asm has to satisfy a condition. -/
import LCC.X86.Binary.Calls.Lower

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
  deriving DecidableEq, Repr

def Abs.entry (given : List Reg) : Abs := ⟨0,[],callee,false,none,[],given,[],(0,0)⟩

/-- Everything B claims is among the claims of A. -/
def Abs.Entails (A B : Abs) : Prop :=
  B.frame = A.frame ∧ (∀ x ∈ B.saved, x ∈ A.saved) ∧ (∀ r ∈ B.kept, r ∈ A.kept) ∧
    (B.link = true → A.link = true) ∧ (B.slot = none ∨ B.slot = A.slot) ∧
    (∀ r ∈ B.plain, r ∈ A.plain) ∧ (∀ r ∈ B.clean, r ∈ A.clean) ∧ (∀ o ∈ B.spill, o ∈ A.spill) ∧
    B.area = A.area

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
  /-- Whether RAX is clean on return. -/
  result : Bool
  lines : List Line

/-- A global variable: link-time address and bytes at program start. -/
structure Var where
  id : Ident
  block : LCC.Block
  addr : Nat
  bytes : Bytes

def Fn.code (f : Fn) : Asm.code := f.lines.map Line.instr

/-- Decode from the bytes of the linked image. -/
def Fn.fetch (f : Fn) (pc : Nat) : Option Instruction := decode.run ((f.body.drop pc).take 15)

/-- The given operations are found one after the other. -/
def Fn.follows (f : Fn) : List Op → Nat → Option (List Nat × Nat)
  | [], pc => some ([],pc)
  | op :: ops, pc =>
    match f.fetch pc with
    | some i => if i.op = op then (f.follows ops (pc+i.size)).map fun p => (pc :: p.1,p.2) else none
    | none => none

/-- Control may reach line k with these facts and this address. -/
def Fn.Reaches (f : Fn) (k : Nat) (A : Abs) (pc : Int) : Prop :=
  ∃ l B, f.lines[k]? = some l ∧ l.abs = some B ∧ (l.pc : Int) = pc ∧ A.Entails B

def Fn.reaches (f : Fn) (k : Nat) (A : Abs) (pc : Int) : Bool :=
  match f.lines[k]? with
  | some ⟨_,some B,p,_,_⟩ => decide ((p : Int) = pc ∧ A.Entails B)
  | _ => false

theorem Fn.reaches_sound {f : Fn} {k A pc} (h : f.reaches k A pc = true) : f.Reaches k A pc := by
  unfold Fn.reaches at h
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
  | .Pnegq d | .Pnotq d | .Psetcc _ d => [d]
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

def Abs.after (A : Abs) (i : Asm.Instruction) (ops : List Op) : Abs :=
  let t := touched i ops
  let ints := (integral i).map num
  { A with
    kept := A.kept.filter (· ∉ t)
    link := A.links i || (A.link && decide ((0 : Reg) ∉ t))
    plain := ints ++ A.plain.filter (· ∉ t)
    clean := ints ++ ((derived i).filter fun x => decide (∀ r ∈ x.2, num r ∈ A.clean)).toList.map (num ·.1) ++
      A.clean.filter (· ∉ t) }

/-- Access through RSP at the given offset, or in the caller's frame. -/
def Abs.loaded (A : Abs) (ch : MemoryChunk) (d : Ireg) (o : Option Nat) : Abs :=
  let other (rs : List Reg) := rs.filter (· ≠ num d)
  { A with
    kept := if ch = .Many64 ∧ ∃ x ∈ A.saved, x.1 = num d ∧ some x.2 = o then num d :: A.kept else other A.kept
    link := if d = .RAX then decide (ch = .Mint64 ∧ o.isSome ∧ A.slot = o) else A.link
    plain := (if small ch then [num d] else []) ++ other A.plain
    clean := (if small ch ∨ ∃ p ∈ A.spill, some p = o then [num d] else []) ++ other A.clean }

/-- Access to a variable, or its address. -/
def Abs.fetched (A : Abs) (ch : MemoryChunk) (d : Ireg) : Abs :=
  let other (rs : List Reg) := rs.filter (· ≠ num d)
  { A with
    kept := other A.kept
    link := A.link && decide (d ≠ .RAX)
    plain := (if small ch then [num d] else []) ++ other A.plain
    clean := num d :: other A.clean }

def Abs.stored (A : Abs) (ch : MemoryChunk) (r : Ireg) (o : Nat) : Abs :=
  { A with
    saved := if ch = .Many64 ∧ num r ∈ A.kept then (num r,o) :: A.saved else A.saved
    slot := if ch = .Mint64 ∧ r = .RAX ∧ A.link = true ∧ A.slot = none then some o else A.slot
    spill := if small ch then A.spill else if num r ∈ A.clean then o :: A.spill
      else A.spill.filter fun p => decide (o + 8 ≤ p ∨ p + 8 ≤ o) }

/-- After a call only the registers of the caller are known, and RAX if the
    callee promises it. -/
def Abs.called (A : Abs) (result : Bool) : Abs :=
  { A with
    link := false
    plain := A.plain.filter (· ∈ callee)
    clean := (if result then [0] else []) ++ A.clean.filter (· ∈ callee) }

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

/-- A direct transfer from the end `pc` of an instruction to a function. -/
def Target (f g : Fn) (pc : Nat) (disp : Int) (args : Nat) (A : Abs) : Prop :=
  (f.addr : Int) + pc + disp = g.addr ∧ g.args ≤ args ∧ ∀ r ∈ g.given, r ∈ A.clean

instance (f g : Fn) (pc : Nat) (disp : Int) (args : Nat) (A : Abs) : Decidable (Target f g pc disp args A) := by
  unfold Target; infer_instance

/-- A RIP-relative operand of an instruction ending at `pc` denotes the
    given offset from a variable. -/
def Refers (V : List Var) (f : Fn) (id : Ident) (o : Ptrofs) (pc : Nat) (disp : Int) : Prop :=
  ∃ v ∈ V, v.id = id ∧ BitVec.ofInt 64 ((f.addr : Int) + pc + disp) = BitVec.ofNat 64 v.addr + o

def refers (V : List Var) (f : Fn) (id : Ident) (o : Ptrofs) (pc : Nat) (disp : Int) : Bool :=
  V.any fun v => decide (v.id = id ∧ BitVec.ofInt 64 ((f.addr : Int) + pc + disp) = BitVec.ofNat 64 v.addr + o)

theorem refers_sound {V f id o pc disp} (h : refers V f id o pc disp = true) :
    Refers V f id o pc disp := by
  obtain ⟨v,hv,h⟩ := List.any_eq_true.mp h
  exact ⟨v,hv,of_decide_eq_true h⟩

/-- Restored registers and frame, as required to leave a function. -/
def Abs.Restored (A : Abs) : Prop := A.frame = 0 ∧ ∀ r ∈ callee, r ∈ A.kept

instance (A : Abs) : Decidable A.Restored := by unfold Abs.Restored; infer_instance

/-- Evidence for one line: the bytes at its address decode to the machine
    form of the instruction, and every successor accepts the new facts. -/
inductive Certified (T : List Fn) (V : List Var) (f : Fn) (k : Nat) (A : Abs) (pc : Nat) (guard : Bool) :
    List Nat → Asm.Instruction → Prop
  | plain {i ops emits pc'} (low : lower i = some ops) (code : f.follows ops pc = some (emits,pc'))
      (sp : rsp ∉ touched i ops) (integers : ∀ r ∈ scalars i, num r ∈ A.plain)
      (next : f.Reaches (k+1) (A.after i ops) pc') : Certified T V f k A pc guard emits i
  | enter {n : LCC.Int64} {size area} (code : f.fetch pc = some ⟨size,.alu true .sub rsp (.imm (I64.signed n))⟩)
      (small : n.toNat < 2147483648) (bare : A.frame = 0 ∧ A.saved = [] ∧ A.slot = none ∧ A.spill = [])
      (next : f.Reaches (k+1) { A with frame := n.toNat, area := area } (pc+size)) :
      Certified T V f k A pc guard [pc] (.Psubq_ri .RSP n)
  | leave {n : LCC.Int64} {size} (code : f.fetch pc = some ⟨size,.alu true .add rsp (.imm (I64.signed n))⟩)
      (small : n.toNat < 2147483648) (whole : A.frame = n.toNat)
      (next : f.Reaches (k+1) { A with frame := 0, saved := [], slot := none, spill := [], area := (0,0) } (pc+size)) :
      Certified T V f k A pc guard [pc] (.Paddq_ri .RSP n)
  | own {i d ch o size} (form : access i = some (.load d ch,.Addrmode (some .RSP) none (.inl (o : Nat))))
      (code : f.fetch pc = some ⟨size,loadOp ch (num d) ⟨some rsp,none,(o : Nat)⟩⟩)
      (inside : o + width ch ≤ A.frame) (sp : d ≠ .RSP)
      (next : f.Reaches (k+1) (A.loaded ch d (some o)) (pc+size)) : Certified T V f k A pc guard [pc] i
  | argument {i d ch o size} (form : access i = some (.load d ch,.Addrmode (some .RAX) none (.inl (o : Nat))))
      (code : f.fetch pc = some ⟨size,loadOp ch (num d) ⟨some 0,none,(o : Nat)⟩⟩)
      (linked : A.link = true) (inside : o + width ch ≤ f.args) (sp : d ≠ .RSP)
      (next : f.Reaches (k+1) (A.loaded ch d none) (pc+size)) : Certified T V f k A pc guard [pc] i
  | store {i r ch o size} (form : access i = some (.store r ch,.Addrmode (some .RSP) none (.inl (o : Nat))))
      (code : f.fetch pc = some ⟨size,storeOp ch ⟨some rsp,none,(o : Nat)⟩ (num r)⟩)
      (clear : A.Clear o (width ch))
      (next : f.Reaches (k+1) (A.stored ch r o) (pc+size)) : Certified T V f k A pc guard [pc] i
  | read {i d ch a x size} (form : access i = some (.load d ch,a)) (place : address a = some x)
      (code : f.fetch pc = some ⟨size,loadOp ch (num d) x⟩) (clean : ∀ r ∈ parts a, num r ∈ A.clean)
      (sp : d ≠ .RSP) (next : f.Reaches (k+1) (A.fetched ch d) (pc+size)) : Certified T V f k A pc guard [pc] i
  | write {i r ch a x size} (form : access i = some (.store r ch,a)) (place : address a = some x)
      (code : f.fetch pc = some ⟨size,storeOp ch x (num r)⟩) (clean : ∀ r ∈ parts a, num r ∈ A.clean)
      (source : small ch = true ∨ num r ∈ A.clean)
      (next : f.Reaches (k+1) A (pc+size)) : Certified T V f k A pc guard [pc] i
  | readVar {i d ch id o disp size}
      (form : access i = some (.load d ch,.Addrmode none none (.inr (id,o))))
      (code : f.fetch pc = some ⟨size,.rip (.load (piece ch).1 (piece ch).2 (num d)) disp⟩)
      (place : Refers V f id o (pc+size) disp)
      (sp : d ≠ .RSP) (next : f.Reaches (k+1) (A.fetched ch d) (pc+size)) : Certified T V f k A pc guard [pc] i
  | writeVar {i r ch id o disp size}
      (form : access i = some (.store r ch,.Addrmode none none (.inr (id,o))))
      (code : f.fetch pc = some ⟨size,.rip (.store (piece ch).1 (num r)) disp⟩)
      (place : Refers V f id o (pc+size) disp) (source : small ch = true ∨ num r ∈ A.clean)
      (next : f.Reaches (k+1) A (pc+size)) : Certified T V f k A pc guard [pc] i
  | variable {d id o disp size} (code : f.fetch pc = some ⟨size,.rip (.lea (num d)) disp⟩)
      (place : Refers V f id o (pc+size) disp) (sp : d ≠ .RSP)
      (next : f.Reaches (k+1) (A.fetched .Mint64 d) (pc+size)) :
      Certified T V f k A pc guard [pc] (.Pleaq d (.Addrmode none none (.inr (id,o))))
  | symbol {d id disp size} (code : f.fetch pc = some ⟨size,.rip (.lea (num d)) disp⟩)
      (place : Refers V f id POfs.zero (pc+size) disp) (sp : d ≠ .RSP)
      (next : f.Reaches (k+1) (A.fetched .Mint64 d) (pc+size)) :
      Certified T V f k A pc guard [pc] (.Pmov_rs d id)
  | readAny {i d ch a x size} (checked : guard = true) (form : access i = some (.load d ch,a))
      (place : address a = some x) (code : f.fetch pc = some ⟨size,loadOp ch (num d) x⟩) (sp : d ≠ .RSP)
      (next : f.Reaches (k+1) (A.loaded ch d none) (pc+size)) : Certified T V f k A pc guard [pc] i
  | writeAny {i r ch a x size} (checked : guard = true) (form : access i = some (.store r ch,a))
      (place : address a = some x) (code : f.fetch pc = some ⟨size,storeOp ch x (num r)⟩)
      (next : f.Reaches (k+1) A (pc+size)) : Certified T V f k A pc guard [pc] i
  | compare {i ops emits pc'} (checked : guard = true) (kind : scalars i ≠ []) (low : lower i = some ops)
      (code : f.follows ops pc = some (emits,pc')) (sp : rsp ∉ touched i ops)
      (next : f.Reaches (k+1) (A.after i ops) pc') : Certified T V f k A pc guard emits i
  | jump {l t size disp} (code : f.fetch pc = some ⟨size,.jmp none disp⟩)
      (label : label_pos l 0 f.code = some (t : Nat))
      (next : f.Reaches t A (pc+size+disp)) : Certified T V f k A pc guard [pc] (.Pjmp_l l)
  | branch {c l t size disp} (code : f.fetch pc = some ⟨size,.jmp (some (cc c)) disp⟩)
      (label : label_pos l 0 f.code = some (t : Nat))
      (next : f.Reaches t A (pc+size+disp)) (other : f.Reaches (k+1) A (pc+size)) :
      Certified T V f k A pc guard [pc] (.Pjcc c l)
  | call {g sg size disp} (code : f.fetch pc = some ⟨size,.call disp⟩) (member : g ∈ T)
      (goal : Target f g (pc+size) disp A.frame A)
      (next : f.Reaches (k+1) (A.called g.result) (pc+size)) : Certified T V f k A pc guard [pc] (.Pcall_s g.id sg)
  | tail {g sg size disp} (code : f.fetch pc = some ⟨size,.jmp none disp⟩) (member : g ∈ T)
      (goal : Target f g (pc+size) disp f.args A) (result : f.result = true → g.result = true)
      (restored : A.Restored) : Certified T V f k A pc guard [pc] (.Pjmp_s g.id sg)
  | ret {size} (code : f.fetch pc = some ⟨size,.ret⟩) (restored : A.Restored)
      (result : f.result = true → (0 : Reg) ∈ A.clean) : Certified T V f k A pc guard [pc] .Pret

/-! ## Checking -/

def certifyPlain (f : Fn) (k : Nat) (A : Abs) (pc : Nat) (emits : List Nat) (i : Asm.Instruction) : Bool :=
  match lower i with
  | some ops =>
    match f.follows ops pc with
    | some (es,pc') => decide (es = emits ∧ rsp ∉ touched i ops ∧ ∀ r ∈ scalars i, num r ∈ A.plain) &&
        f.reaches (k+1) (A.after i ops) pc'
    | none => false
  | none => false

/-- The same without the condition on operands. -/
def certifyCompare (f : Fn) (k : Nat) (A : Abs) (pc : Nat) (emits : List Nat) (i : Asm.Instruction) : Bool :=
  match lower i with
  | some ops =>
    match f.follows ops pc with
    | some (es,pc') => decide (es = emits ∧ rsp ∉ touched i ops ∧ scalars i ≠ []) &&
        f.reaches (k+1) (A.after i ops) pc'
    | none => false
  | none => false

/-- Accesses to the frame and to the arguments of the function. -/
def certifyStack (f : Fn) (k : Nat) (A : Abs) (pc : Nat) (i : Asm.Instruction) : Bool :=
  match access i, f.fetch pc with
  | some (.load d ch,.Addrmode (some b) none (.inl o)), some ⟨size,op⟩ =>
    decide (0 ≤ o ∧ d ≠ .RSP ∧ op = loadOp ch (num d) ⟨some (num b),none,o⟩) &&
    if b = .RSP then decide (o.toNat + width ch ≤ A.frame) &&
      f.reaches (k+1) (A.loaded ch d (some o.toNat)) (pc+size)
    else decide (b = .RAX ∧ A.link = true ∧ o.toNat + width ch ≤ f.args) &&
      f.reaches (k+1) (A.loaded ch d none) (pc+size)
  | some (.store r ch,.Addrmode (some .RSP) none (.inl o)), some ⟨size,op⟩ =>
    decide (0 ≤ o ∧ A.Clear o.toNat (width ch) ∧ op = storeOp ch ⟨some rsp,none,o⟩ (num r)) &&
      f.reaches (k+1) (A.stored ch r o.toNat) (pc+size)
  | _, _ => false

/-- Accesses to variables. -/
def certifyData (V : List Var) (f : Fn) (k : Nat) (A : Abs) (pc : Nat) (i : Asm.Instruction) : Bool :=
  match f.fetch pc with
  | none => false
  | some ⟨size,op⟩ =>
    match access i with
    | some (.load d ch,.Addrmode none none (.inr (id,o))) =>
      match op with
      | .rip m disp => decide (m = .load (piece ch).1 (piece ch).2 (num d) ∧ d ≠ .RSP) &&
          refers V f id o (pc+size) disp && f.reaches (k+1) (A.fetched ch d) (pc+size)
      | _ => false
    | some (.store r ch,.Addrmode none none (.inr (id,o))) =>
      match op with
      | .rip m disp => decide (m = .store (piece ch).1 (num r) ∧ (small ch = true ∨ num r ∈ A.clean)) &&
          refers V f id o (pc+size) disp && f.reaches (k+1) A (pc+size)
      | _ => false
    | some (.load d ch,a) =>
      match address a with
      | some x => decide (op = loadOp ch (num d) x ∧ d ≠ .RSP ∧ ∀ r ∈ parts a, num r ∈ A.clean) &&
          f.reaches (k+1) (A.fetched ch d) (pc+size)
      | none => false
    | some (.store r ch,a) =>
      match address a with
      | some x => decide (op = storeOp ch x (num r) ∧ (∀ r ∈ parts a, num r ∈ A.clean) ∧
            (small ch = true ∨ num r ∈ A.clean)) && f.reaches (k+1) A (pc+size)
      | none => false
    | none =>
      match i, op with
      | .Pleaq d (.Addrmode none none (.inr (id,o))), .rip m disp => decide (m = .lea (num d) ∧ d ≠ .RSP) &&
          refers V f id o (pc+size) disp && f.reaches (k+1) (A.fetched .Mint64 d) (pc+size)
      | .Pmov_rs d id, .rip m disp => decide (m = .lea (num d) ∧ d ≠ .RSP) &&
          refers V f id POfs.zero (pc+size) disp && f.reaches (k+1) (A.fetched .Mint64 d) (pc+size)
      | _, _ => false

/-- Accesses through any register, for guarded lines. -/
def certifyAny (f : Fn) (k : Nat) (A : Abs) (pc : Nat) (i : Asm.Instruction) : Bool :=
  match access i, f.fetch pc with
  | some (.load d ch,a), some ⟨size,op⟩ =>
    match address a with
    | some x => decide (op = loadOp ch (num d) x ∧ d ≠ .RSP) && f.reaches (k+1) (A.loaded ch d none) (pc+size)
    | none => false
  | some (.store r ch,a), some ⟨size,op⟩ =>
    match address a with
    | some x => decide (op = storeOp ch x (num r)) && f.reaches (k+1) A (pc+size)
    | none => false
  | _, _ => false

inductive Control where
  | enter (n : LCC.Int64) | leave (n : LCC.Int64)
  | jump (l : label) | branch (c : Testcond) (l : label)
  | call (id : Ident) (sg : Signature) | tail (id : Ident) (sg : Signature)
  | ret

def Control.instr : Control → Asm.Instruction
  | .enter n => .Psubq_ri .RSP n
  | .leave n => .Paddq_ri .RSP n
  | .jump l => .Pjmp_l l
  | .branch c l => .Pjcc c l
  | .call id sg => .Pcall_s id sg
  | .tail id sg => .Pjmp_s id sg
  | .ret => .Pret

def control : Asm.Instruction → Option Control
  | .Psubq_ri r n => if r = .RSP then some (.enter n) else none
  | .Paddq_ri r n => if r = .RSP then some (.leave n) else none
  | .Pjmp_l l => some (.jump l)
  | .Pjcc c l => some (.branch c l)
  | .Pcall_s id sg => some (.call id sg)
  | .Pjmp_s id sg => some (.tail id sg)
  | .Pret => some .ret
  | _ => none

theorem control_sound {i c} (h : control i = some c) : i = c.instr := by
  cases i
  case Psubq_ri r n | Paddq_ri r n =>
    simp only [control] at h
    split at h
    · next e => cases h; subst e; rfl
    · contradiction
  case Pjmp_l | Pjcc | Pcall_s | Pjmp_s | Pret => cases h; rfl
  all_goals exact nomatch h

def certifyControl (T : List Fn) (f : Fn) (k : Nat) (A : Abs) (pc size : Nat) (op : Op) :
    Control → Bool
  | .enter n => decide (op = .alu true .sub rsp (.imm (I64.signed n)) ∧ n.toNat < 2147483648 ∧
      A.frame = 0 ∧ A.saved = [] ∧ A.slot = none ∧ A.spill = []) &&
      f.reaches (k+1) { A with frame := n.toNat, area := (f.lines[k+1]?.bind Line.abs).elim (0,0) Abs.area } (pc+size)
  | .leave n => decide (op = .alu true .add rsp (.imm (I64.signed n)) ∧ n.toNat < 2147483648 ∧
      A.frame = n.toNat) &&
      f.reaches (k+1) { A with frame := 0, saved := [], slot := none, spill := [], area := (0,0) } (pc+size)
  | .jump l =>
    match op, label_pos l 0 f.code with
    | .jmp none disp, some t => decide (0 ≤ t) && f.reaches t.toNat A (pc+size+disp)
    | _, _ => false
  | .branch c l =>
    match op, label_pos l 0 f.code with
    | .jmp (some n) disp, some t => decide (n = cc c ∧ 0 ≤ t) &&
        f.reaches t.toNat A (pc+size+disp) && f.reaches (k+1) A (pc+size)
    | _, _ => false
  | .call id _ =>
    match op, T.find? fun g => decide (g.id = id) with
    | .call disp, some g => decide (Target f g (pc+size) disp A.frame A) &&
        f.reaches (k+1) (A.called g.result) (pc+size)
    | _, _ => false
  | .tail id _ =>
    match op, T.find? fun g => decide (g.id = id) with
    | .jmp none disp, some g => decide (Target f g (pc+size) disp f.args A ∧
        (f.result = true → g.result = true) ∧ A.Restored)
    | _, _ => false
  | .ret => decide (op = .ret ∧ A.Restored ∧ (f.result = true → (0 : Reg) ∈ A.clean))

def certify (T : List Fn) (V : List Var) (f : Fn) (k : Nat) (A : Abs) (l : Line) : Bool :=
  certifyPlain f k A l.pc l.emits l.instr || l.guard && certifyCompare f k A l.pc l.emits l.instr ||
    decide (l.emits = [l.pc]) &&
      (certifyStack f k A l.pc l.instr || certifyData V f k A l.pc l.instr ||
        l.guard && certifyAny f k A l.pc l.instr ||
        match f.fetch l.pc, control l.instr with
        | some i, some c => certifyControl T f k A l.pc i.size i.op c
        | _, _ => false)

theorem certifyPlain_sound {T V f k A pc guard emits i} (h : certifyPlain f k A pc emits i = true) :
    Certified T V f k A pc guard emits i := by
  unfold certifyPlain at h
  split at h <;> try contradiction
  next ops hl =>
  split at h <;> try contradiction
  next es pc' hf =>
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨rfl,sp,hs⟩,hn⟩ := h
  exact .plain hl hf sp hs (Fn.reaches_sound hn)

theorem certifyCompare_sound {T V f k A pc emits i} (h : certifyCompare f k A pc emits i = true) :
    Certified T V f k A pc true emits i := by
  unfold certifyCompare at h
  split at h <;> try contradiction
  next ops hl =>
  split at h <;> try contradiction
  next es pc' hf =>
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨rfl,sp,hs⟩,hn⟩ := h
  exact .compare rfl hs hl hf sp (Fn.reaches_sound hn)

theorem certifyAny_sound {T V f k A pc i} (h : certifyAny f k A pc i = true) :
    Certified T V f k A pc true [pc] i := by
  unfold certifyAny at h
  split at h <;> try contradiction
  all_goals
    next ha hf =>
    split at h <;> try contradiction
    next x hx =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    first
      | (obtain ⟨⟨rfl,sp⟩,hn⟩ := h
         exact .readAny rfl ha hx hf sp (Fn.reaches_sound hn))
      | (obtain ⟨rfl,hn⟩ := h
         exact .writeAny rfl ha hx hf (Fn.reaches_sound hn))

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
      exact .own ha hf h.1 sp (Fn.reaches_sound h.2)
    · simp only [Bool.and_eq_true, decide_eq_true_eq, Int.toNat_natCast] at h
      obtain ⟨⟨rfl,hl,hi⟩,hn⟩ := h
      exact .argument ha hf hl hi sp (Fn.reaches_sound hn)
  · next r ch o size op ha hf =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨lo,hc,rfl⟩,hn⟩ := h
    obtain ⟨o,rfl⟩ := Int.eq_ofNat_of_zero_le lo
    exact .store ha hf hc (Fn.reaches_sound hn)

theorem certifyData_sound {T V f k A pc guard i} (h : certifyData V f k A pc i = true) :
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
    exact .readVar ha hf (refers_sound hr) sp (Fn.reaches_sound hn)
  · next r ch id o ha =>
    split at h <;> try contradiction
    next m disp =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨rfl,hs⟩,hr⟩,hn⟩ := h
    exact .writeVar ha hf (refers_sound hr) hs (Fn.reaches_sound hn)
  · next d ch a ha =>
    split at h <;> try contradiction
    next x hx =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨rfl,sp,hc⟩,hn⟩ := h
    exact .read ha hx hf hc sp (Fn.reaches_sound hn)
  · next r ch a ha =>
    split at h <;> try contradiction
    next x hx =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨rfl,hc,hs⟩,hn⟩ := h
    exact .write ha hx hf hc hs (Fn.reaches_sound hn)
  · split at h <;> try contradiction
    all_goals
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨rfl,sp⟩,hr⟩,hn⟩ := h
    first
      | exact .variable hf (refers_sound hr) sp (Fn.reaches_sound hn)
      | exact .symbol hf (refers_sound hr) sp (Fn.reaches_sound hn)

theorem certifyControl_sound {T V f k A pc guard size op c} (hf : f.fetch pc = some ⟨size,op⟩)
    (h : certifyControl T f k A pc size op c = true) : Certified T V f k A pc guard [pc] c.instr := by
  cases c <;> simp only [certifyControl] at h
  case enter | leave =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨rfl,hn,hb⟩,hg⟩ := h
    first
      | exact .enter hf hn hb (Fn.reaches_sound hg)
      | exact .leave hf hn hb (Fn.reaches_sound hg)
  case jump =>
    split at h <;> try contradiction
    next hl =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨lo,hg⟩ := h
    obtain ⟨t,rfl⟩ := Int.eq_ofNat_of_zero_le lo
    exact .jump hf hl (Fn.reaches_sound hg)
  case branch =>
    split at h <;> try contradiction
    next hl =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨rfl,lo⟩,hg⟩,ho⟩ := h
    obtain ⟨t,rfl⟩ := Int.eq_ofNat_of_zero_le lo
    exact .branch hf hl (Fn.reaches_sound hg) (Fn.reaches_sound ho)
  case call =>
    split at h <;> try contradiction
    next g hg =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have hid := List.find?_some (p := fun g : Fn => decide (g.id = _)) hg
    rw [← of_decide_eq_true hid]
    exact .call hf (List.mem_of_find?_eq_some hg) h.1 (Fn.reaches_sound h.2)
  case tail =>
    split at h <;> try contradiction
    next g hg =>
    simp only [decide_eq_true_eq] at h
    have hid := List.find?_some (p := fun g : Fn => decide (g.id = _)) hg
    rw [← of_decide_eq_true hid]
    exact .tail hf (List.mem_of_find?_eq_some hg) h.1 h.2.1 h.2.2
  case ret =>
    simp only [decide_eq_true_eq] at h
    obtain ⟨rfl,h,hr⟩ := h
    exact .ret hf h hr

theorem certify_sound {T V f k A l} (h : certify T V f k A l = true) :
    Certified T V f k A l.pc l.guard l.emits l.instr := by
  unfold certify at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · rcases Bool.or_eq_true_iff.mp h with h | h
    · exact certifyPlain_sound h
    · obtain ⟨hg,h⟩ := Bool.and_eq_true_iff.mp h
      rw [hg]
      exact certifyCompare_sound h
  obtain ⟨he,h⟩ := Bool.and_eq_true_iff.mp h
  rw [of_decide_eq_true he]
  rcases Bool.or_eq_true_iff.mp h with h | h
  · rcases Bool.or_eq_true_iff.mp h with h | h
    · rcases Bool.or_eq_true_iff.mp h with h | h
      · exact certifyStack_sound h
      · exact certifyData_sound h
    · obtain ⟨hg,h⟩ := Bool.and_eq_true_iff.mp h
      rw [hg]
      exact certifyAny_sound h
  · split at h <;> try contradiction
    next hf hc =>
    rw [control_sound hc]
    exact certifyControl_sound hf h

/-- All lines of one function, and the facts at its first instruction. -/
structure Fn.Sound (T : List Fn) (V : List Var) (f : Fn) : Prop where
  entry : f.Reaches 0 (.entry f.given) 0
  line : ∀ (k : Nat) l A, f.lines[k]? = some l → l.abs = some A →
    A.Formed ∧ Certified T V f k A l.pc l.guard l.emits l.instr

def Fn.sound (T : List Fn) (V : List Var) (f : Fn) : Bool :=
  f.reaches 0 (.entry f.given) 0 && f.lines.zipIdx.all fun l =>
    match l.1.abs with
    | some A => decide A.Formed && certify T V f l.2 A l.1
    | none => true

theorem Fn.sound_sound {T : List Fn} {V : List Var} {f : Fn} (h : f.sound T V = true) : f.Sound T V := by
  simp only [Fn.sound, Bool.and_eq_true] at h
  obtain ⟨he,hl⟩ := h
  refine ⟨Fn.reaches_sound he,?_⟩
  intro k l A h hA
  have := List.all_eq_true.mp hl (l,k) (List.mem_zipIdx_iff_getElem?.mpr h)
  simp only [hA, Bool.and_eq_true, decide_eq_true_eq] at this
  exact ⟨this.1,certify_sound this.2⟩

end LCC.Binary.Calls
