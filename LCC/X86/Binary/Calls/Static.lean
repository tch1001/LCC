/- A static certificate for a table of functions with stack frames. It is
   checked once per instruction, never by running the program, so neither
   recursion nor loops need fuel. Each line gives the frame size, where
   registers of the caller are saved and which still hold their value. -/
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
  deriving DecidableEq, Repr

def Abs.entry : Abs := ⟨0,[],callee,false,none,[]⟩

/-- Everything B claims is among the claims of A. -/
def Abs.Entails (A B : Abs) : Prop :=
  B.frame = A.frame ∧ (∀ x ∈ B.saved, x ∈ A.saved) ∧ (∀ r ∈ B.kept, r ∈ A.kept) ∧
    (B.link = true → A.link = true) ∧ (B.slot = none ∨ B.slot = A.slot) ∧ ∀ r ∈ B.plain, r ∈ A.plain

instance (A B : Abs) : Decidable (A.Entails B) := by unfold Abs.Entails; infer_instance

/-- Slots lie in the frame, and only registers of the caller are tracked. -/
def Abs.Formed (A : Abs) : Prop :=
  (∀ x ∈ A.saved, x.2 + 8 ≤ A.frame) ∧ (∀ o ∈ A.slot, o + 8 ≤ A.frame) ∧
    (∀ r ∈ A.kept, r ∈ callee) ∧ A.frame < 2147483648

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

structure Fn where
  id : Ident
  block : LCC.Block
  /-- Link-time address and bytes of the whole symbol. -/
  addr : Nat
  body : Bytes
  /-- Bytes of stack arguments read by the function. -/
  args : Nat
  lines : List Line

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
  | some ⟨_,some B,p,_⟩ => decide ((p : Int) = pc ∧ A.Entails B)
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

/-- Instructions whose result is never an address. -/
def integral : Asm.Instruction → Option Ireg
  | .Pmovl_ri d _ | .Pmovq_ri d _ | .Pmovsl_rr d _ | .Pmovzl_rr d _ | .Pmovzb_rr d _
  | .Pleal d _ | .Pimull_rr d _ | .Pimulq_rr d _ | .Pimull_ri d _ | .Pimulq_ri d _
  | .Pxorl_r d | .Pxorq_r d | .Psalq_ri d _ | .Pshrq_ri d _ | .Psarq_ri d _
  | .Psall_ri d _ | .Pshrl_ri d _ | .Psarl_ri d _ | .Pandq_ri d _ | .Pandq_rr d _
  | .Porq_ri d _ | .Porq_rr d _ | .Pxorq_ri d _ | .Pxorq_rr d _ | .Pnegq d | .Pnotq d => some d
  | _ => none

def Abs.after (A : Abs) (i : Asm.Instruction) (ops : List Op) : Abs :=
  let t := touched i ops
  { A with
    kept := A.kept.filter (· ∉ t)
    link := A.links i || (A.link && decide ((0 : Reg) ∉ t))
    plain := (integral i).toList.map num ++ A.plain.filter (· ∉ t) }

/-- Access through RSP at the given offset, or in the caller's frame. -/
def Abs.loaded (A : Abs) (ch : MemoryChunk) (d : Ireg) : Option Nat → Abs
  | some o => { A with
      kept := if ch ≠ .Mint32 ∧ (num d,o) ∈ A.saved then num d :: A.kept
        else A.kept.filter (· ≠ num d)
      link := if d = .RAX then decide (ch = .Mint64 ∧ A.slot = some o) else A.link
      plain := A.plain.filter (· ≠ num d) }
  | none => { A with
      kept := A.kept.filter (· ≠ num d)
      link := A.link && decide (d ≠ .RAX)
      plain := A.plain.filter (· ≠ num d) }

def Abs.stored (A : Abs) (ch : MemoryChunk) (r : Ireg) (o : Nat) : Abs :=
  { A with
    saved := if ch ≠ .Mint32 ∧ num r ∈ A.kept then (num r,o) :: A.saved else A.saved
    slot := if ch = .Mint64 ∧ r = .RAX ∧ A.link = true ∧ A.slot = none then some o else A.slot }

/-- After a call only registers of the caller are known. -/
def Abs.called (A : Abs) : Abs := { A with link := false, plain := [] }

inductive Access where
  | load (d : Ireg) (ch : MemoryChunk)
  | store (r : Ireg) (ch : MemoryChunk)

def access : Asm.Instruction → Option (Access × Addrmode)
  | .Pmovl_rm d a => some (.load d .Mint32,a)
  | .Pmovq_rm d a => some (.load d .Mint64,a)
  | .Pmov_rm_a d a => some (.load d .Many64,a)
  | .Pmovl_mr a r => some (.store r .Mint32,a)
  | .Pmovq_mr a r => some (.store r .Mint64,a)
  | .Pmov_mr_a a r => some (.store r .Many64,a)
  | _ => none

def width (ch : MemoryChunk) : Nat := if ch = .Mint32 then 4 else 8

/-- A direct transfer from the end `pc` of an instruction to a function. -/
def Target (T : List Fn) (f : Fn) (id : Ident) (pc : Nat) (disp : Int) (args : Nat) : Prop :=
  ∃ g ∈ T, g.id = id ∧ (f.addr : Int) + pc + disp = g.addr ∧ g.args ≤ args

def target (T : List Fn) (f : Fn) (id : Ident) (pc : Nat) (disp : Int) (args : Nat) : Bool :=
  T.any fun g => decide (g.id = id ∧ (f.addr : Int) + pc + disp = g.addr ∧ g.args ≤ args)

theorem target_sound {T f id pc disp args} (h : target T f id pc disp args = true) :
    Target T f id pc disp args := by
  obtain ⟨g,hg,h⟩ := List.any_eq_true.mp h
  exact ⟨g,hg,of_decide_eq_true h⟩

/-- Restored registers and frame, as required to leave a function. -/
def Abs.Restored (A : Abs) : Prop := A.frame = 0 ∧ ∀ r ∈ callee, r ∈ A.kept

instance (A : Abs) : Decidable A.Restored := by unfold Abs.Restored; infer_instance

/-- Evidence for one line: the bytes at its address decode to the machine
    form of the instruction, and every successor accepts the new facts. -/
inductive Certified (T : List Fn) (f : Fn) (k : Nat) (A : Abs) (pc : Nat) :
    List Nat → Asm.Instruction → Prop
  | plain {i ops emits pc'} (low : lower i = some ops) (code : f.follows ops pc = some (emits,pc'))
      (sp : rsp ∉ touched i ops) (integers : ∀ r ∈ scalars i, num r ∈ A.plain)
      (next : f.Reaches (k+1) (A.after i ops) pc') : Certified T f k A pc emits i
  | enter {n : LCC.Int64} {size} (code : f.fetch pc = some ⟨size,.alu true .sub rsp (.imm (I64.signed n))⟩)
      (small : n.toNat < 2147483648) (bare : A.frame = 0 ∧ A.saved = [] ∧ A.slot = none)
      (next : f.Reaches (k+1) { A with frame := n.toNat } (pc+size)) :
      Certified T f k A pc [pc] (.Psubq_ri .RSP n)
  | leave {n : LCC.Int64} {size} (code : f.fetch pc = some ⟨size,.alu true .add rsp (.imm (I64.signed n))⟩)
      (small : n.toNat < 2147483648) (whole : A.frame = n.toNat)
      (next : f.Reaches (k+1) { A with frame := 0, saved := [], slot := none } (pc+size)) :
      Certified T f k A pc [pc] (.Paddq_ri .RSP n)
  | own {i d ch o size} (form : access i = some (.load d ch,.Addrmode (some .RSP) none (.inl (o : Nat))))
      (code : f.fetch pc = some ⟨size,.load (decide (ch ≠ .Mint32)) (num d) ⟨some rsp,none,(o : Nat)⟩⟩)
      (inside : o + width ch ≤ A.frame) (sp : d ≠ .RSP)
      (next : f.Reaches (k+1) (A.loaded ch d (some o)) (pc+size)) : Certified T f k A pc [pc] i
  | argument {i d ch o size} (form : access i = some (.load d ch,.Addrmode (some .RAX) none (.inl (o : Nat))))
      (code : f.fetch pc = some ⟨size,.load (decide (ch ≠ .Mint32)) (num d) ⟨some 0,none,(o : Nat)⟩⟩)
      (linked : A.link = true) (inside : o + width ch ≤ f.args) (sp : d ≠ .RSP)
      (next : f.Reaches (k+1) (A.loaded ch d none) (pc+size)) : Certified T f k A pc [pc] i
  | store {i r ch o size} (form : access i = some (.store r ch,.Addrmode (some .RSP) none (.inl (o : Nat))))
      (code : f.fetch pc = some ⟨size,.store (decide (ch ≠ .Mint32)) ⟨some rsp,none,(o : Nat)⟩ (num r)⟩)
      (clear : A.Clear o (width ch))
      (next : f.Reaches (k+1) (A.stored ch r o) (pc+size)) : Certified T f k A pc [pc] i
  | jump {l t size disp} (code : f.fetch pc = some ⟨size,.jmp none disp⟩)
      (label : label_pos l 0 f.code = some (t : Nat))
      (next : f.Reaches t A (pc+size+disp)) : Certified T f k A pc [pc] (.Pjmp_l l)
  | branch {c l t size disp} (code : f.fetch pc = some ⟨size,.jmp (some (cc c)) disp⟩)
      (label : label_pos l 0 f.code = some (t : Nat))
      (next : f.Reaches t A (pc+size+disp)) (other : f.Reaches (k+1) A (pc+size)) :
      Certified T f k A pc [pc] (.Pjcc c l)
  | call {id sg size disp} (code : f.fetch pc = some ⟨size,.call disp⟩)
      (goal : Target T f id (pc+size) disp A.frame)
      (next : f.Reaches (k+1) A.called (pc+size)) : Certified T f k A pc [pc] (.Pcall_s id sg)
  | tail {id sg size disp} (code : f.fetch pc = some ⟨size,.jmp none disp⟩)
      (goal : Target T f id (pc+size) disp f.args) (restored : A.Restored) :
      Certified T f k A pc [pc] (.Pjmp_s id sg)
  | ret {size} (code : f.fetch pc = some ⟨size,.ret⟩) (restored : A.Restored) :
      Certified T f k A pc [pc] .Pret

/-! ## Checking -/

def certifyPlain (f : Fn) (k : Nat) (A : Abs) (pc : Nat) (emits : List Nat) (i : Asm.Instruction) : Bool :=
  match lower i with
  | some ops =>
    match f.follows ops pc with
    | some (es,pc') => decide (es = emits ∧ rsp ∉ touched i ops ∧ ∀ r ∈ scalars i, num r ∈ A.plain) &&
        f.reaches (k+1) (A.after i ops) pc'
    | none => false
  | none => false

def certifyAccess (f : Fn) (k : Nat) (A : Abs) (pc : Nat) (i : Asm.Instruction) : Bool :=
  match access i, f.fetch pc with
  | some (.load d ch,.Addrmode (some b) none (.inl o)), some ⟨size,op⟩ =>
    decide (0 ≤ o ∧ d ≠ .RSP ∧
      op = .load (decide (ch ≠ .Mint32)) (num d) ⟨some (num b),none,o⟩) &&
    if b = .RSP then decide (o.toNat + width ch ≤ A.frame) &&
      f.reaches (k+1) (A.loaded ch d (some o.toNat)) (pc+size)
    else decide (b = .RAX ∧ A.link = true ∧ o.toNat + width ch ≤ f.args) &&
      f.reaches (k+1) (A.loaded ch d none) (pc+size)
  | some (.store r ch,.Addrmode (some .RSP) none (.inl o)), some ⟨size,op⟩ =>
    decide (0 ≤ o ∧ A.Clear o.toNat (width ch) ∧
      op = .store (decide (ch ≠ .Mint32)) ⟨some rsp,none,o⟩ (num r)) &&
      f.reaches (k+1) (A.stored ch r o.toNat) (pc+size)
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
      A.frame = 0 ∧ A.saved = [] ∧ A.slot = none) &&
      f.reaches (k+1) { A with frame := n.toNat } (pc+size)
  | .leave n => decide (op = .alu true .add rsp (.imm (I64.signed n)) ∧ n.toNat < 2147483648 ∧
      A.frame = n.toNat) &&
      f.reaches (k+1) { A with frame := 0, saved := [], slot := none } (pc+size)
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
    match op with
    | .call disp => target T f id (pc+size) disp A.frame && f.reaches (k+1) A.called (pc+size)
    | _ => false
  | .tail id _ =>
    match op with
    | .jmp none disp => target T f id (pc+size) disp f.args && decide A.Restored
    | _ => false
  | .ret => decide (op = .ret ∧ A.Restored)

def certify (T : List Fn) (f : Fn) (k : Nat) (A : Abs) (l : Line) : Bool :=
  certifyPlain f k A l.pc l.emits l.instr ||
    decide (l.emits = [l.pc]) &&
      (certifyAccess f k A l.pc l.instr ||
        match f.fetch l.pc, control l.instr with
        | some i, some c => certifyControl T f k A l.pc i.size i.op c
        | _, _ => false)

theorem certifyPlain_sound {T f k A pc emits i} (h : certifyPlain f k A pc emits i = true) :
    Certified T f k A pc emits i := by
  unfold certifyPlain at h
  split at h <;> try contradiction
  next ops hl =>
  split at h <;> try contradiction
  next es pc' hf =>
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨rfl,sp,hs⟩,hn⟩ := h
  exact .plain hl hf sp hs (Fn.reaches_sound hn)

theorem certifyAccess_sound {T f k A pc i} (h : certifyAccess f k A pc i = true) :
    Certified T f k A pc [pc] i := by
  unfold certifyAccess at h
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

theorem certifyControl_sound {T f k A pc size op c} (hf : f.fetch pc = some ⟨size,op⟩)
    (h : certifyControl T f k A pc size op c = true) : Certified T f k A pc [pc] c.instr := by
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
    simp only [Bool.and_eq_true] at h
    exact .call hf (target_sound h.1) (Fn.reaches_sound h.2)
  case tail =>
    split at h <;> try contradiction
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact .tail hf (target_sound h.1) h.2
  case ret =>
    simp only [decide_eq_true_eq] at h
    obtain ⟨rfl,h⟩ := h
    exact .ret hf h

theorem certify_sound {T f k A l} (h : certify T f k A l = true) :
    Certified T f k A l.pc l.emits l.instr := by
  unfold certify at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact certifyPlain_sound h
  obtain ⟨he,h⟩ := Bool.and_eq_true_iff.mp h
  rw [of_decide_eq_true he]
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact certifyAccess_sound h
  · split at h <;> try contradiction
    next hf hc =>
    rw [control_sound hc]
    exact certifyControl_sound hf h

/-- All lines of one function, and the facts at its first instruction. -/
structure Fn.Sound (T : List Fn) (f : Fn) : Prop where
  entry : f.Reaches 0 .entry 0
  line : ∀ (k : Nat) l A, f.lines[k]? = some l → l.abs = some A →
    A.Formed ∧ Certified T f k A l.pc l.emits l.instr

def Fn.sound (T : List Fn) (f : Fn) : Bool :=
  f.reaches 0 .entry 0 && f.lines.zipIdx.all fun l =>
    match l.1.abs with
    | some A => decide A.Formed && certify T f l.2 A l.1
    | none => true

theorem Fn.sound_sound {T : List Fn} {f : Fn} (h : f.sound T = true) : f.Sound T := by
  simp only [Fn.sound, Bool.and_eq_true] at h
  obtain ⟨he,hl⟩ := h
  refine ⟨Fn.reaches_sound he,?_⟩
  intro k l A h hA
  have := List.all_eq_true.mp hl (l,k) (List.mem_zipIdx_iff_getElem?.mpr h)
  simp only [hA, Bool.and_eq_true, decide_eq_true_eq] at this
  exact ⟨this.1,certify_sound this.2⟩

end LCC.Binary.Calls
