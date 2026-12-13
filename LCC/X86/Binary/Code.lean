/- Instruction-stream evidence for an object and its linked image.
   The layout proposal is untrusted. Acceptance requires the same marker
   positions to be derived by the stream relation on the actual bytes. -/
import LCC.X86.Binary.Encoding

namespace LCC.Binary
open Asm Elf

structure Input where
  name : Ident → String
  program : Asm.program
  obj : ByteArray
  exe : ByteArray

structure Location where
  obj : Symbol
  exe : Symbol
deriving Repr, DecidableEq

def Input.exported (u : Input) (id : Ident) : Bool :=
  decide (id ∈ u.program.prog_public)

abbrev Def := Ident × Globdef Asm.fundef Unit

/-- The frontend also retains unused external declarations. A transfer
    must target an internal definition with checked bytes. -/
def internal : Def → Bool
  | (_, .Gfun (.Internal _)) => true
  | _ => false

def definedIds (p : Asm.program) : List Ident :=
  (p.prog_defs.filter internal).map Prod.fst

def Located (u : Input) (id : Ident) (s : Location) : Prop :=
  id ∈ definedIds u.program ∧
  SymbolAt u.obj false (u.exported id) (u.name id) s.obj ∧
  SymbolAt u.exe true (u.exported id) (u.name id) s.exe ∧ Mapped u.exe s.exe

theorem Located.unique {u : Input} {id : Ident} {a b : Location}
    (ha : Located u id a) (hb : Located u id b) : a = b := by
  have h₁ := ha.2.1.unique hb.2.1
  have h₂ := ha.2.2.1.unique hb.2.2.1
  cases a; cases b
  simp_all only

def locate (u : Input) (id : Ident) : Option {s // Located u id s} :=
  if hm : id ∈ definedIds u.program then
    match ho : lookup u.obj false (u.exported id) (u.name id),
          he : lookup u.exe true (u.exported id) (u.name id) with
    | some a, some b =>
      if h : mapped u.exe b then
        some ⟨⟨a,b⟩, hm, lookup_sound ho, lookup_sound he, mapped_iff.mp h⟩
      else none
    | _, _ => none
  else none

abbrev Markers := List (label × Nat)

def mark (pc : Nat) : Instruction → Markers
  | .Plabel l => [(l,pc)]
  | _ => []

/-- One labelled jump, allowing either the byte or dword displacement.
    The target is relative to the *end* of the complete instruction. -/
inductive Branch : Instruction → label → Bytes → Nat → Prop
  | j8 {l} : Branch (.Pjmp_l l) l [0xeb] 1
  | j32 {l} : Branch (.Pjmp_l l) l [0xe9] 4
  | cc8 {l c} : Branch (.Pjcc c l) l [0x70 + cc c] 1
  | cc32 {l c} : Branch (.Pjcc c l) l [0x0f, 0x80 + cc c] 4

inductive Transfer : Instruction → Ident → Nat → Prop
  | call {id sg} : Transfer (.Pcall_s id sg) id 0xe8
  | tail {id sg} : Transfer (.Pjmp_s id sg) id 0xe9

/-- Short and near JMP encodings. Same-section jumps can already be
    resolved by the assembler, in which case no RELA is expected. -/
abbrev TailForm (op n : Nat) : Prop :=
  (op = 0xeb ∧ n = 1) ∨ (op = 0xe9 ∧ n = 4)

structure Fragment where
  obj : Bytes
  exe : Bytes
  rels : List Rela
deriving Repr

/-- Independent of layout search, assembler relaxation, or linker policy.
    Each target is specified by a signed decode of the bytes. Global calls
    must agree with both a PLT32 row in the object and an actual direct
    branch to the named symbol in the image. -/
inductive Encoded (u : Input) (s : Location) (marks : Markers) (pc : Nat) :
    Instruction → Fragment → Prop
  | plain {i xs} (h : Plain i xs) : Encoded u s marks pc i ⟨xs,xs,[]⟩
  | branch {i l op n dest disp}
      (form : Branch i l op n) (target : (l,dest) ∈ marks) (width : disp.length = n)
      (reach : (pc : Int) + op.length + n + signed disp = dest) :
      Encoded u s marks pc i ⟨op ++ disp,op ++ disp,[]⟩
  | global {i id op t disp}
      (form : Transfer i id op) (target : Located u id t)
      (table : s.obj.table = t.obj.table) (width : disp.length = 4)
      (reach : (s.exe.addr : Int) + pc + 5 + signed disp = t.exe.addr) :
      Encoded u s marks pc i
        ⟨[op,0,0,0,0], op :: disp, [direct (s.obj.addr + pc + 1) t.obj.index]⟩

  | resolved {id sg t op} {d : Bytes}
      (form : TailForm op d.length) (target : Located u id t)
      (sectionEq : s.obj.sec = t.obj.sec)
      (object : (s.obj.addr : Int) + pc + 1 + d.length + signed d = t.obj.addr)
      (linked : (s.exe.addr : Int) + pc + 1 + d.length + signed d = t.exe.addr) :
      Encoded u s marks pc (.Pjmp_s id sg) ⟨op :: d,op :: d,[]⟩

theorem Encoded.length_eq {u s marks pc i f} (h : Encoded u s marks pc i f) :
    f.obj.length = f.exe.length := by
  cases h with
  | plain | branch | resolved => rfl
  | global _ _ _ hw => simp [hw]

/-- Layout candidates, including branch-width choices, can be arbitrary.
    The checker looks at an opcode to propose a width but still verifies it. -/
def short (first : Nat) : Bool := first == 0xeb || (0x70 ≤ first && first ≤ 0x7f)

def proposedWidth (first : Nat) (i : Instruction) : Nat :=
  match i with
  | .Pjmp_l _ => if short first then 2 else 5
  | .Pjcc .. => if short first then 2 else 6
  | .Pcall_s .. => 5
  | .Pjmp_s .. => if first = 0xeb then 2 else 5
  | _ => ((encode i).map (fun v => v.val.length)).getD 0

def propose (b : ByteArray) (off : Nat) : Nat → Asm.code → Markers
  | _, [] => []
  | pc, i :: rest =>
    mark pc i ++ propose b off (pc + proposedWidth (byte b (off+pc)) i) rest

private def encodeBranch (u : Input) (s : Location) (marks : Markers) (pc : Nat)
    {i l op n} (form : Branch i l op n) : Option {f // Encoded u s marks pc i f} := do
  let dest ← marks.lookup l
  if ht : (l,dest) ∈ marks then
    let d := (dest : Int) - (pc + op.length + n : Nat)
    if h : Fits n d then
      some ⟨_, .branch form ht (imm_length n d) (by rw [signed_imm h]; dsimp [d]; omega)⟩
    else none
  else none

private def encodeTransfer (u : Input) (s : Location) (marks : Markers) (pc : Nat)
    {i id op} (form : Transfer i id op) : Option {f // Encoded u s marks pc i f} := do
  let ⟨t,ht⟩ ← locate u id
  if ht' : s.obj.table = t.obj.table then
    let d := (t.exe.addr : Int) - (s.exe.addr + pc + 5 : Nat)
    if h : Fits 4 d then
      some ⟨_, .global form ht ht' (imm_length 4 d)
        (by rw [signed_imm h]; dsimp [d]; omega)⟩
    else none
  else none

private def encodeResolved (u : Input) (s : Location) (marks : Markers) (pc : Nat)
    {id sg} (op n : Nat) (form : TailForm op n) :
    Option {f // Encoded u s marks pc (.Pjmp_s id sg) f} := do
  let ⟨t,ht⟩ ← locate u id
  let d := slice u.obj (s.obj.off u.obj + pc + 1) n
  if h : s.obj.sec = t.obj.sec ∧
      (s.obj.addr : Int) + pc + 1 + d.length + signed d = t.obj.addr ∧
      (s.exe.addr : Int) + pc + 1 + d.length + signed d = t.exe.addr then
    some ⟨_, .resolved (op := op) (d := d) (by simpa [d] using form) ht h.1 h.2.1 h.2.2⟩
  else none

def encodeAt (u : Input) (s : Location) (marks : Markers) (pc : Nat) :
    (i : Instruction) → Option {f // Encoded u s marks pc i f}
  | .Pcall_s .. => encodeTransfer u s marks pc .call
  | .Pjmp_s .. =>
    let off := s.obj.off u.obj + pc
    if byte u.obj off = 0xeb then encodeResolved u s marks pc 0xeb 1 (by decide)
    else if word u.obj (off+1) 4 = 0 then encodeTransfer u s marks pc .tail
    else encodeResolved u s marks pc 0xe9 4 (by decide)
  | .Pjmp_l .. => if short (byte u.obj (s.obj.off u.obj + pc)) then
      encodeBranch u s marks pc .j8 else encodeBranch u s marks pc .j32
  | .Pjcc .. => if short (byte u.obj (s.obj.off u.obj + pc)) then
      encodeBranch u s marks pc .cc8 else encodeBranch u s marks pc .cc32
  | i => (encode i).map fun v => ⟨_, .plain v.property⟩

structure Block extends Fragment where
  marks : Markers
deriving Repr

def empty : Block := ⟨⟨[],[],[]⟩,[]⟩

def prepend (pc : Nat) (i : Instruction) (f : Fragment) (b : Block) : Block :=
  ⟨⟨f.obj ++ b.obj, f.exe ++ b.exe, f.rels ++ b.rels⟩, mark pc i ++ b.marks⟩

/-- Exact concatenation with no padding, ignored opcodes or trailing bytes
    *inside* any validated symbol. `pc` is relative to that symbol. -/
inductive Stream (u : Input) (s : Location) (marks : Markers) :
    Nat → Asm.code → Block → Prop
  | nil {pc} : Stream u s marks pc [] empty
  | cons {pc i f rest b}
      (hd : Encoded u s marks pc i f)
      (tl : Stream u s marks (pc+f.obj.length) rest b) :
      Stream u s marks pc (i::rest) (prepend pc i f b)

theorem Stream.length_eq {u s marks pc c b} (h : Stream u s marks pc c b) :
    b.obj.length = b.exe.length := by
  induction h with
  | nil => rfl
  | cons hd _ ih => simp [prepend, hd.length_eq, ih]

def assemble (u : Input) (s : Location) (marks : Markers) :
    (pc : Nat) → (c : Asm.code) → Option {b // Stream u s marks pc c b}
  | _, [] => some ⟨_, .nil⟩
  | pc, i :: rest => do
    let ⟨f,hf⟩ ← encodeAt u s marks pc i
    let ⟨_,hb⟩ ← assemble u s marks (pc + f.obj.length) rest
    return ⟨_, .cons hf hb⟩

/-- The computed layout has no standing in this contract. The collected
    markers must *equal* the label environment used by every branch. -/
def Body (u : Input) (s : Location) (c : Asm.code) : Prop :=
  ∃ marks rs, (marks.map Prod.fst).Nodup ∧ Relocations u.obj s.obj rs ∧
    Stream u s marks 0 c ⟨⟨s.obj.bytes u.obj, s.exe.bytes u.exe, rs⟩,marks⟩

def checkBody (u : Input) (s : Location) (c : Asm.code) : Bool :=
  let marks := propose u.obj (s.obj.off u.obj) 0 c
  match assemble u s marks 0 c with
  | none => false
  | some ⟨b,_⟩ =>
    decide ((marks.map Prod.fst).Nodup) && checkRelocations u.obj s.obj b.rels &&
    decide (b.marks = marks ∧ b.obj = s.obj.bytes u.obj ∧ b.exe = s.exe.bytes u.exe)

theorem checkBody_sound {u s c} (h : checkBody u s c = true) : Body u s c := by
  unfold checkBody at h
  dsimp only at h
  split at h
  · contradiction
  next b hb _ =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hn,hr⟩,hm,ho,he⟩ := h
    refine ⟨_, b.rels, hn, checkRelocations_sound hr, ?_⟩
    have eq : b = ⟨⟨s.obj.bytes u.obj, s.exe.bytes u.exe, b.rels⟩,b.marks⟩ := by
      rw [← ho, ← he]
    rw [← hm, ← eq, hm]
    exact hb

end LCC.Binary
