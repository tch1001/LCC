/- AMD64 integer encoding relation for expanded LCC Asm. Only the forms
   listed here have witnesses. There is no generic "raw bytes" constructor. -/
import LCC.X86.Asm
import LCC.X86.Binary.Reloc

namespace LCC.Binary
open Asm

/-- Architectural numbering is different from the order of `Asm.Ireg`. -/
def reg : Ireg → Nat
  | .RAX => 0 | .RCX => 1 | .RDX => 2 | .RBX => 3
  | .RSP => 4 | .RBP => 5 | .RSI => 6 | .RDI => 7
  | .R8 => 8 | .R9 => 9 | .R10 => 10 | .R11 => 11
  | .R12 => 12 | .R13 => 13 | .R14 => 14 | .R15 => 15

theorem reg_lt (r : Ireg) : reg r < 16 := by cases r <;> decide

def cc : Testcond → Nat
  | .Cond_b => 2 | .Cond_ae => 3 | .Cond_e => 4 | .Cond_ne => 5
  | .Cond_be => 6 | .Cond_a => 7 | .Cond_p => 10 | .Cond_np => 11
  | .Cond_l => 12 | .Cond_ge => 13 | .Cond_le => 14 | .Cond_g => 15

def rex (w : Bool) (r x b : Nat) : Bytes :=
  let bits := (if w then 8 else 0) + 4 * (r/8) + 2 * (x/8) + b/8
  if bits = 0 then [] else [0x40 + bits]

/-- Without REX, byte codes 4..7 name AH through BH instead of SPL
    through DIL. Force the bare prefix even when no extension bit is set. -/
def byteRex (r x b byteReg : Nat) : Bytes :=
  let pre := rex false r x b
  if 4 ≤ byteReg ∧ byteReg < 8 ∧ pre = [] then [0x40] else pre

def modrm (modbits r rm : Nat) := 64*modbits + 8*(r%8) + rm%8

def rr (w : Bool) (opcode : Bytes) (r rm : Nat) : Bytes :=
  rex w r 0 rm ++ opcode ++ [modrm 3 r rm]

def byteRR (opcode : Bytes) (r rm : Nat) : Bytes :=
  byteRex r 0 rm rm ++ opcode ++ [modrm 3 r rm]

def testImm (d : Ireg) (n : LCC.Int32) : Bytes :=
  (if d = .RAX then [0xa9] else rr false [0xf7] 0 (reg d)) ++ digits 4 n.toNat

/-- Group 1 integer immediate, including sign-extended imm8 and the
    accumulator short encoding. The long operand form needs a signed imm32. -/
def group1 (w : Bool) (op : Nat) (d : Ireg) (x : Int) : Bytes :=
  if Fits 1 x then rr w [0x83] op (reg d) ++ imm 1 x
  else if d = .RAX then rex w 0 0 0 ++ [5 + 8*op] ++ imm 4 x
  else rr w [0x81] op (reg d) ++ imm 4 x

def imul (w : Bool) (d : Ireg) (x : Int) : Bytes :=
  if Fits 1 x then rr w [0x6b] (reg d) (reg d) ++ imm 1 x
  else rr w [0x69] (reg d) (reg d) ++ imm 4 x

def shift (w : Bool) (op : Nat) (d : Ireg) (x : Nat) : Bytes :=
  if x = 1 then rr w [0xd1] op (reg d)
  else rr w [0xc1] op (reg d) ++ [x]

def scaleBits : Int → Nat
  | 2 => 1 | 4 => 2 | 8 => 3 | _ => 0

abbrev ValidIndex (idx : Option (Ireg × Int)) : Prop :=
  match idx with
  | none => True
  | some (r,k) => r ≠ .RSP ∧ (k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 8)

instance (idx : Option (Ireg × Int)) : Decidable (ValidIndex idx) := by
  cases idx with
  | none => exact isTrue trivial
  | some p => unfold ValidIndex; cases p; dsimp only; infer_instance

/-- Single base, SIB with optional base, signed displacement. RBP/R13
    need an explicit zero displacement. RSP/R12 bases force a SIB byte.
    The 67 prefix is needed on LEA with 32-bit base/index registers. -/
def mem (a32 w : Bool) (op : Nat) (r : Ireg) (base : Option Ireg)
    (idx : Option (Ireg × Int)) (d : Int) : Bytes :=
  let b := base.map reg |>.getD 5
  let x := (idx.map fun i => reg i.1).getD 4
  let scale := (idx.map fun i => scaleBits i.2).getD 0
  -- An operand-size override precedes REX. The 0F escape follows it.
  let wordOp := op == 0x6689 || op == 0x668b
  let opcode := if wordOp then [op%256] else if 256 ≤ op then [op/256, op%256] else [op]
  let ext := if op = 0x88 ∨ op = 0x8a then byteRex (reg r) x b (reg r)
    else rex w (reg r) x b
  let pre := (if a32 then [0x67] else []) ++ (if wordOp then [0x66] else []) ++ ext ++ opcode
  let disp := if base.isNone then (0, imm 4 d)
    else if d = 0 ∧ b%8 ≠ 5 then (0, [])
    else if Fits 1 d then (1, imm 1 d)
    else (2, imm 4 d)
  let addr := if idx.isSome || b%8 == 4 then
      [modrm disp.1 (reg r) 4, modrm scale x b]
    else [modrm disp.1 (reg r) b]
  pre ++ addr ++ disp.2

inductive Memory (a32 w : Bool) (op : Nat) (r : Ireg) : Addrmode → Bytes → Prop
  | ref {b idx d} (present : b ≠ none ∨ idx ≠ none)
      (valid : ValidIndex idx) (fits : Fits 4 d) :
      Memory a32 w op r (.Addrmode b idx (.inl d)) (mem a32 w op r b idx d)

private def encodeMem (a32 w : Bool) (op : Nat) (r : Ireg) :
    (a : Addrmode) → Option {xs // Memory a32 w op r a xs}
  | .Addrmode b idx (.inl d) =>
    if h : (b ≠ none ∨ idx ≠ none) ∧ ValidIndex idx ∧ Fits 4 d then
      some ⟨_, .ref h.1 h.2.1 h.2.2⟩
    else none
  | _ => none

/-- Declarative encoding grammar for position-independent, nonbranching
    instruction fields. `Pret` is the ordinary near return. CFI and local
    labels have no bytes. MOVLS is the low-register view change and is
    also zero width. SETcc includes the zero extension. Jump and call operands are specified separately. -/
inductive Plain : Instruction → Bytes → Prop
  | ret : Plain .Pret [0xc3]
  | nop : Plain .Pnop [0x90]
  | cfi {n} : Plain (.Pcfi_adjust n) []
  | label {l} : Plain (.Plabel l) []
  | regmov {d s} : Plain (.Pmov_rr d s) (rr true [0x89] (reg s) (reg d))
  | movl {d n} : Plain (.Pmovl_ri d n)
      (rex false 0 0 (reg d) ++ [0xb8 + reg d%8] ++ digits 4 n.toNat)
  | movq32 {d n} (h : n.toNat < 2^32) : Plain (.Pmovq_ri d n)
      (rex false 0 0 (reg d) ++ [0xb8 + reg d%8] ++ digits 4 n.toNat)
  | movqs {d n} (h : Fits 4 (I64.signed n)) : Plain (.Pmovq_ri d n)
      (rr true [0xc7] 0 (reg d) ++ imm 4 (I64.signed n))
  | movabs {d n} : Plain (.Pmovq_ri d n)
      (rex true 0 0 (reg d) ++ [0xb8 + reg d%8] ++ digits 8 n.toNat)
  | leal {r a xs} (h : Memory true false 0x8d r a xs) : Plain (.Pleal r a) xs
  | leaq {r a xs} (h : Memory false true 0x8d r a xs) : Plain (.Pleaq r a) xs
  | loadl {r a xs} (h : Memory false false 0x8b r a xs) : Plain (.Pmovl_rm r a) xs
  | loadq {r a xs} (h : Memory false true 0x8b r a xs) : Plain (.Pmovq_rm r a) xs
  | saveLoad {r a xs} (h : Memory false true 0x8b r a xs) : Plain (.Pmov_rm_a r a) xs
  | storel {r a xs} (h : Memory false false 0x89 r a xs) : Plain (.Pmovl_mr a r) xs
  | storeq {r a xs} (h : Memory false true 0x89 r a xs) : Plain (.Pmovq_mr a r) xs
  | saveStore {r a xs} (h : Memory false true 0x89 r a xs) : Plain (.Pmov_mr_a a r) xs
  | movb_mr {r a xs} (h : Memory false false 0x88 r a xs) : Plain (.Pmovb_mr a r) xs
  | movw_mr {r a xs} (h : Memory false false 0x6689 r a xs) : Plain (.Pmovw_mr a r) xs
  | movb_rm {r a xs} (h : Memory false false 0x8a r a xs) : Plain (.Pmovb_rm r a) xs
  | movw_rm {r a xs} (h : Memory false false 0x668b r a xs) : Plain (.Pmovw_rm r a) xs
  | movsb_rm {r a xs} (h : Memory false false 0x0fbe r a xs) : Plain (.Pmovsb_rm r a) xs
  | movzb_rm {r a xs} (h : Memory false false 0x0fb6 r a xs) : Plain (.Pmovzb_rm r a) xs
  | movsw_rm {r a xs} (h : Memory false false 0x0fbf r a xs) : Plain (.Pmovsw_rm r a) xs
  | movzw_rm {r a xs} (h : Memory false false 0x0fb7 r a xs) : Plain (.Pmovzw_rm r a) xs
  | movsb_rr {d s} : Plain (.Pmovsb_rr d s) (byteRR [0x0f,0xbe] (reg d) (reg s))
  | movzb_rr {d s} : Plain (.Pmovzb_rr d s) (byteRR [0x0f,0xb6] (reg d) (reg s))
  | movsw_rr {d s} : Plain (.Pmovsw_rr d s) (rr false [0x0f,0xbf] (reg d) (reg s))
  | movzw_rr {d s} : Plain (.Pmovzw_rr d s) (rr false [0x0f,0xb7] (reg d) (reg s))
  | movsl_rr {d s} : Plain (.Pmovsl_rr d s) (rr true [0x63] (reg d) (reg s))
  | movzl_rr {d s} : Plain (.Pmovzl_rr d s) (rr false [0x89] (reg s) (reg d))
  | movls_rr {d} : Plain (.Pmovls_rr d) ([])
  | testl_ri {d n} : Plain (.Ptestl_ri d n) (testImm d n)
  | setcc {c d} : Plain (.Psetcc c d) (byteRR [0x0f,0x90 + cc c] 0 (reg d) ++
       byteRR [0x0f,0xb6] (reg d) (reg d))
  | sall_rcl {d} : Plain (.Psall_rcl d) (rr false [0xd3] 4 (reg d))
  | salq_rcl {d} : Plain (.Psalq_rcl d) (rr true [0xd3] 4 (reg d))
  | shrl_rcl {d} : Plain (.Pshrl_rcl d) (rr false [0xd3] 5 (reg d))
  | shrq_rcl {d} : Plain (.Pshrq_rcl d) (rr true [0xd3] 5 (reg d))
  | sarl_rcl {d} : Plain (.Psarl_rcl d) (rr false [0xd3] 7 (reg d))
  | sarq_rcl {d} : Plain (.Psarq_rcl d) (rr true [0xd3] 7 (reg d))
  | cltd : Plain .Pcltd [0x99]
  | cqto : Plain .Pcqto [0x48,0x99]
  | cmov {c d s} : Plain (.Pcmov c d s) (rr true [0x0f, 0x40 + cc c] (reg d) (reg s))
  | addl_rr {d s} : Plain (.Paddl_rr d s) (rr false [0x01] (reg s) (reg d))
  | subl_rr {d s} : Plain (.Psubl_rr d s) (rr false [0x29] (reg s) (reg d))
  | subq_rr {d s} : Plain (.Psubq_rr d s) (rr true [0x29] (reg s) (reg d))
  | andl_rr {d s} : Plain (.Pandl_rr d s) (rr false [0x21] (reg s) (reg d))
  | andq_rr {d s} : Plain (.Pandq_rr d s) (rr true [0x21] (reg s) (reg d))
  | orl_rr {d s} : Plain (.Porl_rr d s) (rr false [0x09] (reg s) (reg d))
  | orq_rr {d s} : Plain (.Porq_rr d s) (rr true [0x09] (reg s) (reg d))
  | xorl_rr {d s} : Plain (.Pxorl_rr d s) (rr false [0x31] (reg s) (reg d))
  | xorq_rr {d s} : Plain (.Pxorq_rr d s) (rr true [0x31] (reg s) (reg d))
  | cmpl_rr {d s} : Plain (.Pcmpl_rr d s) (rr false [0x39] (reg s) (reg d))
  | cmpq_rr {d s} : Plain (.Pcmpq_rr d s) (rr true [0x39] (reg s) (reg d))
  | testl_rr {d s} : Plain (.Ptestl_rr d s) (rr false [0x85] (reg s) (reg d))
  | testq_rr {d s} : Plain (.Ptestq_rr d s) (rr true [0x85] (reg s) (reg d))
  | xorl_r {d} : Plain (.Pxorl_r d) (rr false [0x31] (reg d) (reg d))
  | imull_rr {d s} : Plain (.Pimull_rr d s) (rr false [0x0f, 0xaf] (reg d) (reg s))
  | negl {d} : Plain (.Pnegl d) (rr false [0xf7] 3 (reg d))
  | notl {d} : Plain (.Pnotl d) (rr false [0xf7] 2 (reg d))
  | imull_r {d} : Plain (.Pimull_r d) (rr false [0xf7] 5 (reg d))
  | mull_r {d} : Plain (.Pmull_r d) (rr false [0xf7] 4 (reg d))
  | divl {d} : Plain (.Pdivl d) (rr false [0xf7] 6 (reg d))
  | idivl {d} : Plain (.Pidivl d) (rr false [0xf7] 7 (reg d))
  | sall_ri {d n} (h : n.toNat < 32) : Plain (.Psall_ri d n) (shift false 4 d n.toNat)
  | shrl_ri {d n} (h : n.toNat < 32) : Plain (.Pshrl_ri d n) (shift false 5 d n.toNat)
  | sarl_ri {d n} (h : n.toNat < 32) : Plain (.Psarl_ri d n) (shift false 7 d n.toNat)
  | rorl_ri {d n} (h : n.toNat < 32) : Plain (.Prorl_ri d n) (shift false 1 d n.toNat)
  | xorq_r {d} : Plain (.Pxorq_r d) (rr true [0x31] (reg d) (reg d))
  | imulq_rr {d s} : Plain (.Pimulq_rr d s) (rr true [0x0f, 0xaf] (reg d) (reg s))
  | negq {d} : Plain (.Pnegq d) (rr true [0xf7] 3 (reg d))
  | notq {d} : Plain (.Pnotq d) (rr true [0xf7] 2 (reg d))
  | imulq_r {d} : Plain (.Pimulq_r d) (rr true [0xf7] 5 (reg d))
  | mulq_r {d} : Plain (.Pmulq_r d) (rr true [0xf7] 4 (reg d))
  | divq {d} : Plain (.Pdivq d) (rr true [0xf7] 6 (reg d))
  | idivq {d} : Plain (.Pidivq d) (rr true [0xf7] 7 (reg d))
  | salq_ri {d n} (h : n.toNat < 64) : Plain (.Psalq_ri d n) (shift true 4 d n.toNat)
  | shrq_ri {d n} (h : n.toNat < 64) : Plain (.Pshrq_ri d n) (shift true 5 d n.toNat)
  | sarq_ri {d n} (h : n.toNat < 64) : Plain (.Psarq_ri d n) (shift true 7 d n.toNat)
  | rorq_ri {d n} (h : n.toNat < 64) : Plain (.Prorq_ri d n) (shift true 1 d n.toNat)
  | addl_ri {d n} : Plain (.Paddl_ri d n) (group1 false 0 d (I32.signed n))
  | addq_ri {d n} (h : Fits 4 (I64.signed n)) : Plain (.Paddq_ri d n) (group1 true 0 d (I64.signed n))
  | subl_ri {d n} : Plain (.Psubl_ri d n) (group1 false 5 d (I32.signed n))
  | subq_ri {d n} (h : Fits 4 (I64.signed n)) : Plain (.Psubq_ri d n) (group1 true 5 d (I64.signed n))
  | andl_ri {d n} : Plain (.Pandl_ri d n) (group1 false 4 d (I32.signed n))
  | andq_ri {d n} (h : Fits 4 (I64.signed n)) : Plain (.Pandq_ri d n) (group1 true 4 d (I64.signed n))
  | orl_ri {d n} : Plain (.Porl_ri d n) (group1 false 1 d (I32.signed n))
  | orq_ri {d n} (h : Fits 4 (I64.signed n)) : Plain (.Porq_ri d n) (group1 true 1 d (I64.signed n))
  | xorl_ri {d n} : Plain (.Pxorl_ri d n) (group1 false 6 d (I32.signed n))
  | xorq_ri {d n} (h : Fits 4 (I64.signed n)) : Plain (.Pxorq_ri d n) (group1 true 6 d (I64.signed n))
  | cmpl_ri {d n} : Plain (.Pcmpl_ri d n) (group1 false 7 d (I32.signed n))
  | cmpq_ri {d n} (h : Fits 4 (I64.signed n)) : Plain (.Pcmpq_ri d n) (group1 true 7 d (I64.signed n))
  | imull_ri {d n} : Plain (.Pimull_ri d n) (imul false d (I32.signed n))
  | imulq_ri {d n} (h : Fits 4 (I64.signed n)) : Plain (.Pimulq_ri d n) (imul true d (I64.signed n))

/-- A partial encoder which returns an encoding derivation with its bytes.
    No theorem relies on it finding every valid instruction form. -/
def encode : (i : Instruction) → Option {xs // Plain i xs}
  | .Pret => some ⟨_, .ret⟩
  | .Pnop => some ⟨_, .nop⟩
  | .Pcfi_adjust _ => some ⟨_, .cfi⟩
  | .Plabel _ => some ⟨_, .label⟩
  | .Pmov_rr _ _ => some ⟨_, .regmov⟩
  | .Pmovl_ri _ _ => some ⟨_, .movl⟩
  | .Pmovq_ri _ n =>
    if h : n.toNat < 2^32 then some ⟨_, .movq32 h⟩
    else if h : Fits 4 (I64.signed n) then some ⟨_, .movqs h⟩
    else some ⟨_, .movabs⟩
  | .Pmovb_mr a r => (encodeMem false false 0x88 r a).map fun v => ⟨_, .movb_mr v.2⟩
  | .Pmovw_mr a r => (encodeMem false false 0x6689 r a).map fun v => ⟨_, .movw_mr v.2⟩
  | .Pmovb_rm r a => (encodeMem false false 0x8a r a).map fun v => ⟨_, .movb_rm v.2⟩
  | .Pmovw_rm r a => (encodeMem false false 0x668b r a).map fun v => ⟨_, .movw_rm v.2⟩
  | .Pmovsb_rm r a => (encodeMem false false 0x0fbe r a).map fun v => ⟨_, .movsb_rm v.2⟩
  | .Pmovzb_rm r a => (encodeMem false false 0x0fb6 r a).map fun v => ⟨_, .movzb_rm v.2⟩
  | .Pmovsw_rm r a => (encodeMem false false 0x0fbf r a).map fun v => ⟨_, .movsw_rm v.2⟩
  | .Pmovzw_rm r a => (encodeMem false false 0x0fb7 r a).map fun v => ⟨_, .movzw_rm v.2⟩
  | .Pmovsb_rr _ _ => some ⟨_, .movsb_rr⟩
  | .Pmovzb_rr _ _ => some ⟨_, .movzb_rr⟩
  | .Pmovsw_rr _ _ => some ⟨_, .movsw_rr⟩
  | .Pmovzw_rr _ _ => some ⟨_, .movzw_rr⟩
  | .Pmovsl_rr _ _ => some ⟨_, .movsl_rr⟩
  | .Pmovzl_rr _ _ => some ⟨_, .movzl_rr⟩
  | .Pmovls_rr _ => some ⟨_, .movls_rr⟩
  | .Ptestl_ri _ _ => some ⟨_, .testl_ri⟩
  | .Psetcc _ _ => some ⟨_, .setcc⟩
  | .Psall_rcl _ => some ⟨_, .sall_rcl⟩
  | .Psalq_rcl _ => some ⟨_, .salq_rcl⟩
  | .Pshrl_rcl _ => some ⟨_, .shrl_rcl⟩
  | .Pshrq_rcl _ => some ⟨_, .shrq_rcl⟩
  | .Psarl_rcl _ => some ⟨_, .sarl_rcl⟩
  | .Psarq_rcl _ => some ⟨_, .sarq_rcl⟩
  | .Pcltd => some ⟨_, .cltd⟩
  | .Pcqto => some ⟨_, .cqto⟩
  | .Pcmov _ _ _ => some ⟨_, .cmov⟩
  | .Pleal r a => (encodeMem true false 0x8d r a).map fun v => ⟨_, .leal v.2⟩
  | .Pleaq r a => (encodeMem false true 0x8d r a).map fun v => ⟨_, .leaq v.2⟩
  | .Pmovl_rm r a => (encodeMem false false 0x8b r a).map fun v => ⟨_, .loadl v.2⟩
  | .Pmovq_rm r a => (encodeMem false true 0x8b r a).map fun v => ⟨_, .loadq v.2⟩
  | .Pmov_rm_a r a => (encodeMem false true 0x8b r a).map fun v => ⟨_, .saveLoad v.2⟩
  | .Pmovl_mr a r => (encodeMem false false 0x89 r a).map fun v => ⟨_, .storel v.2⟩
  | .Pmovq_mr a r => (encodeMem false true 0x89 r a).map fun v => ⟨_, .storeq v.2⟩
  | .Pmov_mr_a a r => (encodeMem false true 0x89 r a).map fun v => ⟨_, .saveStore v.2⟩
  | .Paddl_rr _ _ => some ⟨_, .addl_rr⟩
  | .Psubl_rr _ _ => some ⟨_, .subl_rr⟩
  | .Psubq_rr _ _ => some ⟨_, .subq_rr⟩
  | .Pandl_rr _ _ => some ⟨_, .andl_rr⟩
  | .Pandq_rr _ _ => some ⟨_, .andq_rr⟩
  | .Porl_rr _ _ => some ⟨_, .orl_rr⟩
  | .Porq_rr _ _ => some ⟨_, .orq_rr⟩
  | .Pxorl_rr _ _ => some ⟨_, .xorl_rr⟩
  | .Pxorq_rr _ _ => some ⟨_, .xorq_rr⟩
  | .Pcmpl_rr _ _ => some ⟨_, .cmpl_rr⟩
  | .Pcmpq_rr _ _ => some ⟨_, .cmpq_rr⟩
  | .Ptestl_rr _ _ => some ⟨_, .testl_rr⟩
  | .Ptestq_rr _ _ => some ⟨_, .testq_rr⟩
  | .Pxorl_r _ => some ⟨_, .xorl_r⟩
  | .Pimull_rr _ _ => some ⟨_, .imull_rr⟩
  | .Pnegl _ => some ⟨_, .negl⟩
  | .Pnotl _ => some ⟨_, .notl⟩
  | .Pimull_r _ => some ⟨_, .imull_r⟩
  | .Pmull_r _ => some ⟨_, .mull_r⟩
  | .Pdivl _ => some ⟨_, .divl⟩
  | .Pidivl _ => some ⟨_, .idivl⟩
  | .Psall_ri _ n => if h : n.toNat < 32 then some ⟨_, .sall_ri h⟩ else none
  | .Pshrl_ri _ n => if h : n.toNat < 32 then some ⟨_, .shrl_ri h⟩ else none
  | .Psarl_ri _ n => if h : n.toNat < 32 then some ⟨_, .sarl_ri h⟩ else none
  | .Prorl_ri _ n => if h : n.toNat < 32 then some ⟨_, .rorl_ri h⟩ else none
  | .Pxorq_r _ => some ⟨_, .xorq_r⟩
  | .Pimulq_rr _ _ => some ⟨_, .imulq_rr⟩
  | .Pnegq _ => some ⟨_, .negq⟩
  | .Pnotq _ => some ⟨_, .notq⟩
  | .Pimulq_r _ => some ⟨_, .imulq_r⟩
  | .Pmulq_r _ => some ⟨_, .mulq_r⟩
  | .Pdivq _ => some ⟨_, .divq⟩
  | .Pidivq _ => some ⟨_, .idivq⟩
  | .Psalq_ri _ n => if h : n.toNat < 64 then some ⟨_, .salq_ri h⟩ else none
  | .Pshrq_ri _ n => if h : n.toNat < 64 then some ⟨_, .shrq_ri h⟩ else none
  | .Psarq_ri _ n => if h : n.toNat < 64 then some ⟨_, .sarq_ri h⟩ else none
  | .Prorq_ri _ n => if h : n.toNat < 64 then some ⟨_, .rorq_ri h⟩ else none
  | .Paddl_ri _ _ => some ⟨_, .addl_ri⟩
  | .Paddq_ri _ n => if h : Fits 4 (I64.signed n) then some ⟨_, .addq_ri h⟩ else none
  | .Psubl_ri _ _ => some ⟨_, .subl_ri⟩
  | .Psubq_ri _ n => if h : Fits 4 (I64.signed n) then some ⟨_, .subq_ri h⟩ else none
  | .Pandl_ri _ _ => some ⟨_, .andl_ri⟩
  | .Pandq_ri _ n => if h : Fits 4 (I64.signed n) then some ⟨_, .andq_ri h⟩ else none
  | .Porl_ri _ _ => some ⟨_, .orl_ri⟩
  | .Porq_ri _ n => if h : Fits 4 (I64.signed n) then some ⟨_, .orq_ri h⟩ else none
  | .Pxorl_ri _ _ => some ⟨_, .xorl_ri⟩
  | .Pxorq_ri _ n => if h : Fits 4 (I64.signed n) then some ⟨_, .xorq_ri h⟩ else none
  | .Pcmpl_ri _ _ => some ⟨_, .cmpl_ri⟩
  | .Pcmpq_ri _ n => if h : Fits 4 (I64.signed n) then some ⟨_, .cmpq_ri h⟩ else none
  | .Pimull_ri _ _ => some ⟨_, .imull_ri⟩
  | .Pimulq_ri _ n => if h : Fits 4 (I64.signed n) then some ⟨_, .imulq_ri h⟩ else none
  | _ => none

theorem encode_sound {i : Instruction} {xs : Bytes}
    (h : (encode i).map Subtype.val = some xs) : Plain i xs := by
  obtain ⟨x, _, rfl⟩ := Option.map_eq_some_iff.mp h
  exact x.property

end LCC.Binary
