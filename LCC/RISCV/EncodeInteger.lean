/-
  Uncompressed integer entry code, including return. The field round
  trip is proved. Correspondence between opcode selection and execution
  is tested separately against assembled GNU-format source.
-/
import LCC.RISCV.Encoding
import LCC.RISCV.CheckedMain

namespace LCC.RISCV.Encoding

def index (r : Reg) : X := BitVec.ofNat 5 r.mreg.number

theorem index_number (r : Reg) : (index r).toNat = r.mreg.number := by
  cases r <;> simp [index, Reg.mreg, MReg.number] <;> (try split) <;> omega

def aluFn : Alu → BitVec 3 × BitVec 7
  | .add => (0, 0)
  | .sub => (0, 32)
  | .mul => (0, 1)
  | .div => (4, 1)
  | .divu => (5, 1)
  | .rem => (6, 1)
  | .remu => (7, 1)
  | .and => (7, 0)
  | .or => (6, 0)
  | .xor => (4, 0)
  | .sll => (1, 0)
  | .sra => (5, 32)
  | .srl => (5, 0)

def comparison (d x y : X) (c : Physical.Comparison) : List Fields :=
  let first := match c.first with
    | .xor => 4#3 | .slt => 2#3 | .sltu => 3#3
  .reg false d first x y 0 :: match c.last with
    | none => []
    | some .sltiuOne => [.imm .imm d 3 d 1]
    | some .sltuZero => [.reg false d 3 0 d 0]

def constant (d : X) : LargeConstant.Step → Fields
  | .lui hi => .lui d hi
  | .slli12 => .imm .imm d 1 d 12
  | .addi lo => .imm .imm d 0 d lo

def instruction (t : Model) (i : Instruction) : List Fields :=
  let d := index i.dst
  let word := t.ptr64 && i.rhs.width == .w
  let imOp := if word then IOpcode.imm32 else IOpcode.imm
  match i.rhs with
  | .mov r => [.imm .imm d 0 (index r) 0]
  | .load _ lo => [.imm imOp d 0 0 lo]
  | .lui _ hi => [.lui d hi]
  | .addi _ lo => [.imm imOp d 0 d lo]
  | .li64 n => (LargeConstant.expand n).map (constant d)
  | .mulhu32 r => [.reg false d 3 d (index r) 1]
  | .alu _ op r =>
    let (f3, f7) := aluFn op
    [.reg (word && op.widthSensitive) d f3 d (index r) f7]
  | .test _ op r swap =>
    if swap then comparison d (index r) d (Physical.expand op)
    else comparison d d (index r) (Physical.expand op)
  | .xori _ lo => [.imm .imm d 4 d lo]
  | .neg _ => [.reg word d 0 0 d 32]
  | .slliw n => [.imm imOp d 1 d (BitVec.ofNat 12 n.val)]
  | .srliw n => [.imm imOp d 5 d (BitVec.ofNat 12 n.val)]
  | .sraiw n => [.imm imOp d 5 d (BitVec.ofNat 12 (1024 + n.val))]
  | .cvtl2w => [.imm .imm32 d 0 d 0]
  | .cvtw2l => []
  | .sllil32 => [.imm .imm d 1 d 32]
  | .srlil32 => [.imm .imm d 5 d 32]

def ret := Fields.imm .jalr 0 0 1 0

def block (t : Model) (code : Code) := code.flatMap (instruction t) ++ [ret]

def encodeBlock (t : Model) (code : Code) : Option (List Byte) := do
  guard (code.all (fun i => i.rhs.supported t))
  return encode (block t code)

theorem decode_block {t : Model} {code : Code} {bs : List Byte}
    (h : encodeBlock t code = some bs) : decode bs = some (block t code) := by
  unfold encodeBlock at h
  obtain ⟨_, _, eq⟩ := Option.bind_eq_some_iff.mp h
  cases eq
  exact decode_encode _

def checkedBytes (t : Model) (file source : String) : Option (List Byte) := do
  let a ← CheckedMain.compile t file source
  encodeBlock t a.code

/-- In addition to Cminor and register-level results, a successful raw
    entry decodes to the selected instruction fields and final JALR.
    This theorem does not interpret the opcodes or their control flow. -/
theorem checkedBytes_fields {t : Model} {file source : String} {bs : List Byte}
    (h : checkedBytes t file source = some bs) :
    ∃ a, CheckedMain.compile t file source = some a ∧
      decode bs = some (block t a.code) ∧
      (∀ effects, ProgramBehaves (Target.Cminor.withEffects t.target effects a.program)
        (.Terminates E0 a.result)) ∧
      ∀ hw, Physical.run t a.code hw (.arg 0) = a.result.signExtend t.xlen := by
  obtain ⟨a, ok, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, _, beh, run⟩ := CheckedMain.compile_correct ok
  exact ⟨a, ok, decode_block h, beh, run⟩

end LCC.RISCV.Encoding
