/-
  LCC — GNU assembly for the integer leaf subset.
  Word instructions follow riscV/TargetPrinter.ml, comparison and cast
  expansions follow riscV/Asmexpand.ml. Large constants use the assembler's
  li pseudo-instruction rather than placing constants in a data section.
-/
import LCC.RISCV.Leaf

namespace LCC.RISCV

def Model.supports (t : Model) (width : Width) := width == .w || t.ptr64

def Rhs.width : Rhs → Width
  | .load size _ | .lui size _ | .addi size _ | .alu size .. | .test size ..
  | .xori size _ | .neg size => size
  | .li64 _ | .cvtl2w | .cvtw2l | .sllil32 | .srlil32 => .l
  | .mulhu32 _ | .mov _ | .slliw _ | .srliw _ | .sraiw _ => .w

def Alu.mnemonic : Alu → String
  | .add => "add" | .sub => "sub" | .mul => "mul"
  | .div => "div" | .divu => "divu" | .rem => "rem" | .remu => "remu"
  | .and => "and" | .or => "or" | .xor => "xor"
  | .sll => "sll" | .sra => "sra" | .srl => "srl"

def Alu.widthSensitive : Alu → Bool
  | .and | .or | .xor => false
  | _ => true

def Reg.asmName (r : Reg) := r.mreg.asmName

def emitInstruction (t : Model) (i : Instruction) : Option String := do
  guard (t.supports i.rhs.width)
  guard ((match i.rhs with | .mulhu32 _ => !t.ptr64 | _ => true) = true)
  let dst := i.dst.asmName
  let suffix := if t.ptr64 && i.rhs.width == .w then "w" else ""
  let op3 := fun (op x y : String) => s!"\t{op}\t{dst}, {x}, {y}\n"
  let op2 := fun (op x : String) => s!"\t{op}\t{dst}, {x}\n"
  return match i.rhs with
  | .mov r => op2 "mv" r.asmName
  | .load _ lo => op3 ("addi" ++ suffix) "x0" (toString lo.toInt)
  | .lui _ hi => op2 "lui" (toString hi.toNat)
  | .addi _ lo => op3 ("addi" ++ suffix) dst (toString lo.toInt)
  | .mulhu32 r => op3 "mulhu" dst r.asmName
  | .li64 n => op2 "li" (toString n.toInt)
  | .alu _ op r =>
    op3 (op.mnemonic ++ if op.widthSensitive then suffix else "") dst r.asmName
  | .test _ op r swap =>
    let (x, y) := if swap then (r.asmName, dst) else (dst, r.asmName)
    match op with
    | .seq => op3 "xor" x y ++ op3 "sltiu" dst "1"
    | .sne => op3 "xor" x y ++ op3 "sltu" "x0" dst
    | .slt => op3 "slt" x y
    | .sltu => op3 "sltu" x y
  | .xori _ imm => op3 "xori" dst (toString imm.toInt)
  | .neg _ => op3 ("sub" ++ suffix) "x0" dst
  | .slliw n => op3 ("slli" ++ suffix) dst (toString n.val)
  | .srliw n => op3 ("srli" ++ suffix) dst (toString n.val)
  | .sraiw n => op3 ("srai" ++ suffix) dst (toString n.val)
  | .cvtl2w => op3 "addiw" dst "0"
  | .cvtw2l => ""
  | .sllil32 => op3 "slli" dst "32"
  | .srlil32 => op3 "srli" dst "32"

def validSymbol (name : String) : Bool :=
  match name.toList with
  | [] => false
  | c :: cs => (c.isAlpha || c == '_') && cs.all (fun x => x.isAlphanum || x == '_')

def emitBlock (t : Model) (name : String) (code : Code) : Option String := do
  guard (validSymbol name)
  let lines ← code.mapM (emitInstruction t)
  return s!"\t.text\n\t.p2align 2\n\t.globl {name}\n\t.type {name}, @function\n{name}:\n" ++
    String.join lines ++ s!"\tret\n\t.size {name}, .-{name}\n"

def emitLeaf (t : Model) (name : String) (f : Cminor.Function) : Option String :=
  (compileLeaf t f).bind (emitBlock t name)

theorem rv32_no_long {i : Instruction} {s : String}
    (h : emitInstruction .rv32 i = some s) : i.rhs.width = .w := by
  cases hw : i.rhs.width with
  | w => rfl
  | l => simp [emitInstruction, hw, Model.supports, Model.ptr64, Model.target, Target.ptr64,
               guard, failure] at h

end LCC.RISCV
