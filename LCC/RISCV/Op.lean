/- LCC — integer operation selection for the RISC-V leaf compiler.
   Width and signedness factor the word/long operator families in riscV/Op.v. -/
import LCC.Backend.Cminor
import LCC.RISCV.Immediate

namespace LCC.RISCV

inductive Binary where
  | alu (width : Width) (op : Alu)
  | cmp (width : Width) (unsigned : Bool) (c : Comparison)
  deriving DecidableEq, Repr

def Binary.signature : Binary → Width × Width × Width
  | .alu width .sll | .alu width .sra | .alu width .srl => (width, .w, width)
  | .alu width _ => (width, width, width)
  | .cmp width .. => (width, width, .w)

def selectBinary : Cminor.BinaryOperation → Option Binary
  | .Oadd => some (.alu .w .add)
  | .Osub => some (.alu .w .sub)
  | .Omul => some (.alu .w .mul)
  | .Odiv => some (.alu .w .div)
  | .Odivu => some (.alu .w .divu)
  | .Omod => some (.alu .w .rem)
  | .Omodu => some (.alu .w .remu)
  | .Oand => some (.alu .w .and)
  | .Oor => some (.alu .w .or)
  | .Oxor => some (.alu .w .xor)
  | .Oshl => some (.alu .w .sll)
  | .Oshr => some (.alu .w .sra)
  | .Oshru => some (.alu .w .srl)
  | .Oaddl => some (.alu .l .add)
  | .Osubl => some (.alu .l .sub)
  | .Omull => some (.alu .l .mul)
  | .Odivl => some (.alu .l .div)
  | .Odivlu => some (.alu .l .divu)
  | .Omodl => some (.alu .l .rem)
  | .Omodlu => some (.alu .l .remu)
  | .Oandl => some (.alu .l .and)
  | .Oorl => some (.alu .l .or)
  | .Oxorl => some (.alu .l .xor)
  | .Oshll => some (.alu .l .sll)
  | .Oshrl => some (.alu .l .sra)
  | .Oshrlu => some (.alu .l .srl)
  | .Ocmp c => some (.cmp .w false c)
  | .Ocmpu c => some (.cmp .w true c)
  | .Ocmpl c => some (.cmp .l false c)
  | .Ocmplu c => some (.cmp .l true c)
  | _ => none

def cmpValue (width : Width) (unsigned : Bool) (c : Comparison) (x y : Datum) : Datum :=
  match width, x, y with
  | .w, .word a, .word b => boolWord ((if unsigned then I32.cmpu else I32.cmp) c a b)
  | .l, .long a, .long b => boolWord ((if unsigned then I64.cmpu else I64.cmp) c a b)
  | _, _, _ => .undef

def Binary.eval : Binary → Datum → Datum → Datum
  | .alu width op => aluValue width op
  | .cmp width unsigned c => cmpValue width unsigned c

def binaryCode (d r : Reg) : Binary → Code
  | .alu width op => [⟨d, .alu width op r⟩]
  | .cmp width unsigned c =>
    let lt := if unsigned then Test.sltu else Test.slt
    match c with
    | .Ceq => [⟨d, .test width .seq r false⟩]
    | .Cne => [⟨d, .test width .sne r false⟩]
    | .Clt => [⟨d, .test width lt r false⟩]
    | .Cle => [⟨d, .test width lt r true⟩, ⟨d, .xori .w 1⟩]
    | .Cgt => [⟨d, .test width lt r true⟩]
    | .Cge => [⟨d, .test width lt r false⟩, ⟨d, .xori .w 1⟩]

inductive Unary where
  | cast8s | cast8u | cast16s | cast16u
  | neg (width : Width)
  | not (width : Width)
  | low | signed | unsigned
  deriving DecidableEq, Repr

def Unary.signature : Unary → Width × Width
  | .neg width | .not width => (width, width)
  | .low => (.l, .w)
  | .signed | .unsigned => (.w, .l)
  | _ => (.w, .w)

def selectUnary : Cminor.UnaryOperation → Option Unary
  | .Ocast8signed => some .cast8s
  | .Ocast8unsigned => some .cast8u
  | .Ocast16signed => some .cast16s
  | .Ocast16unsigned => some .cast16u
  | .Onegint => some (.neg .w)
  | .Onotint => some (.not .w)
  | .Onegl => some (.neg .l)
  | .Onotl => some (.not .l)
  | .Ointoflong => some .low
  | .Olongofint => some .signed
  | .Olongofintu => some .unsigned
  | _ => none

def Unary.eval (op : Unary) (x : Datum) : Datum :=
  let a := x.toVal
  Datum.project (match op with
  | .cast8s => Val.sign_ext 8 a
  | .cast8u => Val.zero_ext 8 a
  | .cast16s => Val.sign_ext 16 a
  | .cast16u => Val.zero_ext 16 a
  | .neg .w => Val.negint a
  | .not .w => Val.notint a
  | .neg .l => Val.negl a
  | .not .l => Val.notl a
  | .low => Val.loword a
  | .signed => Val.longofint a
  | .unsigned => Val.longofintu a)

def unaryCode (d : Reg) : Unary → Code
  | .cast8s => [⟨d, .slliw 24⟩, ⟨d, .sraiw 24⟩]
  | .cast8u => [⟨d, .slliw 24⟩, ⟨d, .srliw 24⟩]
  | .cast16s => [⟨d, .slliw 16⟩, ⟨d, .sraiw 16⟩]
  | .cast16u => [⟨d, .slliw 16⟩, ⟨d, .srliw 16⟩]
  | .neg width => [⟨d, .neg width⟩]
  | .not width => [⟨d, .xori width (-1)⟩]
  | .low => [⟨d, .cvtl2w⟩]
  | .signed => [⟨d, .cvtw2l⟩]
  | .unsigned => [⟨d, .cvtw2l⟩, ⟨d, .sllil32⟩, ⟨d, .srlil32⟩]

end LCC.RISCV
