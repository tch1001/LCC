/-
  Register-only binary floating operations for PowerPC. As in CompCert
  powerpc/Asm.v, the register state contains abstract float/single values.
  The arithmetic uses each PowerPC target's NaN policy. FPSCR, traps and
  physical register representations are outside this semantics.
-/
import LCC.PowerPC.Targetproof

namespace LCC.PowerPC.Floating

open Encoding

abbrev FPR := BitVec 5
abbrev Regs (c : Config) := FPR → Target.Value c.target

inductive Op where
  | Pfadd | Pfsub | Pfmul | Pfdiv
  | Pfadds | Pfsubs | Pfmuls | Pfdivs
  deriving DecidableEq, Repr

structure Instruction where
  op : Op
  dst : FPR
  left : FPR
  right : FPR
  deriving DecidableEq, Repr

def applyOp (t : Target) (op : Op) (x y : Target.Value t) : Target.Value t :=
  match op, x, y with
  | .Pfadd, .float a, .float b => .float (Target.fp64.add t a b)
  | .Pfsub, .float a, .float b => .float (Target.fp64.sub t a b)
  | .Pfmul, .float a, .float b => .float (Target.fp64.mul t a b)
  | .Pfdiv, .float a, .float b => .float (Target.fp64.div t a b)
  | .Pfadds, .single a, .single b => .single (Target.fp32.add t a b)
  | .Pfsubs, .single a, .single b => .single (Target.fp32.sub t a b)
  | .Pfmuls, .single a, .single b => .single (Target.fp32.mul t a b)
  | .Pfdivs, .single a, .single b => .single (Target.fp32.div t a b)
  | _, _, _ => .undef

def exec (c : Config) (rs : Regs c) (i : Instruction) : Regs c :=
  fun r => if r = i.dst then applyOp c.target i.op (rs i.left) (rs i.right) else rs r

/-- A-form. Fmul uses FRC and leaves FRB clear. The other instructions
    use FRB and leave FRC clear. Rc is always zero. -/
def encode (i : Instruction) : Int32 :=
  let d := i.dst
  let x := i.left
  let y := i.right
  match i.op with
  | .Pfadd => dform 63 d x (y ++ (0#5 ++ 42#6))
  | .Pfsub => dform 63 d x (y ++ (0#5 ++ 40#6))
  | .Pfmul => dform 63 d x (0#5 ++ (y ++ 50#6))
  | .Pfdiv => dform 63 d x (y ++ (0#5 ++ 36#6))
  | .Pfadds => dform 59 d x (y ++ (0#5 ++ 42#6))
  | .Pfsubs => dform 59 d x (y ++ (0#5 ++ 40#6))
  | .Pfmuls => dform 59 d x (0#5 ++ (y ++ 50#6))
  | .Pfdivs => dform 59 d x (y ++ (0#5 ++ 36#6))

def decode (n : Int32) : Option Instruction :=
  let (op, tail) := fields 6 26 n
  let (d, tail) := fields 5 21 tail
  let (a, tail) := fields 5 16 tail
  let (b, tail) := fields 5 11 tail
  let (c, xo) := fields 5 6 tail
  match op.toNat, xo.toNat with
  | 63, 42 => if c = 0 then some ⟨.Pfadd,d,a,b⟩ else none
  | 63, 40 => if c = 0 then some ⟨.Pfsub,d,a,b⟩ else none
  | 63, 50 => if b = 0 then some ⟨.Pfmul,d,a,c⟩ else none
  | 63, 36 => if c = 0 then some ⟨.Pfdiv,d,a,b⟩ else none
  | 59, 42 => if c = 0 then some ⟨.Pfadds,d,a,b⟩ else none
  | 59, 40 => if c = 0 then some ⟨.Pfsubs,d,a,b⟩ else none
  | 59, 50 => if b = 0 then some ⟨.Pfmuls,d,a,c⟩ else none
  | 59, 36 => if c = 0 then some ⟨.Pfdivs,d,a,b⟩ else none
  | _, _ => none

theorem decode_encode (i : Instruction) : decode (encode i) = some i := by
  rcases i with ⟨op,d,a,b⟩
  cases op <;> simp only [decode, encode, dform, fields_append] <;> rfl

def emit (code : List Instruction) : List Byte :=
  (code.map encode ++ [blr]).flatMap bytes

def runBytes (c : Config) (image : List Byte) (rs : Regs c) : Option (Regs c) :=
  (parseWith decode image).map (List.foldl (exec c) rs)

theorem runBytes_emit (c : Config) (rs : Regs c) (code : List Instruction) :
    runBytes c (emit code) rs = some (code.foldl (exec c) rs) := by
  unfold runBytes emit
  rw [parseWith_emit decode encode code rfl (fun i _ => decode_encode i)]
  rfl

def select : Cminor.BinaryOperation → Option Op
  | .Oaddf => some .Pfadd
  | .Osubf => some .Pfsub
  | .Omulf => some .Pfmul
  | .Odivf => some .Pfdiv
  | .Oaddfs => some .Pfadds
  | .Osubfs => some .Pfsubs
  | .Omulfs => some .Pfmuls
  | .Odivfs => some .Pfdivs
  | _ => none

def sig (op : Op) : Signature :=
  let ty := match op with
    | .Pfadd | .Pfsub | .Pfmul | .Pfdiv => Xtype.Xfloat
    | _ => .Xsingle
  ⟨[ty,ty],ty,cc_default⟩

theorem abi (c : Config) (op : Op) :
    loc_arguments c (sig op) = [.One (.R .F1), .One (.R .F2)] ∧
    loc_result (sig op) = .One .F1 := by
  cases op <;> exact ⟨rfl,rfl⟩

def compile (f : Cminor.Function) : Option (List Byte) :=
  match f.fn_params, Leaf.returnExpr f.fn_body with
  | [a,b], some (.Ebinop src (.Evar x) (.Evar y)) => do
    let op ← select src
    if f.fn_sig = sig op ∧ f.fn_vars = [] ∧ f.fn_stackspace = 0 ∧
       x = a ∧ y = b ∧ a ≠ b then some (emit [⟨op,1,1,2⟩]) else none
  | _, _ => none

end LCC.PowerPC.Floating
