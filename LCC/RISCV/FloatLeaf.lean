/-
  Double hard-float ABI expression compiler. The two source formats
  share the same register allocation. All arithmetic uses target-specific
  Flocq operations, including single-rounding fused operations.
-/
import LCC.Target.Float
import LCC.RISCV.TargetPrinter

namespace LCC.RISCV.FP

inductive Precision where
  | single | double
  deriving DecidableEq, Repr

def Precision.Scalar : Precision → Type
  | .single => Float32'
  | .double => Float

def Precision.suffix : Precision → String
  | .single => ".s"
  | .double => ".d"

def Precision.xtype : Precision → Xtype
  | .single => .Xsingle
  | .double => .Xfloat

inductive Un where
  | neg | abs | sqrt
  deriving DecidableEq, Repr

inductive Bin where
  | add | sub | mul | div
  deriving DecidableEq, Repr

inductive Fused where
  | madd | msub | nmadd | nmsub
  deriving DecidableEq, Repr

def Un.eval (t : Model) : (p : Precision) → Un → p.Scalar → p.Scalar
  | .single, .neg => Float32'.neg
  | .single, .abs => Float32'.abs
  | .single, .sqrt => Target.fp32.sqrt t.target
  | .double, .neg => Float.neg
  | .double, .abs => Float.abs
  | .double, .sqrt => Target.fp64.sqrt t.target

def Bin.eval (t : Model) : (p : Precision) → Bin → p.Scalar → p.Scalar → p.Scalar
  | .single, .add => Target.fp32.add t.target
  | .single, .sub => Target.fp32.sub t.target
  | .single, .mul => Target.fp32.mul t.target
  | .single, .div => Target.fp32.div t.target
  | .double, .add => Target.fp64.add t.target
  | .double, .sub => Target.fp64.sub t.target
  | .double, .mul => Target.fp64.mul t.target
  | .double, .div => Target.fp64.div t.target

def fma (t : Model) : (p : Precision) → p.Scalar → p.Scalar → p.Scalar → p.Scalar
  | .single => Target.fp32.fma t.target
  | .double => Target.fp64.fma t.target

def Fused.eval (t : Model) (p : Precision) (op : Fused) (x y z : p.Scalar) : p.Scalar :=
  match op with
  | .madd => fma t p x y z
  | .msub => fma t p x y (Un.eval t p .neg z)
  | .nmadd => fma t p (Un.eval t p .neg x) y (Un.eval t p .neg z)
  | .nmsub => fma t p (Un.eval t p .neg x) y z

/-- Indices select fa0..fa7. -/
abbrev Index := Fin 8
inductive Expr where
  | arg (idx : Index)
  | unary (op : Un) (a : Expr)
  | binary (op : Bin) (a b : Expr)
  | fused (op : Fused) (a b c : Expr)
  deriving Repr

def Expr.eval (t : Model) (p : Precision) (args : Index → p.Scalar) : Expr → p.Scalar
  | .arg i => args i
  | .unary op a => Un.eval t p op (a.eval t p args)
  | .binary op a b => Bin.eval t p op (a.eval t p args) (b.eval t p args)
  | .fused op a b c => Fused.eval t p op (a.eval t p args) (b.eval t p args) (c.eval t p args)

def argument (i : Index) : MReg := .fp ⟨i.val + 10, by omega⟩
def scratch (i : Index) : MReg := .fp ⟨i.val, by omega⟩

theorem registers (i : Index) :
    float_param_regs[i.val]? = some (argument i) ∧
    float_extra_param_regs[i.val]? = some (scratch i) ∧
    (argument i).isCalleeSave = false ∧ (scratch i).isCalleeSave = false := by
  revert i
  decide

inductive Rhs where
  | read (i : Index)
  | unary (op : Un)
  | binary (op : Bin) (b : Index)
  | fused (op : Fused) (b c : Index)
  deriving Repr

structure Inst where
  dst : Index
  rhs : Rhs
  deriving Repr

abbrev Block := List Inst
abbrev Bank (p : Precision) := Index → p.Scalar

def Rhs.eval (t : Model) (p : Precision) (args rs : Bank p) (d : Index) : Rhs → p.Scalar
  | .read i => args i
  | .unary op => Un.eval t p op (rs d)
  | .binary op b => Bin.eval t p op (rs d) (rs b)
  | .fused op b c => Fused.eval t p op (rs d) (rs b) (rs c)

def run (t : Model) (p : Precision) (args : Bank p) : Block → Bank p → Bank p
  | [], rs => rs
  | i :: k, rs => run t p args k
      (fun j => if j = i.dst then i.rhs.eval t p args rs i.dst else rs j)

def lower : Expr → Index → List Index → Option Block
  | .arg i, d, _ => some [⟨d, .read i⟩]
  | .unary op a, d, free => do
    let x ← lower a d free
    return x ++ [⟨d, .unary op⟩]
  | .binary op a b, d, r :: free => do
    let x ← lower a d (r :: free)
    let y ← lower b r free
    return x ++ y ++ [⟨d, .binary op r⟩]
  | .fused op a b c, d, r :: s :: free => do
    let x ← lower a d (r :: s :: free)
    let y ← lower b r (s :: free)
    let z ← lower c s free
    return x ++ y ++ z ++ [⟨d, .fused op r s⟩]
  | _, _, _ => none

def compile (e : Expr) := lower e 0 [1, 2, 3, 4, 5, 6, 7]

def emitInst (p : Precision) (i : Inst) : String :=
  let d := (scratch i.dst).asmName
  let suff := p.suffix
  match i.rhs with
  | .read idx => s!"\tfmv.d\t{d}, {(argument idx).asmName}\n"
  | .unary op =>
    let mn := match op with | .abs => "fabs" | .neg => "fneg" | .sqrt => "fsqrt"
    s!"\t{mn}{suff}\t{d}, {d}\n"
  | .binary op b =>
    let mn := match op with | .add => "fadd" | .sub => "fsub" | .mul => "fmul" | .div => "fdiv"
    s!"\t{mn}{suff}\t{d}, {d}, {(scratch b).asmName}\n"
  | .fused op b c =>
    let mn := match op with
      | .madd => "fmadd" | .msub => "fmsub" | .nmadd => "fnmadd" | .nmsub => "fnmsub"
    s!"\t{mn}{suff}\t{d}, {d}, {(scratch b).asmName}, {(scratch c).asmName}\n"

def emitBlock (p : Precision) (name : String) (code : Block) : Option String := do
  guard (validSymbol name)
  return s!"\t.text\n\t.p2align 2\n\t.globl {name}\n\t.type {name}, @function\n{name}:\n" ++
    String.join (code.map (emitInst p)) ++
    s!"\tfmv.d\tf10, f0\n\tret\n\t.size {name}, .-{name}\n"

def emit (p : Precision) (name : String) (e : Expr) : Option String :=
  (compile e).bind (emitBlock p name)

end LCC.RISCV.FP
