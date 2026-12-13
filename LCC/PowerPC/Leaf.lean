/-
  LCC — a partial compiler from LCC's Cminor to the straight-line PowerPC
  word fragment. Functions use a standard integer EABI signature with at
  most eight arguments. Values in parameter registers are read-only until
  the final move to R3. Register exhaustion and unsupported forms fail.
-/
import LCC.PowerPC.Asmgen
import LCC.Backend.Cminor

namespace LCC.PowerPC.Leaf

open Asm Asmgen

def unary (d : GPR) : Cminor.UnaryOperation → Option Instruction
  | .Ocast8signed => some (.Pextsb d d)
  | .Ocast16signed => some (.Pextsh d d)
  | .Ocast8unsigned => some (.Pandi_ d d 255)
  | .Ocast16unsigned => some (.Pandi_ d d 65535)
  | .Onegint => some (.Psubfic d d 0)
  | .Onotint => some (.X .Pnor d d d)
  | _ => none

def binary (d r : GPR) : Cminor.BinaryOperation → Option Instruction
  | .Oadd => transl_binary .Oadd d d r
  | .Osub => transl_binary .Osub d d r
  | .Omul => transl_binary .Omul d d r
  | .Oand => transl_binary .Oand d d r
  | .Oor => transl_binary .Oor d d r
  | .Oxor => transl_binary .Oxor d d r
  | _ => none

abbrev Bindings := Ident → Option GPR

def compileExpr (ρ : Bindings) (d : GPR) (free : List GPR) : Cminor.Expr → Option Code
  | .Evar id => (ρ id).map fun r => [mr d r]
  | .Econst (.Ointconst n) => some (loadimm d n)
  | .Eunop op a => do
    let i ← unary d op
    let code ← compileExpr ρ d free a
    return code ++ [i]
  | .Ebinop op a b =>
    match free with
    | [] => none
    | r :: rest => do
      let i ← binary d r op
      let left ← compileExpr ρ d free a
      let right ← compileExpr ρ r rest b
      return left ++ right ++ [i]
  | _ => none

def bindParams : List Ident → List GPR → Bindings
  | id :: ids, r :: rs => fun x => if x = id then some r else bindParams ids rs x
  | _, _ => fun _ => none

def workRegs : List GPR := int_caller_save_regs.map (fun r => BitVec.ofNat 5 (regno r))
def args (f : Cminor.Function) : List GPR := workRegs.take f.fn_params.length
def scratch (f : Cminor.Function) : List GPR := workRegs.drop f.fn_params.length

def wordSig (arity : Nat) : Signature := ⟨List.replicate arity .Xint, .Xint, cc_default⟩

def supported (f : Cminor.Function) : Prop :=
  f.fn_sig = wordSig f.fn_params.length ∧ f.fn_params.length ≤ 8 ∧
  f.fn_vars = [] ∧ f.fn_stackspace = 0

instance (f : Cminor.Function) : Decidable (supported f) := by
  unfold supported
  infer_instance

/-- SimplExpr prefixes pure returns with skip. Elab can append an
    unreachable return 0 to main, so stop at the first definite return. -/
def returnExpr : Cminor.Stmt → Option Cminor.Expr
  | .Sreturn e => e
  | .Sseq first second =>
    match first with
    | .Sskip => returnExpr second
    | _ => returnExpr first
  | _ => none

/-- OR with three equal operands can be a processor hint on PPC64.
    Emit a move to the result register only when the source differs. -/
def finish (d : GPR) : Code := if d = 3 then [] else [mr 3 d]

/-- Code ends immediately before the implicit branch to LR. -/
def compile (f : Cminor.Function) : Option Code :=
  if supported f then
    match returnExpr f.fn_body, scratch f with
    | some expr, d :: free => do
      let code ← compileExpr (bindParams f.fn_params (args f)) d free expr
      return code ++ finish d
    | _, _ => none
  else none

/-- Concrete arguments observed at EABI entry to the generated code. -/
def inputs (rs : Regset) (regs : List GPR) := regs.map fun r => Val.Vint (rs r)

end LCC.PowerPC.Leaf
