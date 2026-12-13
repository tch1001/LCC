/-
  LCC — direct selection and register assignment for integer Cminor
  leaf functions. Scratch registers are a stack of caller-save temporaries.
  Failure is explicit for unavailable registers or unsupported target types.
-/
import LCC.RISCV.Op

namespace LCC.RISCV

abbrev Params := Ident → Option (Fin 8 × Width)

/-- Xptr and aggregate carriers are intentionally excluded. -/
def paramWidth (t : Model) : Xtype → Option Width
  | .Xint => some .w
  | .Xlong => if t.ptr64 then some .l else none
  | _ => none

def paramIndex : Rpair ArgLoc → Option (Fin 8)
  | .One (.reg (.int i)) =>
    if h : 5 ≤ i.val ∧ i.val < 13 then some ⟨i.val - 5, by omega⟩ else none
  | _ => none

def assignParams (t : Model) : List Ident → List Xtype → List (Rpair ArgLoc) → Option Params
  | [], [], [] => some (fun _ => none)
  | id :: ids, ty :: tys, p :: ps => do
    let width ← paramWidth t ty
    let i ← paramIndex p
    let rest ← assignParams t ids tys ps
    return fun key => if key = id then some (i, width) else rest key
  | _, _, _ => none

/-- Typecheck against the result width. Reject long subexpressions on
    RV32 even when an enclosing conversion would discard the high word. -/
def checkExpr (t : Model) (params : Params) : Cminor.Expr → Width → Bool
  | e, goal =>
    (t.ptr64 || goal == .w) &&
    match e with
    | .Evar id => (params id).map Prod.snd == some goal
    | .Econst (.Ointconst _) => goal == .w
    | .Econst (.Olongconst _) => goal == .l
    | .Eunop op a =>
      match selectUnary op with
      | some u => goal == u.signature.2 && checkExpr t params a u.signature.1
      | none => false
    | .Ebinop op a b =>
      match selectBinary op with
      | some u =>
        goal == u.signature.2.2 && checkExpr t params a u.signature.1 &&
          checkExpr t params b u.signature.2.1
      | none => false
    | _ => false

def translExpr (params : Params) : Cminor.Expr → Fin 6 → List (Fin 6) → Option Code
  | .Evar id, d, _ => do
    let x ← params id
    return [⟨.tmp d, .mov (.arg x.1)⟩]
  | .Econst (.Ointconst n), d, _ => some (loadimm32 (.tmp d) n)
  | .Econst (.Olongconst n), d, _ => some (loadimm64 (.tmp d) n)
  | .Eunop op a, d, free => do
    let u ← selectUnary op
    let code ← translExpr params a d free
    return code ++ unaryCode (.tmp d) u
  | .Ebinop op a b, d, r :: free => do
    let u ← selectBinary op
    let left ← translExpr params a d (r :: free)
    let right ← translExpr params b r free
    return left ++ right ++ binaryCode (.tmp d) (.tmp r) u
  | _, _, _ => none

/-- Ignore empty sequences around a single defining return. -/
def returnExpr : Cminor.Stmt → Option Cminor.Expr
  | .Sreturn (some e) => some e
  | .Sseq .Sskip rest => returnExpr rest
  | .Sseq first .Sskip => returnExpr first
  | _ => none

def leafParams (t : Model) (f : Cminor.Function) : Option Params := do
  guard (f.fn_sig.sig_cc == cc_default && f.fn_vars.isEmpty && f.fn_stackspace == 0)
  assignParams t f.fn_params f.fn_sig.sig_args (loc_arguments t f.fn_sig)

def compileLeaf (t : Model) (f : Cminor.Function) : Option Code := do
  let params ← leafParams t f
  let goal ← paramWidth t f.fn_sig.sig_res
  let e ← returnExpr f.fn_body
  guard (checkExpr t params e goal)
  let code ← translExpr params e 0 [1, 2, 3, 4, 5]
  return code ++ [⟨.arg 0, .mov (.tmp 0)⟩]

end LCC.RISCV
