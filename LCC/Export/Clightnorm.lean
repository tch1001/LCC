/-
  LCC — Lean C Compiler
  Port of CompCert `export/Clightnorm.ml`.

  The OCaml implementation keeps the next temporary and the generated
  temporary trail in mutable references.  This port makes that state
  explicit in `NormState` and exposes the same transformation as a pure
  function of the input program and atom state.
-/
import LCC.Cfrontend.Clight
import LCC.Lib.Camlcoq

namespace LCC
namespace Clightnorm

open Ctypes Clight

/-! ## Explicit generation state -/

structure NormState : Type where
  next : Ident
  trail : List (Ident × Ctypes.type)
deriving Inhabited

abbrev NormM (α : Type) := StateM NormState α

def gensym (ty : Ctypes.type) : NormM Ident :=
  modifyGet fun st =>
    (st.next,
      { next := st.next.succ
        trail := (st.next, ty) :: st.trail })

/-! ## Expressions -/

def isLvalue : Clight.expr → Bool
  | .Evar .. | .Ederef .. | .Efield .. => true
  | _ => false

def accessesMemory (e : Clight.expr) : Bool :=
  isLvalue e &&
    match Ctypes.access_mode (Clight.typeof e) with
    | .By_value _ => true
    | _ => false

def exprSize : Clight.expr → Nat
  | .Econst_int .. | .Econst_float .. | .Econst_single ..
  | .Econst_long .. | .Evar .. | .Etempvar ..
  | .Esizeof .. | .Ealignof .. => 1
  | .Ederef e _ | .Eaddrof e _ | .Eunop _ e _ | .Ecast e _ =>
      1 + exprSize e
  | .Ebinop _ e₁ e₂ _ => 1 + exprSize e₁ + exprSize e₂
  | .Efield e _ _ => 1 + exprSize e

mutual
  def stmtSize : Clight.statement → Nat
    | .Sskip | .Sbreak | .Scontinue | .Sgoto _ => 1
    | .Sassign e₁ e₂ => 1 + exprSize e₁ + exprSize e₂
    | .Sset _ e => 1 + exprSize e
    | .Scall _ e es => 1 + exprSize e + (es.map exprSize).sum
    | .Sbuiltin _ _ _ es => 1 + (es.map exprSize).sum
    | .Ssequence s₁ s₂ | .Sloop s₁ s₂ => 1 + stmtSize s₁ + stmtSize s₂
    | .Sifthenelse e s₁ s₂ => 1 + exprSize e + stmtSize s₁ + stmtSize s₂
    | .Sreturn none => 1
    | .Sreturn (some e) => 1 + exprSize e
    | .Sswitch e labels => 1 + exprSize e + lblStmtSize labels
    | .Slabel _ s => 1 + stmtSize s

  def lblStmtSize : Clight.labeled_statements → Nat
    | .LSnil => 1
    | .LScons _ s tail => 1 + stmtSize s + lblStmtSize tail
end

/-
  `normExpr` calls `normExpr1` on the same expression before possibly
  introducing a temporary.  A fuel index makes that one-layer mutual
  recursion structurally total.  The public wrappers provide more than
  enough fuel from the syntax size, so the successful path has exactly the
  recursive behavior of the OCaml code.
-/
mutual
  def normExprFuel : Nat → Clight.expr → NormM (List Clight.statement × Clight.expr)
    | 0, e => pure ([], e)
    | fuel + 1, e => do
        let (sl, e') ← normExpr1Fuel fuel e
        if accessesMemory e then
          let ty := Clight.typeof e
          let id ← gensym ty
          pure (sl ++ [.Sset id e'], .Etempvar id ty)
        else
          pure (sl, e')

  def normExpr1Fuel : Nat → Clight.expr → NormM (List Clight.statement × Clight.expr)
    | 0, e => pure ([], e)
    | fuel + 1, e =>
        match e with
        | .Econst_int .. | .Econst_float .. | .Econst_single ..
        | .Econst_long .. | .Evar .. | .Etempvar .. =>
            pure ([], e)
        | .Ederef e₁ ty => do
            let (sl, e₁') ← normExprFuel fuel e₁
            pure (sl, .Ederef e₁' ty)
        | .Eaddrof e₁ ty => do
            let (sl, e₁') ← normExpr1Fuel fuel e₁
            pure (sl, .Eaddrof e₁' ty)
        | .Eunop op e₁ ty => do
            let (sl, e₁') ← normExprFuel fuel e₁
            pure (sl, .Eunop op e₁' ty)
        | .Ebinop op e₁ e₂ ty => do
            let (sl₁, e₁') ← normExprFuel fuel e₁
            let (sl₂, e₂') ← normExprFuel fuel e₂
            pure (sl₁ ++ sl₂, .Ebinop op e₁' e₂' ty)
        | .Ecast e₁ ty => do
            let (sl, e₁') ← normExprFuel fuel e₁
            pure (sl, .Ecast e₁' ty)
        | .Efield e₁ field ty => do
            let (sl, e₁') ← normExprFuel fuel e₁
            pure (sl, .Efield e₁' field ty)
        | .Esizeof .. | .Ealignof .. =>
            pure ([], e)
end

def normExpr (e : Clight.expr) : NormM (List Clight.statement × Clight.expr) :=
  normExprFuel (2 * exprSize e + 1) e

/- In lvalue and assignment-top positions CompCert deliberately uses the
   first expression pass, without wrapping a top-level memory access. -/
def normExprLvalue (e : Clight.expr) : NormM (List Clight.statement × Clight.expr) :=
  normExpr1Fuel (2 * exprSize e + 1) e

def normExprSetTop (e : Clight.expr) : NormM (List Clight.statement × Clight.expr) :=
  normExprLvalue e

def normExprList : List Clight.expr → NormM (List Clight.statement × List Clight.expr)
  | [] => pure ([], [])
  | e₁ :: es => do
      let (sl₁, e₁') ← normExpr e₁
      let (sl₂, es') ← normExprList es
      pure (sl₁ ++ sl₂, e₁' :: es')

/-! ## Statements and switch labels -/

def addSequence : List Clight.statement → Clight.statement → Clight.statement
  | [], s => s
  | s₁ :: sl, s => .Ssequence s₁ (addSequence sl s)

mutual
  def normStmtFuel : Nat → Clight.statement → NormM Clight.statement
    | 0, s => pure s
    | fuel + 1, s =>
        match s with
        | .Sskip => pure s
        | .Sassign e₁ e₂ => do
            let (sl₁, e₁') ← normExprLvalue e₁
            let (sl₂, e₂') ← normExpr e₂
            pure (addSequence (sl₁ ++ sl₂) (.Sassign e₁' e₂'))
        | .Sset id e => do
            let (sl, e') ← normExprSetTop e
            pure (addSequence sl (.Sset id e'))
        | .Scall optid e es => do
            let (sl₁, e') ← normExpr e
            let (sl₂, es') ← normExprList es
            pure (addSequence (sl₁ ++ sl₂) (.Scall optid e' es'))
        | .Sbuiltin optid ef tys es => do
            let (sl, es') ← normExprList es
            pure (addSequence sl (.Sbuiltin optid ef tys es'))
        | .Ssequence s₁ s₂ => do
            let s₁' ← normStmtFuel fuel s₁
            let s₂' ← normStmtFuel fuel s₂
            pure (.Ssequence s₁' s₂')
        | .Sifthenelse e s₁ s₂ => do
            let (sl, e') ← normExpr e
            let s₁' ← normStmtFuel fuel s₁
            let s₂' ← normStmtFuel fuel s₂
            pure (addSequence sl (.Sifthenelse e' s₁' s₂'))
        | .Sloop s₁ s₂ => do
            let s₁' ← normStmtFuel fuel s₁
            let s₂' ← normStmtFuel fuel s₂
            pure (.Sloop s₁' s₂')
        | .Sbreak | .Scontinue | .Sreturn none | .Sgoto _ => pure s
        | .Sreturn (some e) => do
            let (sl, e') ← normExpr e
            pure (addSequence sl (.Sreturn (some e')))
        | .Sswitch e labels => do
            let (sl, e') ← normExpr e
            let labels' ← normLblStmtFuel fuel labels
            pure (addSequence sl (.Sswitch e' labels'))
        | .Slabel lbl body => do
            let body' ← normStmtFuel fuel body
            pure (.Slabel lbl body')

  def normLblStmtFuel : Nat → Clight.labeled_statements → NormM Clight.labeled_statements
    | 0, labels => pure labels
    | fuel + 1, labels =>
        match labels with
        | .LSnil => pure .LSnil
        | .LScons key body tail => do
            let body' ← normStmtFuel fuel body
            let tail' ← normLblStmtFuel fuel tail
            pure (.LScons key body' tail')
end

def normStmt (s : Clight.statement) : NormM Clight.statement :=
  normStmtFuel (stmtSize s + 1) s

def normLblStmt (labels : Clight.labeled_statements) :
    NormM Clight.labeled_statements :=
  normLblStmtFuel (lblStmtSize labels + 1) labels

/-! ## Functions and programs -/

def firstTemp : Ident := Pos.ofNat 128

def lastTemp : Ident := Pos.ofNat 4095

def nextVar (canonical : Bool) (curr : Ident)
    (v : Ident × Ctypes.type) : Ident :=
  if Pos.lt v.1 curr then
    curr
  else if canonical && decide (Pos.lt v.1 firstTemp ∨ Pos.lt lastTemp v.1) then
    curr
  else
    v.1.succ

def nextVarList (canonical : Bool) (vars : List (Ident × Ctypes.type))
    (start : Ident) : Ident :=
  vars.foldl (nextVar canonical) start

def initialNext (atoms : Camlcoq.AtomState) (f : Clight.function) : Ident :=
  nextVarList atoms.useCanonicalAtoms f.fn_params
    (nextVarList atoms.useCanonicalAtoms f.fn_vars
      (nextVarList atoms.useCanonicalAtoms f.fn_temps
        (Camlcoq.firstUnusedIdent atoms)))

def normFunction (atoms : Camlcoq.AtomState) (f : Clight.function) : Clight.function :=
  let initial : NormState := { next := initialNext atoms f, trail := [] }
  let (body', state') := normStmt f.fn_body initial
  { f with
      fn_body := body'
      fn_temps := f.fn_temps ++ state'.trail }

def normFundef (atoms : Camlcoq.AtomState) : Clight.fundef → Clight.fundef
  | .Internal f => .Internal (normFunction atoms f)
  | .External ef args res cc => .External ef args res cc

def normGlobdef (atoms : Camlcoq.AtomState) :
    Globdef Clight.fundef Ctypes.type → Globdef Clight.fundef Ctypes.type
  | .Gfun fd => .Gfun (normFundef atoms fd)
  | .Gvar v => .Gvar v

def normProgram (atoms : Camlcoq.AtomState) (p : Clight.program) : Clight.program :=
  { p with
      prog_defs := p.prog_defs.map (fun (id, gd) => (id, normGlobdef atoms gd)) }

/-! Source-name aliases retained for mechanical correspondence with
    `export/Clightnorm.ml`. -/

abbrev norm_expr := normExpr
abbrev norm_expr_lvalue := normExprLvalue
abbrev norm_expr_set_top := normExprSetTop
abbrev norm_expr_list := normExprList
abbrev norm_stmt := normStmt
abbrev norm_lbl_stmt := normLblStmt
abbrev norm_function := normFunction
abbrev norm_fundef := normFundef
abbrev norm_program := normProgram

/-! ## Focused contracts -/

#guard isLvalue (.Evar (Pos.ofNat 1) .Tvoid) == true
#guard isLvalue (.Econst_int (I32.repr 0) .Tvoid) == false
#guard firstTemp.toNat == 128
#guard lastTemp.toNat == 4095
#guard nextVar false (Pos.ofNat 1) (Pos.ofNat 1, .Tvoid) == Pos.ofNat 2
#guard nextVar true (Pos.ofNat 1) (Pos.ofNat 1, .Tvoid) == Pos.ofNat 1

end Clightnorm
end LCC
