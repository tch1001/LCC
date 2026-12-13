/-
  Experimental source adapter for the RISC-V integer leaf compiler.
  This is unverified glue for preprocessed input. It uses LCC's C parser
  and integer literal reader. The accepted Cabs grammar is deliberately
  narrow, so layout, conversions and long sizes are independent of the
  deployed x86 C elaborator.
-/
import LCC.RISCV.TargetPrinter
import LCC.Cparser.Parse
import LCC.Cparser.Elab

namespace LCC.RISCV.IntegerC
open LCC.Cparser

structure IntType where
  width : Width
  unsigned : Bool
  deriving DecidableEq, Repr

def IntType.xtype (ty : IntType) : Xtype := if ty.width == .w then .Xint else .Xlong

def intTy : IntType := ⟨.w, false⟩

/-- No storage classes, qualifiers, attributes, pointers, or aggregates. -/
def parseType (t : Model) (specs : List spec_elem) : Option IntType := do
  let mut sign : Option Bool := none
  let mut intSeen := false
  let mut longs := 0
  for s in specs do
    match s with
    | .SpecType .Tsigned => guard sign.isNone; sign := some false
    | .SpecType .Tunsigned => guard sign.isNone; sign := some true
    | .SpecType .Tint => guard (!intSeen); intSeen := true
    | .SpecType .Tlong => longs := longs + 1
    | _ => return ← none
  guard (!specs.isEmpty && longs ≤ 2)
  let wide := longs == 2 || (longs == 1 && t.ptr64)
  guard (t.ptr64 || !wide)
  return ⟨if wide then .l else .w, sign.getD false⟩

structure TypedExpr where
  ty : IntType
  expr : Cminor.Expr

/-- Widening depends on the source's signedness. Equal-width signedness
    conversions do not change the machine value. -/
def convert (ty : IntType) (x : TypedExpr) : TypedExpr :=
  ⟨ty, match x.ty.width, ty.width with
    | .w, .l => .Eunop (if x.ty.unsigned then .Olongofintu else .Olongofint) x.expr
    | .l, .w => .Eunop .Ointoflong x.expr
    | _, _ => x.expr⟩

def parseLiteral (t : Model) (text : String) : Option TypedExpr := do
  let s := text.toUpper
  let suf := ["ULL", "LLU", "LL", "UL", "LU", "U", "L"].find? (s.endsWith ·) |>.getD ""
  let body := (s.dropEnd suf.length).toString
  let hex := body.startsWith "0X"
  let oct := !hex && body.startsWith "0"
  let digits := if hex then (body.drop 2).toString else body
  guard (!digits.isEmpty)
  let base := if hex then 16 else if oct then 8 else 10
  let val ← (Elab.parse_int base digits).toOption
  let u := suf.contains 'U'
  let wide := suf.contains "LL" || (suf.contains 'L' && t.ptr64)
  if !wide && 0 ≤ val && val < 2^32 && (u || hex || oct || val < 2^31) then
    return ⟨⟨.w, u || val ≥ 2^31⟩, .Econst (.Ointconst (I32.repr val))⟩
  guard (t.ptr64 && (u || hex || oct || val ≥ 0))
  return ⟨⟨.l, u || val < 0⟩, .Econst (.Olongconst (I64.repr val))⟩

def common (a b : IntType) : IntType :=
  if a.width == b.width then ⟨a.width, a.unsigned || b.unsigned⟩
  else if a.width == .l then a else b

def compareOp (ty : IntType) (c : Comparison) : Cminor.BinaryOperation :=
  match ty.width, ty.unsigned with
  | .w, false => .Ocmp c | .w, true => .Ocmpu c
  | .l, false => .Ocmpl c | .l, true => .Ocmplu c

def comparison : binary_operator → Option Comparison
  | .EQ => some .Ceq | .NE => some .Cne | .LT => some .Clt
  | .GT => some .Cgt | .LE => some .Cle | .GE => some .Cge
  | _ => none

def arithmetic (ty : IntType) (op : binary_operator) : Option Cminor.BinaryOperation :=
  match ty.width, op with
  | .w, .ADD => some .Oadd | .l, .ADD => some .Oaddl
  | .w, .SUB => some .Osub | .l, .SUB => some .Osubl
  | .w, .MUL => some .Omul | .l, .MUL => some .Omull
  | .w, .DIV => some (if ty.unsigned then .Odivu else .Odiv)
  | .l, .DIV => some (if ty.unsigned then .Odivlu else .Odivl)
  | .w, .MOD => some (if ty.unsigned then .Omodu else .Omod)
  | .l, .MOD => some (if ty.unsigned then .Omodlu else .Omodl)
  | .w, .BAND => some .Oand | .l, .BAND => some .Oandl
  | .w, .BOR => some .Oor | .l, .BOR => some .Oorl
  | .w, .XOR => some .Oxor | .l, .XOR => some .Oxorl
  | .w, .SHL => some .Oshl | .l, .SHL => some .Oshll
  | .w, .SHR => some (if ty.unsigned then .Oshru else .Oshr)
  | .l, .SHR => some (if ty.unsigned then .Oshrlu else .Oshrl)
  | _, _ => none

def binary (op : binary_operator) (x y : TypedExpr) : Option TypedExpr := do
  let shift := match op with | .SHL | .SHR => true | _ => false
  let ty := if shift then x.ty else common x.ty y.ty
  let a := (convert ty x).expr
  let b := (convert (if shift then intTy else ty) y).expr
  match comparison op with
  | some c => return ⟨intTy, .Ebinop (compareOp ty c) a b⟩
  | none => return ⟨ty, .Ebinop (← arithmetic ty op) a b⟩

def unary (op : unary_operator) (x : TypedExpr) : Option TypedExpr :=
  match op with
  | .PLUS => some x
  | .MINUS => some ⟨x.ty, .Eunop (if x.ty.width == .w then .Onegint else .Onegl) x.expr⟩
  | .BNOT => some ⟨x.ty, .Eunop (if x.ty.width == .w then .Onotint else .Onotl) x.expr⟩
  | .NOT => binary .EQ x ⟨intTy, .Econst (.Ointconst 0)⟩
  | _ => none

def cast (t : Model) (specs : List spec_elem) (x : TypedExpr) : Option TypedExpr := do
  let narrow := fun op => some (TypedExpr.mk intTy (.Eunop op (convert intTy x).expr))
  match specs with
  | [.SpecType .Tsigned, .SpecType .Tchar] => narrow .Ocast8signed
  | [.SpecType .Tunsigned, .SpecType .Tchar] => narrow .Ocast8unsigned
  | [.SpecType .Tshort] | [.SpecType .Tsigned, .SpecType .Tshort] => narrow .Ocast16signed
  | [.SpecType .Tunsigned, .SpecType .Tshort] => narrow .Ocast16unsigned
  | _ => return convert (← parseType t specs) x

abbrev Bindings := List (String × TypedExpr)

def expr (t : Model) (env : Bindings) : expression → Option TypedExpr
  | .VARIABLE name => env.lookup name
  | .CONSTANT (.CONST_INT s) => parseLiteral t s
  | .UNARY op a => do unary op (← expr t env a)
  | .BINARY op a b => do binary op (← expr t env a) (← expr t env b)
  | .CAST (specs, .JUSTBASE) (.SINGLE_INIT a) => do cast t specs (← expr t env a)
  | _ => none
termination_by e => sizeOf e
decreasing_by all_goals simp_wf; omega

def bind (t : Model) (ps : List parameter) : Option (Bindings × List Ident × List Xtype) := do
  let mut env : Bindings := []
  let mut ids := []
  let mut tys := []
  for p in ps do
    let .PARAM specs (some name) .JUSTBASE [] _ := p | none
    guard ((env.lookup name).isNone && ids.length < 8)
    let ty ← parseType t specs
    let id := Pos.ofNat2 (ids.length + 1)
    env := (name, ⟨ty, .Evar id⟩) :: env
    ids := id :: ids
    tys := ty.xtype :: tys
  return (env, ids.reverse, tys.reverse)

def lowerFunction (t : Model) : definition → Option (String × Cminor.Function)
  | .FUNDEF specs (.Name name (.PROTO .JUSTBASE (params, false)) [] _) []
      (.BLOCK [.RETURN (some body) _] _) _ => do
    let out ← parseType t specs
    let ps := match params with
      | [.PARAM [.SpecType .Tvoid] none .JUSTBASE [] _] => []
      | _ => params
    let (env, ids, tys) ← bind t ps
    let result := convert out (← expr t env body)
    return (name, ⟨⟨tys, out.xtype, cc_default⟩, ids, [], 0, .Sreturn (some result.expr)⟩)
  | _ => none

/-- Compile all definitions or reject the translation unit. -/
def compileText (t : Model) (file source : String) : Except String String := do
  let defs ← Parse.parse_preprocessed_text file source
  if defs.isEmpty then throw "expected integer function definitions"
  let mut names := []
  let mut chunks := []
  for decl in defs do
    let some (name, fn) := lowerFunction t decl
      | throw s!"{file}: unsupported RISC-V integer leaf definition"
    if names.contains name then throw s!"duplicate function {name}"
    names := name :: names
    let some chunk := emitLeaf t name fn | throw s!"cannot emit RISC-V leaf {name}"
    chunks := chunk :: chunks
  return String.join chunks.reverse

end LCC.RISCV.IntegerC
