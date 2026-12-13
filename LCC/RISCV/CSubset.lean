/- Experimental preprocessed C adapter. See PostParity-riscv.md for limits. -/
import LCC.RISCV.IntegerC
import LCC.RISCV.FloatCall
import LCC.RISCV.SplitCall

namespace LCC.RISCV
open LCC.Cparser

namespace FP

def precision : List spec_elem → Option Precision
  | [.SpecType .Tfloat] => some .single
  | [.SpecType .Tdouble] => some .double
  | _ => none

abbrev Bindings := List (String × Index)

def bind (p : Precision) (params : List parameter) : Option Bindings := do
  let mut env : Bindings := []
  for param in params do
    let .PARAM specs (some name) .JUSTBASE [] _ := param | none
    guard (precision specs == some p && (env.lookup name).isNone)
    if h : env.length < 8 then
      env := (name, ⟨env.length, h⟩) :: env
    else return ← none
  return env

def binaryOp : binary_operator → Option Bin
  | .ADD => some .add | .SUB => some .sub | .MUL => some .mul | .DIV => some .div
  | _ => none

def builtinUnary : Precision → String → Option Un
  | .single, "__builtin_fabsf" | .double, "__builtin_fabs" => some .abs
  | .single, "__builtin_sqrtf" | .double, "__builtin_sqrt"
  | .double, "__builtin_fsqrt" => some .sqrt
  | _, _ => none

def builtinFused : Precision → String → Option Fused
  | .single, "__builtin_fmaf" | .double, "__builtin_fma" | .double, "__builtin_fmadd" => some .madd
  | .double, "__builtin_fmsub" => some .msub
  | .double, "__builtin_fnmadd" => some .nmadd
  | .double, "__builtin_fnmsub" => some .nmsub
  | _, _ => none

def expr (p : Precision) (env : Bindings) : expression → Option Expr
  | .VARIABLE name => do return .arg (← env.lookup name)
  | .UNARY .PLUS x => expr p env x
  | .UNARY .MINUS x => do return .unary .neg (← expr p env x)
  | .BINARY op x y => do
    return .binary (← binaryOp op) (← expr p env x) (← expr p env y)
  | .CALL (.VARIABLE name) [a] => do
    guard (env.lookup name).isNone
    return .unary (← builtinUnary p name) (← expr p env a)
  | .CALL (.VARIABLE name) [a, b, c] => do
    guard (env.lookup name).isNone
    return .fused (← builtinFused p name) (← expr p env a) (← expr p env b) (← expr p env c)
  | _ => none
termination_by e => sizeOf e
decreasing_by all_goals simp_wf <;> omega

def varName (i : Index) := Pos.ofNat2 (i.val + 1)

def binop : Precision → Bin → Cminor.BinaryOperation
  | .single, .add => .Oaddfs | .double, .add => .Oaddf
  | .single, .sub => .Osubfs | .double, .sub => .Osubf
  | .single, .mul => .Omulfs | .double, .mul => .Omulf
  | .single, .div => .Odivfs | .double, .div => .Odivf

/-- Square root and fused operations are builtins in Cminor. They retain
    the separate FP.Expr path until builtin calls are handled. -/
def toCminor (p : Precision) : Expr → Option Cminor.Expr
  | .arg i => some (.Evar (varName i))
  | .unary .neg a => do
    return .Eunop (if p = .single then .Onegfs else .Onegf) (← toCminor p a)
  | .unary .abs a => do
    return .Eunop (if p = .single then .Oabsfs else .Oabsf) (← toCminor p a)
  | .binary op a b => do return .Ebinop (binop p op) (← toCminor p a) (← toCminor p b)
  | .unary .sqrt _ | .fused .. => none

def emitC (t : Model) (name : String) (p : Precision) (env : Bindings) (e : Expr) : Option String :=
  match toCminor p e with
  | none => emit p name e
  | some x =>
    let ids := env.reverse.map (fun binding => varName binding.2)
    let fn : Cminor.Function := ⟨⟨List.replicate ids.length p.xtype, p.xtype, cc_default⟩,
      ids, [], 0, .Sreturn (some x)⟩
    emitFunction t p name fn

def lowerFunction : definition → Option (String × Precision × Bindings × Expr)
  | .FUNDEF specs (.Name name (.PROTO .JUSTBASE (params, false)) [] _) []
      (.BLOCK [.RETURN (some body) _] _) _ => do
    let p ← precision specs
    let env ← bind p params
    return (name, p, env, ← expr p env body)
  | _ => none

end FP

namespace SplitLong

abbrev Bindings := List (String × Arg × Bool)

/-- Restrict this adapter to expressions whose operands already have
    64-bit rank. Narrow signed and unsigned promotion need separate rules. -/
def isLongLong : List spec_elem → Bool
  | [.SpecType .Tlong, .SpecType .Tlong]
  | [.SpecType .Tsigned, .SpecType .Tlong, .SpecType .Tlong]
  | [.SpecType .Tunsigned, .SpecType .Tlong, .SpecType .Tlong] => true
  | _ => false

def bind (params : List parameter) : Option Bindings := do
  let mut env : Bindings := []
  for param in params do
    let .PARAM specs (some name) .JUSTBASE [] _ := param | none
    guard (isLongLong specs && (env.lookup name).isNone)
    if h : env.length < 4 then
      let unsigned := match specs with | .SpecType .Tunsigned :: _ => true | _ => false
      env := (name, ⟨env.length, h⟩, unsigned) :: env
    else return ← none
  return env

def literal (text : String) : Option Int64 := do
  let s := text.toUpper
  let suf ← ["ULL", "LLU", "LL"].find? (s.endsWith ·)
  let body := (s.dropEnd suf.length).toString
  let hex := body.startsWith "0X"
  let oct := !hex && body.startsWith "0"
  let digits := if hex then (body.drop 2).toString else body
  guard (!digits.isEmpty)
  let val ← (Elab.parse_int (if hex then 16 else if oct then 8 else 10) digits).toOption
  guard (suf != "LL" || hex || oct || val ≥ 0)
  return I64.repr val

def binaryOp : binary_operator → Option Cminor.BinaryOperation
  | .ADD => some .Oaddl | .SUB => some .Osubl | .MUL => some .Omull
  | .BAND => some .Oandl | .BOR => some .Oorl | .XOR => some .Oxorl
  | _ => none

def shiftCount : expression → Option Cminor.Expr
  | .CONSTANT (.CONST_INT s) => do
    let some ⟨_, .Econst (.Ointconst n)⟩ := IntegerC.parseLiteral .rv32 s | none
    guard (n.toNat < 64)
    return .Econst (.Ointconst n)
  | _ => none

/-- The second field tracks signedness through the usual conversions
    between signed and unsigned long long. -/
def expr (env : Bindings) : expression → Option (Cminor.Expr × Bool)
  | .VARIABLE name => do
    let (i, u) ← env.lookup name
    return (.Evar (varName i), u)
  | .CONSTANT (.CONST_INT s) => do
    let n ← literal s
    return (.Econst (.Olongconst n), s.toUpper.contains 'U' || n.msb)
  | .UNARY .PLUS x => expr env x
  | .UNARY .MINUS x => do
    let (a, u) ← expr env x
    return (.Eunop .Onegl a, u)
  | .UNARY .BNOT x => do
    let (a, u) ← expr env x
    return (.Eunop .Onotl a, u)
  | .BINARY op x y => do
    let (a, u) ← expr env x
    match op with
    | .SHL => return (.Ebinop .Oshll a (← shiftCount y), u)
    | .SHR => return (.Ebinop (if u then .Oshrlu else .Oshrl) a (← shiftCount y), u)
    | _ =>
      let (b, v) ← expr env y
      return (.Ebinop (← binaryOp op) a b, u || v)
  | _ => none

def lowerFunction (t : Model) : definition → Option (String × Cminor.Function)
  | .FUNDEF specs (.Name name (.PROTO .JUSTBASE (params, false)) [] _) []
      (.BLOCK [.RETURN (some body) _] _) _ => do
    guard (t.splitlong && isLongLong specs)
    let ps := match params with
      | [.PARAM [.SpecType .Tvoid] none .JUSTBASE [] _] => []
      | _ => params
    let env ← bind ps
    let ids := env.reverse.map (fun binding => varName binding.2.1)
    let fn : Cminor.Function := ⟨⟨List.replicate ids.length .Xlong, .Xlong, cc_default⟩, ids, [], 0,
      .Sreturn (some (← expr env body).1)⟩
    return (name, fn)
  | _ => none

end SplitLong

/-- Compile every definition or reject the entire translation unit. -/
def compileText (t : Model) (file source : String) : Except String String := do
  let defs ← Parse.parse_preprocessed_text file source
  if defs.isEmpty then throw "expected function definitions"
  let mut names := []
  let mut chunks := []
  for decl in defs do
    let (name, emitted) ←
      match IntegerC.lowerFunction t decl, FP.lowerFunction decl, SplitLong.lowerFunction t decl with
      | some (name, fn), _, _ => pure (name, emitLeaf t name fn)
      | _, some (name, p, env, e), _ => pure (name, FP.emitC t name p env e)
      | _, _, some (name, fn) =>
        pure (name, (SplitLong.compileFunction fn).bind (emitBlock .rv32 name))
      | _, _, _ => throw s!"{file}: unsupported RISC-V leaf definition"
    if names.contains name || name.startsWith "__builtin_" then
      throw s!"duplicate or reserved function {name}"
    names := name :: names
    let some chunk := emitted | throw s!"cannot emit RISC-V leaf {name}"
    chunks := chunk :: chunks
  return String.join chunks.reverse

end LCC.RISCV
