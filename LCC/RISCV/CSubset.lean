/- Experimental preprocessed C adapter. See PostParity-riscv.md for limits. -/
import LCC.RISCV.IntegerC
import LCC.RISCV.FloatLeaf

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

def lowerFunction : definition → Option (String × Precision × Expr)
  | .FUNDEF specs (.Name name (.PROTO .JUSTBASE (params, false)) [] _) []
      (.BLOCK [.RETURN (some body) _] _) _ => do
    let p ← precision specs
    let env ← bind p params
    return (name, p, ← expr p env body)
  | _ => none

end FP

/-- Compile every definition or reject the entire translation unit. -/
def compileText (t : Model) (file source : String) : Except String String := do
  let defs ← Parse.parse_preprocessed_text file source
  if defs.isEmpty then throw "expected function definitions"
  let mut names := []
  let mut chunks := []
  for decl in defs do
    let (name, emitted) ←
      match IntegerC.lowerFunction t decl, FP.lowerFunction decl with
      | some (name, fn), _ => pure (name, emitLeaf t name fn)
      | _, some (name, p, e) => pure (name, FP.emit p name e)
      | _, _ => throw s!"{file}: unsupported RISC-V leaf definition"
    if names.contains name || name.startsWith "__builtin_" then
      throw s!"duplicate or reserved function {name}"
    names := name :: names
    let some chunk := emitted | throw s!"cannot emit RISC-V leaf {name}"
    chunks := chunk :: chunks
  return String.join chunks.reverse

end LCC.RISCV
