/-
  A guarded Csyntax entry to the PowerPC integer leaf compiler.
  Csyntax is already typed. Keep architecture-dependent expressions,
  memory, data definitions and calls out of this path.
-/
import LCC.Cfrontend.SimplExpr
import LCC.Cfrontend.SimplLocals
import LCC.Cfrontend.Cshmgen
import LCC.Cfrontend.Cminorgen
import LCC.PowerPC.Program

namespace LCC.PowerPC.Compiler

def integerType : Ctypes.type → Bool
  | .Tint _ _ _ => true
  | _ => false

def integerExpr : Csyntax.expr → Bool
  | .Eval (.Vint _) ty => integerType ty
  | .Eunop _ a ty | .Ecast a ty => integerType ty && integerExpr a
  | .Ebinop _ a b ty => integerType ty && integerExpr a && integerExpr b
  | _ => false

def integerBody : Csyntax.statement → Bool
  | .Sreturn (some a) => integerExpr a
  | .Sskip => true
  | .Ssequence a b => integerBody a && integerBody b
  | _ => false

/-- Permit unused external declarations, e.g. compiler builtins.
    The only internal definition must be an integer main. -/
def supportedDecl (entry : Ident) (d : Ident × Globdef Csyntax.fundef Ctypes.type) : Bool :=
  match d.2 with
  | .Gfun (.External ..) => true
  | .Gfun (.Internal f) =>
    d.1 == entry && f.fn_params.isEmpty && f.fn_vars.isEmpty &&
    decide (f.fn_return = Ctypes.type_int32s) && integerBody f.fn_body
  | .Gvar _ => false

def success {α : Type} : Res α → Option α
  | .ok a => some a
  | .error _ => none

/-- Same four transformations used in the initial segment of LCC.Compiler. -/
def lower [CompilerOptions] [SimplExpr.FreshIdentOracle] (p : Csyntax.program) :
    Option Cminor.program := do
  let p₁ ← success (SimplExpr.transl_program p)
  let p₂ ← success (SimplLocals.transf_program p₁)
  let p₃ ← success (Cshmgen.transl_program p₂)
  success (Cminorgen.transl_program p₃)

/-- Raw PowerPC instruction bytes, including the final blr. This path only
    uses the common integer instruction subset of the three processor models. -/
def compile [CompilerOptions] [SimplExpr.FreshIdentOracle] (target : Target)
    (p : Csyntax.program) : Option (List Byte) :=
  match Config.ofTarget target with
  | none => none
  | some _ =>
    if p.prog_defs.all (supportedDecl p.prog_main) then (lower p).bind Main.compile
    else none

end LCC.PowerPC.Compiler
