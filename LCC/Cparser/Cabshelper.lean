/-
  LCC — Lean C Compiler
  Port of `cparser/Cabshelper.ml` (OCaml, unverified glue).

  The verified parser produces `Cabs` syntax, while the elaborator and its
  diagnostics use these small structural helpers.  OCaml's formatter
  callback is represented by a returned `String`; callers can pass that
  string to whatever output channel they use.
-/
import LCC.Cparser.Cabs

namespace LCC.Cparser

/-! ## Specifier predicates -/

/-- `Cabshelper.isStatic`: whether a specifier list contains `static`. -/
def isStatic : List spec_elem → Bool
  | [] => false
  | .SpecStorage .STATIC :: _ => true
  | _ :: rest => isStatic rest

/-- `Cabshelper.isExtern`: whether a specifier list contains `extern`. -/
def isExtern : List spec_elem → Bool
  | [] => false
  | .SpecStorage .EXTERN :: _ => true
  | _ :: rest => isExtern rest

/-- `Cabshelper.isInline`: whether a specifier list contains `inline`. -/
def isInline : List spec_elem → Bool
  | [] => false
  | .SpecFunction .INLINE :: _ => true
  | _ :: rest => isInline rest

/-- `Cabshelper.isTypedef`: whether a specifier list contains `typedef`. -/
def isTypedef : List spec_elem → Bool
  | [] => false
  | .SpecStorage .TYPEDEF :: _ => true
  | _ :: rest => isTypedef rest

/-! ## Source locations -/

/-- `Cabshelper.get_definitionloc`: source location carried by a definition. -/
def get_definitionloc : definition → loc
  | .FUNDEF _ _ _ _ l => l
  | .DECDEF _ l => l
  | .PRAGMA _ l => l
  | .STATIC_ASSERT _ _ _ _ l => l

/-- `Cabshelper.get_statementloc`: source location carried by a statement. -/
def get_statementloc : statement → loc
  | .NOP l => l
  | .COMPUTATION _ l => l
  | .BLOCK _ l => l
  | .If _ _ _ l => l
  | .WHILE _ _ l => l
  | .DOWHILE _ _ l => l
  | .FOR _ _ _ _ l => l
  | .BREAK l => l
  | .CONTINUE l => l
  | .RETURN _ l => l
  | .SWITCH _ _ l => l
  | .CASE _ _ l => l
  | .DEFAULT _ l => l
  | .LABEL _ _ l => l
  | .GOTO _ l => l
  | .ASM _ _ _ _ _ _ l => l
  | .DEFINITION d => get_definitionloc d

/-- `Cabshelper.string_of_loc`: compact `file:line` rendering. -/
def string_of_loc (l : loc) : String :=
  l.filename ++ ":" ++ toString l.lineno

/-- Lean string equivalent of OCaml `Cabshelper.format_loc`.

    The OCaml helper accepts a mutable `Format.formatter`; Lean's pure glue
    keeps the rendered fragment as a string so it can be emitted by the
    caller without introducing formatter state into the AST layer.
-/
def format_loc (l : loc) : String :=
  string_of_loc l

end LCC.Cparser
