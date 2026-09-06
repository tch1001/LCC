/-
  LCC — Lean C Compiler
  Port of CompCert `backend/RTLgenaux.ml`: the branch-orientation heuristic
  `more_likely` behind `RTLgen.more_likely`.

  UNVERIFIED GLUE.  The heuristic only affects CFG layout; the verified pass
  `RTLgen` takes it through the `BranchPredictionOracle` typeclass, whose
  instance is provided at the end of this file.
-/
import LCC.Backend.RTLgen

namespace LCC
namespace RTLgenaux

open CminorSel

/-! ## Size estimates of expressions

  Heuristic to orient if-then-else statements.  If `false` is returned the
  generated code has a conditional branch to the "then" branch and a
  fall-through to the "else" branch; if `true`, the opposite.  The heuristic
  estimates the sizes of the two branches (rough number of instructions) and
  puts the bigger one in fall-through position. -/

mutual
  /-- `RTLgenaux.size_expr`. -/
  def size_expr : Expr → Nat
    | .Evar _ => 0
    | .Eop _ args => 1 + size_exprs args
    | .Eload _ _ args => 1 + size_exprs args
    | .Econdition ce e1 e2 =>
        1 + size_condexpr ce + max (size_expr e1) (size_expr e2)
    | .Elet e1 e2 => size_expr e1 + size_expr e2
    | .Eletvar _ => 0
    | .Ebuiltin _ el => 2 + size_exprs el
    | .Eexternal _ _ el => 5 + size_exprs el

  /-- `RTLgenaux.size_exprs`. -/
  def size_exprs : ExprList → Nat
    | .Enil => 0
    | .Econs e1 el => size_expr e1 + size_exprs el

  /-- `RTLgenaux.size_condexpr`. -/
  def size_condexpr : CondExpr → Nat
    | .CEcond _ args => size_exprs args
    | .CEcondition c1 c2 c3 =>
        1 + size_condexpr c1 + size_condexpr c2 + size_condexpr c3
    | .CElet a c => size_expr a + size_condexpr c
end

/-- `RTLgenaux.size_exprlist`. -/
def size_exprlist (al : List Expr) : Nat :=
  al.foldr (fun a s => size_expr a + s) 0

/-- `RTLgenaux.size_builtin_args`. -/
def size_builtin_args (al : List (BuiltinArg Expr)) : Nat :=
  size_exprlist (params_of_builtin_args al)

/-- `RTLgenaux.size_exitexpr`. -/
def size_exitexpr : ExitExpr → Nat
  | .XEexit _ => 0
  | .XEjumptable arg _ => 2 + size_expr arg
  | .XEcondition c1 c2 c3 =>
      1 + size_condexpr c1 + size_exitexpr c2 + size_exitexpr c3
  | .XElet a c => size_expr a + size_exitexpr c

/-- `RTLgenaux.length_exprs`. -/
def length_exprs : ExprList → Nat
  | .Enil => 0
  | .Econs _ el => 1 + length_exprs el

/-- `RTLgenaux.size_eos`: size of an expression-or-symbol callee. -/
def size_eos : Sum Expr Ident → Nat
  | .inl e => size_expr e
  | .inr _ => 0

/-! ## Size estimates of statements

  `more_likely` is called once for every if-then-else conditional in the
  current function, so `size_stmt` is called once for every "then" or "else"
  branch.  To avoid quadratic behaviour the recursion depth through nested
  conditionals is bounded by `max_depth`; each statement is then visited at
  most `max_depth + 1` times. -/

/-- `RTLgenaux.max_depth`. -/
def max_depth : Nat := 4

/-- `RTLgenaux.max_size`. -/
def max_size : Nat := 100

/-- `RTLgenaux.size_stmt depth s` (the depth-bounded inner function). -/
def size_stmt_aux (depth : Nat) : Stmt → Nat
  | .Sskip => 0
  | .Sassign _ a => size_expr a
  | .Sstore _ _ args src => 1 + size_exprs args + size_expr src
  | .Scall _ _ eos args =>
      3 + size_eos eos + size_exprs args + length_exprs args
  | .Stailcall _ eos args =>
      3 + size_eos eos + size_exprs args + length_exprs args
  | .Sbuiltin _ (.EF_annot _ _ _) _ => 0
  | .Sbuiltin _ (.EF_debug _ _ _) _ => 0
  | .Sbuiltin _ _ args => 1 + size_builtin_args args
  | .Sseq s1 s2 => size_stmt_aux depth s1 + size_stmt_aux depth s2
  | .Sifthenelse ce s1 s2 =>
      match depth with
      | 0 => max_size
      | depth' + 1 =>
          size_condexpr ce
            + max (size_stmt_aux depth' s1) (size_stmt_aux depth' s2)
  | .Sloop s => 1 + 4 * size_stmt_aux depth s
  | .Sblock s => size_stmt_aux depth s
  | .Sexit _ => 1
  | .Sswitch xe => size_exitexpr xe
  | .Sreturn none => 2
  | .Sreturn (some arg) => 2 + size_expr arg
  | .Slabel _ s => size_stmt_aux depth s
  | .Sgoto _ => 1

/-- `RTLgenaux.size_stmt` (the outer, clamped version). -/
def size_stmt (s : Stmt) : Nat :=
  min (size_stmt_aux max_depth s) max_size

/-- `RTLgenaux.more_likely`: put the bigger branch in fall-through position. -/
def more_likely (_c : CondExpr) (ifso ifnot : Stmt) : Bool :=
  size_stmt ifso > size_stmt ifnot

/-- CompCert's branch-orientation heuristic as the `RTLgen` oracle. -/
instance instBranchPredictionOracle : RTLgen.BranchPredictionOracle where
  moreLikely := more_likely

end RTLgenaux
end LCC
