/- RV32 selection of paired 64-bit expressions from Cminor. -/
import LCC.RISCV.SplitLongProof

namespace LCC.RISCV.SplitLong

abbrev Vars := Ident → Option Arg

def varName (i : Arg) := Pos.ofNat2 (i.val + 1)

def varIndex (id : Ident) : Option Arg :=
  if h : id.toNat - 1 < 4 then some ⟨id.toNat - 1, h⟩ else none

theorem varIndex_name (i : Arg) : varIndex (varName i) = some i := by
  revert i
  decide +kernel

def selectAtom (vars : Vars) : Cminor.Expr → Option Atom
  | .Evar id => (vars id).map Atom.arg
  | .Econst (.Olongconst n) => some (.const n)
  | _ => none

def selectOp : Cminor.BinaryOperation → Option Op
  | .Oaddl => some .add
  | .Osubl => some .sub
  | .Omull => some .mul
  | .Oandl => some .and
  | .Oorl => some .or
  | .Oxorl => some .xor
  | _ => none

def selectExpr (vars : Vars) : Cminor.Expr → Option Expr
  | .Eunop .Onegl a => (selectExpr vars a).map Expr.neg
  | .Eunop .Onotl a => (selectExpr vars a).map Expr.not
  | .Ebinop op a b => do
    let u ← selectOp op
    let x ← selectExpr vars a
    let y ← selectAtom vars b
    return .binary u x y
  | other => (selectAtom vars other).map Expr.atom

def compileCminor (vars : Vars) (e : Cminor.Expr) : Option Code :=
  (selectExpr vars e).map compile

def Agree (vars : Vars) (args : Arg → Int64) (env : Cminor.env) :=
  ∀ id i, vars id = some i → PTree.get id env = some (.Vlong (args i))

variable {args : Arg → Int64} {vars : Vars} {env : Cminor.env}
  {ge : Cminor.genv} {sp : Val} {mem : Mem}

private theorem atom_eval {e : Cminor.Expr} {x : Atom}
    (agree : Agree vars args env) (sel : selectAtom vars e = some x) :
    Cminor.EvalExpr ge sp env mem e (.Vlong (x.eval args)) := by
  cases e with
  | Evar id =>
    simp [selectAtom] at sel
    obtain ⟨i, h, rfl⟩ := sel
    exact .eval_Evar (agree id i h)
  | Econst c =>
    cases c <;> simp [selectAtom] at sel
    subst x
    exact .eval_Econst rfl
  | _ => simp [selectAtom] at sel

private theorem binary_eval {op : Cminor.BinaryOperation} {u : Op}
    (sel : selectOp op = some u) (x y : Int64) :
    Cminor.eval_binop op (.Vlong x) (.Vlong y) mem = some (.Vlong (u.eval x y)) := by
  cases op <;> simp [selectOp] at sel <;> subst u <;> rfl

private theorem bind_some {α β : Type} {x : Option α} {f : α → Option β} {b : β} :
    (x >>= f) = some b ↔ ∃ a, x = some a ∧ f a = some b := Option.bind_eq_some_iff

theorem selectExpr_eval {e : Cminor.Expr} {x : Expr}
    (agree : Agree vars args env) (sel : selectExpr vars e = some x) :
    Cminor.EvalExpr ge sp env mem e (.Vlong (x.eval args)) := by
  induction e using selectExpr.induct generalizing x with
  | case1 a ih =>
    rw [selectExpr.eq_1, Option.map_eq_some_iff] at sel
    obtain ⟨y, h, rfl⟩ := sel
    exact .eval_Eunop (ih h) rfl
  | case2 a ih =>
    rw [selectExpr.eq_2, Option.map_eq_some_iff] at sel
    obtain ⟨y, h, rfl⟩ := sel
    exact .eval_Eunop (ih h) rfl
  | case3 op a b ih =>
    simp only [selectExpr, bind_some, pure, Option.some.injEq] at sel
    obtain ⟨u, hu, left, hl, right, hr, rfl⟩ := sel
    exact .eval_Ebinop (ih hl) (atom_eval agree hr) (binary_eval hu _ _)
  | case4 other h₁ h₂ h₃ =>
    rw [selectExpr.eq_4 _ _ h₁ h₂ h₃, Option.map_eq_some_iff] at sel
    obtain ⟨y, h, rfl⟩ := sel
    exact atom_eval agree h

/-- Values in the ABI pairs must be concrete 64-bit integers. No use of
    the pointer semantics of Vlong is possible for this fragment. -/
theorem compileCminor_correct {e : Cminor.Expr} {v : Val} {code : Code} {rs : Regs}
    (agree : Agree vars args env) (incoming : Incoming rs args)
    (gen : compileCminor vars e = some code) (ev : Cminor.EvalExpr ge sp env mem e v) :
    ∃ n, v = .Vlong n ∧ holds (run code rs) (.arg 0) (.arg 1) n := by
  obtain ⟨x, sel, rfl⟩ := Option.map_eq_some_iff.mp gen
  exact ⟨x.eval args, Cminor.eval_expr_determ (selectExpr_eval agree sel) _ ev,
    compile_correct x incoming⟩

end LCC.RISCV.SplitLong
