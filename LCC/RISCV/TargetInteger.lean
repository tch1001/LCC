/-
  Target independence for selected integer expressions. Every variable
  actually used must be an integer or undefined. This excludes pointer
  arithmetic even for Cminor operators with overloaded pointer cases.
-/
import LCC.RISCV.TargetCall

namespace LCC.RISCV.TargetCall
open Cminor

inductive Integer (env : Cminor.env) : Cminor.Expr → Prop where
  | var (x : Datum) {id : Ident} (get : PTree.get id env = some x.toVal) : Integer env (.Evar id)
  | word (x : Int32) : Integer env (.Econst (.Ointconst x))
  | long (x : Int64) : Integer env (.Econst (.Olongconst x))
  | unary {op u e} (sel : selectUnary op = some u) (a : Integer env e) : Integer env (.Eunop op e)
  | binary {op u e f} (sel : selectBinary op = some u) (a : Integer env e) (b : Integer env f) :
      Integer env (.Ebinop op e f)

theorem translExpr_integer {params : Params} {env : Cminor.env} {rs : Regs}
    {expr : Expr} {d : Fin 6} {free : List (Fin 6)} {code : Code}
    (agree : Agree params env rs) (gen : translExpr params expr d free = some code) :
    Integer env expr := by
  induction expr generalizing d free code with
  | Evar id =>
    simp only [translExpr, Option.bind_eq_bind, Option.bind_eq_some_iff] at gen
    obtain ⟨⟨i, ty⟩, get, _⟩ := gen
    exact .var _ (agree id i ty get)
  | Econst c =>
    cases c <;> simp [translExpr] at gen
    · exact .word _
    · exact .long _
  | Eunop op e ih =>
    simp only [translExpr, Option.bind_eq_bind, Option.bind_eq_some_iff] at gen
    obtain ⟨u, sel, _, h, _⟩ := gen
    exact .unary sel (ih h)
  | Ebinop op e f ihe ihf =>
    cases free with
    | nil => simp [translExpr] at gen
    | cons r rest =>
      simp only [translExpr, Option.bind_eq_bind, Option.bind_eq_some_iff] at gen
      obtain ⟨u, sel, _, he, _, hf, _⟩ := gen
      exact .binary sel (ihe he) (ihf hf)
  | Eload => simp [translExpr] at gen

def encode (t : Target) (x : Datum) := Target.Value.ofVal t x.toVal

private theorem read_integer (t : Target) (x : Datum) :
    Target.Cminor.readValue t x.toVal = some (encode t x) := by
  apply (Target.Cminor.readValue_iff ..).mpr
  cases x <;> rfl

private theorem unary_independent (t : Target) {op : UnaryOperation} {u : Unary}
    (sel : selectUnary op = some u) (x : Datum) :
    Target.Cminor.eval_unop op (encode t x) = some (encode t (u.eval x)) := by
  cases op <;> simp [selectUnary] at sel <;> subst u <;> cases x <;> rfl

private theorem binary_map (t : Target) {op : BinaryOperation} {u : Binary}
    (sel : selectBinary op = some u) (x y : Datum) (m : Mem) :
    Target.Cminor.eval_binop op (encode t x) (encode t y) ⟨m⟩ =
      (Cminor.eval_binop op x.toVal y.toVal m).map (Target.Value.ofVal t) := by
  cases op <;> simp [selectBinary] at sel <;> cases x <;> cases y <;> rfl

private theorem binary_independent (t : Target) {op : BinaryOperation} {u : Binary}
    (sel : selectBinary op = some u) (x y : Datum) (m : Mem) :
    Target.Cminor.eval_binop op (encode t x) (encode t y) ⟨m⟩ =
      ((Cminor.eval_binop op x.toVal y.toVal m).map Datum.project).map (encode t) := by
  rw [binary_map t sel]
  have h := selectBinary_correct sel x y m
  cases eq : Cminor.eval_binop op x.toVal y.toVal m with
  | none => rfl
  | some v =>
    rw [eq] at h
    change v = _ at h
    subst v
    cases u.eval x y <;> rfl

/-- There is a common optional value, including the stuck case, for all
    targets. Both global symbols and the stack pointer are irrelevant. -/
theorem Integer.independent {env : Cminor.env} {x : Expr} (e : Integer env x) (m : Mem) :
    ∃ result : Option Datum, ∀ (t : Target) symbols (sp : Target.Value t),
      Target.Cminor.eval symbols sp
        (fun i => (PTree.get i env).bind (Target.Cminor.readValue t)) ⟨m⟩ x =
        result.map (encode t) := by
  induction e with
  | var d h =>
    refine ⟨some d, ?_⟩
    intro t syms sp
    rw [Target.Cminor.eval, h, Option.bind_some, read_integer]
    rfl
  | word d => exact ⟨some (.word d), fun _ _ _ => rfl⟩
  | long d => exact ⟨some (.long d), fun _ _ _ => rfl⟩
  | @unary op u _ sel _ ih =>
    obtain ⟨r, eq⟩ := ih
    refine ⟨r.map u.eval, ?_⟩
    intro t syms sp
    rw [Target.Cminor.eval, eq]
    cases r with
    | none => rfl
    | some d => exact unary_independent t sel d
  | @binary op u _ _ sel _ _ ih₁ ih₂ =>
    obtain ⟨a, ha⟩ := ih₁
    obtain ⟨b, hb⟩ := ih₂
    refine ⟨do
      let x ← a
      let y ← b
      (Cminor.eval_binop op x.toVal y.toVal m).map Datum.project, ?_⟩
    intro t syms sp
    rw [Target.Cminor.eval, ha, hb]
    cases a <;> cases b <;> try rfl
    exact binary_independent t sel _ _ m

theorem Integer.evalIn_iff {env : Cminor.env} {x : Expr} (e : Integer env x) (t : Model)
    (ge : genv) (b : Block) (m : Mem) (v : Val) :
    Target.Cminor.evalIn t.target ge (.Vptr b POfs.zero) env m x = some v ↔
    EvalExpr ge (.Vptr b POfs.zero) env m x v := by
  obtain ⟨r, h⟩ := e.independent m
  rw [← Target.Cminor.run_iff, ← Target.Cminor.evalIn_built]
  have hbuilt : Target.Cminor.readValue Target.built (.Vptr b POfs.zero) = some (.ptr b 0) := by
    apply (Target.Cminor.readValue_iff ..).mpr
    rfl
  simp only [Target.Cminor.evalIn, read_sp, hbuilt, Option.bind_some, h]
  cases r with
  | none => rfl
  | some d => cases d <;> rfl

end LCC.RISCV.TargetCall
