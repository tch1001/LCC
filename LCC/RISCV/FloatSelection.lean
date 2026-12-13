/-
  Select homogeneous Cminor floating-point expressions. The deployed
  Cminor evaluator uses the build target's NaN payload policy. Numerical
  values, infinities and the sign of zero must agree exactly. NaN signs
  and payloads need not agree.
-/
import LCC.RISCV.FloatLeafProof

namespace LCC.RISCV.FP
open Flocq BinaryFloat

def Precision.toVal : (p : Precision) → p.Scalar → Val
  | .single => Val.Vsingle
  | .double => Val.Vfloat

def Precision.same : (p : Precision) → p.Scalar → p.Scalar → Prop
  | .single => Target.SameResult (p := 24) (e := 128)
  | .double => Target.SameResult (p := 53) (e := 1024)

theorem Precision.same_refl (p : Precision) (x : p.Scalar) : p.same x x := by
  cases p <;> exact Or.inl rfl

def Precision.isNaN : (p : Precision) → p.Scalar → Bool
  | .single, v => BinaryFloat.is_nan (prec := 24) (emax := 128) v
  | .double, v => BinaryFloat.is_nan (prec := 53) (emax := 1024) v

theorem Precision.same_value {p : Precision} {x y : p.Scalar} (h : p.same x y)
    (nonNan : p.isNaN y = false) : x = y := by
  cases p <;> rcases h with eq | ⟨_, nan⟩
  all_goals first | exact eq | exact False.elim (Bool.false_ne_true (nonNan.symm.trans nan))

private theorem spec_eq {p e : Nat} {x y : BinaryFloat p e}
    (a : Target.SameResult x y) : x.B2SF = y.B2SF := by
  rcases a with rfl | ⟨nx, ny⟩
  · rfl
  cases x <;> cases y <;> simp_all [is_nan, B2SF]

private theorem materialize {p e : Nat}
    (a b : {x : BinaryFloat p e // x.is_nan = true}) (x : SpecFloat) :
    Target.SameResult (SF2B a x) (SF2B b x) := by
  cases x <;> simp [Target.SameResult, SF2B, is_nan_build_nan]
  split <;> simp [is_nan_build_nan]

private theorem preserveSignOps {p e : Nat} {x y : BinaryFloat p e}
    (a : Target.SameResult x y)
    (n : BinaryFloat p e → {x : BinaryFloat p e // x.is_nan = true}) :
    Target.SameResult (Bopp n x) (Bopp n y) ∧
    Target.SameResult (Babs n x) (Babs n y) := by
  rcases a with rfl | ⟨nx, ny⟩
  · exact ⟨Or.inl rfl, Or.inl rfl⟩
  cases x <;> cases y <;> simp [is_nan] at nx ny
  simp [Bopp, Babs, Target.SameResult, is_nan_build_nan]

abbrev Vars := Ident → Option Index

def selectUnary : Precision → Cminor.UnaryOperation → Option Un
  | .single, .Onegfs | .double, .Onegf => some .neg
  | .single, .Oabsfs | .double, .Oabsf => some .abs
  | _, _ => none

def selectBinary : Precision → Cminor.BinaryOperation → Option Bin
  | .single, .Oaddfs | .double, .Oaddf => some .add
  | .single, .Osubfs | .double, .Osubf => some .sub
  | .single, .Omulfs | .double, .Omulf => some .mul
  | .single, .Odivfs | .double, .Odivf => some .div
  | _, _ => none

def selectExpr (p : Precision) (vars : Vars) : Cminor.Expr → Option Expr
  | .Evar id => (vars id).map Expr.arg
  | .Eunop op x => do
    return .unary (← selectUnary p op) (← selectExpr p vars x)
  | .Ebinop op x y => do
    return .binary (← selectBinary p op) (← selectExpr p vars x) (← selectExpr p vars y)
  | _ => none

variable {p : Precision} {t : Model} {mem : Mem}

theorem unary_correct {op : Cminor.UnaryOperation} {u : Un} {x y : p.Scalar}
    (sel : selectUnary p op = some u) (a : p.same x y) :
    ∃ z, Cminor.eval_unop op (p.toVal y) = some (p.toVal z) ∧ p.same (u.eval t p x) z := by
  cases p <;> cases op <;> simp [selectUnary] at sel <;> subst u <;> refine ⟨_, rfl, ?_⟩
  all_goals first | exact (preserveSignOps a _).1 | exact (preserveSignOps a _).2

theorem binary_correct {op : Cminor.BinaryOperation} {u : Bin} {x y v w : p.Scalar}
    (sel : selectBinary p op = some u) (a : p.same x y) (b : p.same v w) :
    ∃ z, Cminor.eval_binop op (p.toVal y) (p.toVal w) mem = some (p.toVal z) ∧
      p.same (u.eval t p x v) z := by
  cases p <;> cases op <;> simp [selectBinary] at sel <;> subst u <;> refine ⟨_, rfl, ?_⟩
  all_goals
    simp only [Precision.same, Bin.eval, Target.Format.add, Target.Format.sub,
      Target.Format.mul, Target.Format.div, Float.add, Float.sub, Float.mul, Float.div,
      Float32'.add, Float32'.sub, Float32'.mul, Float32'.div, Bplus, Bminus, Bmult, Bdiv,
      spec_eq a, spec_eq b]
    apply materialize

def Agree (p : Precision) (vars : Vars) (args : Bank p) (env : Cminor.env) :=
  ∀ id i, vars id = some i → PTree.get id env = some (p.toVal (args i))

variable {args : Bank p} {vars : Vars} {env : Cminor.env}
  {ge : Cminor.genv} {sp : Val}

private theorem bind_some {α β : Type} {x : Option α} {f : α → Option β} {b : β} :
    (x >>= f) = some b ↔ ∃ a, x = some a ∧ f a = some b := Option.bind_eq_some_iff

theorem selectExpr_eval {e : Cminor.Expr} {x : Expr}
    (agree : Agree p vars args env) (sel : selectExpr p vars e = some x) :
    ∃ z, Cminor.EvalExpr ge sp env mem e (p.toVal z) ∧ p.same (x.eval t p args) z := by
  induction e generalizing x with
  | Evar id =>
    simp [selectExpr] at sel
    obtain ⟨i, h, rfl⟩ := sel
    exact ⟨args i, .eval_Evar (agree id i h), p.same_refl _⟩
  | Eunop op a ih =>
    simp only [selectExpr, bind_some, pure, Option.some.injEq] at sel
    obtain ⟨u, hu, y, hy, rfl⟩ := sel
    obtain ⟨v, ev, eq⟩ := ih hy
    obtain ⟨z, val, good⟩ := unary_correct (t := t) hu eq
    exact ⟨z, .eval_Eunop ev val, good⟩
  | Ebinop op a b iha ihb =>
    simp only [selectExpr, bind_some, pure, Option.some.injEq] at sel
    obtain ⟨u, hu, x, hx, y, hy, rfl⟩ := sel
    obtain ⟨v, ev, eq⟩ := iha hx
    obtain ⟨w, ew, ewq⟩ := ihb hy
    obtain ⟨z, val, good⟩ := binary_correct (t := t) (mem := mem) hu eq ewq
    exact ⟨z, .eval_Ebinop ev ew val, good⟩
  | _ => simp [selectExpr] at sel

def compileCminor (p : Precision) (vars : Vars) (e : Cminor.Expr) :=
  (selectExpr p vars e).bind compile

theorem compileCminor_correct {e : Cminor.Expr} {v : Val} {code : Block}
    (rs : Bank p) (agree : Agree p vars args env)
    (gen : compileCminor p vars e = some code) (ev : Cminor.EvalExpr ge sp env mem e v) :
    ∃ z, v = p.toVal z ∧ p.same (run t p args code rs 0) z := by
  obtain ⟨x, sel, gen⟩ := Option.bind_eq_some_iff.mp gen
  rw [compile_correct t p args rs gen]
  obtain ⟨z, evz, h⟩ := selectExpr_eval (ge := ge) (sp := sp) (mem := mem) (t := t) agree sel
  exact ⟨z, Cminor.eval_expr_determ evz _ ev, h⟩

end LCC.RISCV.FP
