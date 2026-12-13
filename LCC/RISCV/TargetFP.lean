/- The target-indexed Cminor evaluator gives exact NaN signs and
   payloads for RISC-V. No assumptions about source termination. -/
import LCC.RISCV.TargetCall
import LCC.RISCV.FloatCall

namespace LCC.RISCV.FP

def Precision.toTarget (t : Model) : (p : Precision) → p.Scalar → Target.Value t.target
  | .single => .single
  | .double => .float

variable {p : Precision} {t : Model} {args : Bank p} {vars : Vars} {env : Cminor.env}

private theorem readValue (x : p.Scalar) :
    Target.Cminor.readValue t.target (p.toVal x) = some (p.toTarget t x) := by
  apply (Target.Cminor.readValue_iff ..).mpr
  cases p <;> rfl

private theorem unary_target {op : Cminor.UnaryOperation} {u : Un}
    (sel : selectUnary p op = some u) (x : p.Scalar) :
    Target.Cminor.eval_unop op (p.toTarget t x) = some (p.toTarget t (u.eval t p x)) := by
  cases p <;> cases op <;> simp [selectUnary] at sel <;> subst u <;> rfl

private theorem binary_target {op : Cminor.BinaryOperation} {u : Bin}
    (sel : selectBinary p op = some u) (x y : p.Scalar) (m : Target.Memory t.target) :
    Target.Cminor.eval_binop op (p.toTarget t x) (p.toTarget t y) m =
      some (p.toTarget t (u.eval t p x y)) := by
  cases p <;> cases op <;> simp [selectBinary] at sel <;> subst u <;> rfl

theorem selectExpr_target {e : Cminor.Expr} {x : Expr}
    (agree : Agree p vars args env) (sel : selectExpr p vars e = some x)
    (symbols : Ident → Option LCC.Block) (sp : Target.Value t.target) (m : Target.Memory t.target) :
    Target.Cminor.eval symbols sp
      (fun i => (PTree.get i env).bind (Target.Cminor.readValue t.target)) m e =
      some (p.toTarget t (x.eval t p args)) := by
  induction e generalizing x with
  | Evar id =>
    simp [selectExpr] at sel
    obtain ⟨i, h, rfl⟩ := sel
    rw [Target.Cminor.eval, agree id i h]
    exact readValue (p := p) _
  | Eunop op a ih =>
    simp only [selectExpr, Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at sel
    obtain ⟨u, hu, y, hy, rfl⟩ := sel
    rw [Target.Cminor.eval, ih hy]
    exact unary_target hu _
  | Ebinop op a b iha ihb =>
    simp only [selectExpr, Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at sel
    obtain ⟨u, hu, x, hx, y, hy, rfl⟩ := sel
    rw [Target.Cminor.eval, iha hx, ihb hy]
    exact binary_target hu _ _ _
  | _ => simp [selectExpr] at sel

theorem compileCminor_target {e : Cminor.Expr} {code : Block}
    (rs : Bank p) (agree : Agree p vars args env) (gen : compileCminor p vars e = some code)
    (ge : Cminor.genv) (b : LCC.Block) (m : Mem) :
    Target.Cminor.evalIn t.target ge (.Vptr b POfs.zero) env m e =
      some (p.toVal (run t p args code rs 0)) := by
  obtain ⟨x, sel, compiled⟩ := Option.bind_eq_some_iff.mp gen
  rw [compile_correct t p args rs compiled, Target.Cminor.evalIn, TargetCall.read_sp,
    Option.bind_some, selectExpr_target agree sel]
  cases p <;> rfl

theorem compileFunction_target {f : Cminor.Function} {vs : List Val} {code : Block}
    (gen : compileFunction t p f = some code) (rs : Bank p)
    (actual : Arguments p args (loc_arguments t f.fn_sig) vs)
    (eff : Target.Cminor.Effects) (ge : Cminor.genv) (m : Mem) (k : Cminor.Cont) :
    ∃ m', Smallstep.Star (Target.Cminor.step t.target eff) ge (.Callstate (.Internal f) vs k m) E0
      (.Returnstate (p.toVal (run t p args code rs 0)) (Cminor.call_cont k) m') := by
  have typed (i : Index) : (Target.Cminor.readValue t.target (p.toVal (args i))).isSome &&
      Target.Cminor.argType t.target (p.toVal (args i)) p.xtype := by
    rw [readValue]
    cases p <;> rfl
  apply TargetCall.homogeneous argIndex_location gen actual typed _ eff ge m k
  intro vs x env agree compiled
  exact compileCminor_target (t := t) (args := args) rs agree compiled

end LCC.RISCV.FP
