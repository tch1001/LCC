/-
  LCC — Lean C Compiler
  Port of CompCert `arm/SelectLongproof.v`: the theorems of `SplitLongproof`, in
  the form that the proofs of division and of instruction selection use.
-/
import LCC.ARM.Upper.SelectLong
import LCC.ARM.Upper.SplitLongproof

namespace LCC.ARM.Upper
namespace SelectLongproof

open CminorSel SplitLongproof

export SplitLongproof (eval_longconst is_longconst_sound eval_intoflong eval_longofint
  eval_longofintu eval_negl eval_notl eval_andl eval_orl eval_xorl eval_cmpl)

variable [Conf] [ExternalCalls]

/-- `ge` is the environment of a program that declares the runtime helpers. -/
class HelpersDeclared (ge : CminorSel.genv) [hf : SplitLong.HelperFunctions] : Prop where
  declared : ∃ prog, ge = Genv.globalenv prog ∧ helper_functions_declared prog hf

variable (prog : CminorSel.program) [hf : SplitLong.HelperFunctions]
variable (sp : Val) (e : CminorSel.env) (m : Mem)

local notation "ge" => Genv.globalenv prog

omit hf in
theorem eval_addl : binary_constructor_sound prog sp e m SelectLong.addl Val.addl :=
  SplitLongproof.eval_addl prog sp e m rfl

omit hf in
theorem eval_subl : binary_constructor_sound prog sp e m SelectLong.subl Val.subl :=
  SplitLongproof.eval_subl prog sp e m rfl

omit hf in
theorem eval_cmplu (c : Comparison) (le : Letenv)
    (a : Expr) (x : Val) (b : Expr) (y v : Val)
    (ha : EvalExpr ge sp e m le a x) (hb : EvalExpr ge sp e m le b y)
    (hcmp : Val.cmplu (Mem.valid_pointer m) c x y = some v) :
    EvalExpr ge sp e m le (SelectLong.cmplu c a b) v :=
  SplitLongproof.eval_cmplu prog sp e m c le a x b y v ha hb hcmp rfl

variable (HELPERS : helper_functions_declared prog hf)
include HELPERS

theorem eval_shll : binary_constructor_sound prog sp e m SelectLong.shll Val.shll :=
  SplitLongproof.eval_shll prog hf sp e m HELPERS

theorem eval_shrl : binary_constructor_sound prog sp e m SelectLong.shrl Val.shrl :=
  SplitLongproof.eval_shrl prog hf sp e m HELPERS

theorem eval_shrlu : binary_constructor_sound prog sp e m SelectLong.shrlu Val.shrlu :=
  SplitLongproof.eval_shrlu prog hf sp e m HELPERS

theorem eval_mull : binary_constructor_sound prog sp e m SelectLong.mull Val.mull :=
  SplitLongproof.eval_mull prog hf sp e m HELPERS

theorem eval_longoffloat (le : Letenv) (a : Expr) (x y : Val)
    (ha : EvalExpr ge sp e m le a x) (h : Val.longoffloat x = some y) :
    ∃ v, EvalExpr ge sp e m le (SelectLong.longoffloat a) v ∧ Val.lessdef y v :=
  SplitLongproof.eval_longoffloat prog hf sp e m le a x y ha h HELPERS

theorem eval_floatoflong (le : Letenv) (a : Expr) (x y : Val)
    (ha : EvalExpr ge sp e m le a x) (h : Val.floatoflong x = some y) :
    ∃ v, EvalExpr ge sp e m le (SelectLong.floatoflong a) v ∧ Val.lessdef y v :=
  SplitLongproof.eval_floatoflong prog hf sp e m le a x y ha h HELPERS

theorem eval_longofsingle (le : Letenv) (a : Expr) (x y : Val)
    (ha : EvalExpr ge sp e m le a x) (h : Val.longofsingle x = some y) :
    ∃ v, EvalExpr ge sp e m le (SelectLong.longofsingle a) v ∧ Val.lessdef y v :=
  SplitLongproof.eval_longofsingle prog hf sp e m le a x y ha h HELPERS

theorem eval_singleoflong (le : Letenv) (a : Expr) (x y : Val)
    (ha : EvalExpr ge sp e m le a x) (h : Val.singleoflong x = some y) :
    ∃ v, EvalExpr ge sp e m le (SelectLong.singleoflong a) v ∧ Val.lessdef y v :=
  SplitLongproof.eval_singleoflong prog hf sp e m le a x y ha h HELPERS

end SelectLongproof
end LCC.ARM.Upper
