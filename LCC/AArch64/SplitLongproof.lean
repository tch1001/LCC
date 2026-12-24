/-
  LCC — Lean C Compiler
  The part of CompCert `backend/SplitLongproof.v` that a target with 64-bit
  integer registers uses: the declarations of the runtime helpers, the
  recognition of constants and the low word.
-/
import LCC.AArch64.SplitLong
import LCC.AArch64.SelectOpproof

namespace LCC.AArch64
namespace SplitLongproof

open CminorSel SplitLong EvalOp SelectOpproof

/-- `SplitLongproof.helper_declared`. -/
def helper_declared {F V : Type} (p : Program (Fundef F) V)
    (id : Ident) (name : String) (sg : Signature) : Prop :=
  PTree.get id (prog_defmap p) =
    some (.Gfun (.External (.EF_runtime name sg)))

/-- `SplitLongproof.helper_functions_declared`. -/
def helper_functions_declared (p : CminorSel.program)
    (hf : HelperFunctions) : Prop :=
  helper_declared p hf.i64_dtos "__compcert_i64_dtos" sig_f_l ∧
  helper_declared p hf.i64_dtou "__compcert_i64_dtou" sig_f_l ∧
  helper_declared p hf.i64_stod "__compcert_i64_stod" sig_l_f ∧
  helper_declared p hf.i64_utod "__compcert_i64_utod" sig_l_f ∧
  helper_declared p hf.i64_stof "__compcert_i64_stof" sig_l_s ∧
  helper_declared p hf.i64_utof "__compcert_i64_utof" sig_l_s ∧
  helper_declared p hf.i64_sdiv "__compcert_i64_sdiv" sig_ll_l ∧
  helper_declared p hf.i64_udiv "__compcert_i64_udiv" sig_ll_l ∧
  helper_declared p hf.i64_smod "__compcert_i64_smod" sig_ll_l ∧
  helper_declared p hf.i64_umod "__compcert_i64_umod" sig_ll_l ∧
  helper_declared p hf.i64_shl "__compcert_i64_shl" sig_li_l ∧
  helper_declared p hf.i64_shr "__compcert_i64_shr" sig_li_l ∧
  helper_declared p hf.i64_sar "__compcert_i64_sar" sig_li_l ∧
  helper_declared p hf.i64_umulh "__compcert_i64_umulh" sig_ll_l ∧
  helper_declared p hf.i64_smulh "__compcert_i64_smulh" sig_ll_l

variable [ExternalCalls]
variable (ge : CminorSel.genv) (sp : Val) (e : CminorSel.env) (m : Mem)

/-- `SplitLongproof.is_longconst_sound`. -/
theorem is_longconst_sound (le : Letenv) (a : Expr) (x : Val) (n : Int64)
    (hc : is_longconst a = some n) (ha : EvalExpr ge sp e m le a x) : x = .Vlong n := by
  unfold is_longconst at hc
  split at hc
  · cases hc
    obtain ⟨x, y, hx, hy, ⟨⟩⟩ := inv2 ha
    cases inv0 hx
    cases inv0 hy
    rfl
  · cases hc

/-- `SplitLongproof.eval_lowlong`. -/
theorem eval_lowlong : unary_constructor_sound ge sp e m lowlong Val.loword := by
  intro le a x ha
  unfold lowlong
  split
  · obtain ⟨x, y, _, hy, ⟨⟩⟩ := inv2 ha
    refine ⟨y, hy, ?_⟩
    cases x <;> cases y <;> try exact .lessdef_undef _
    simp only [Val.longofwords, Val.loword, I64.lo_ofwords]
    exact .lessdef_refl _
  · exact ⟨_, op1 ha rfl, .lessdef_refl _⟩

end SplitLongproof
end LCC.AArch64
