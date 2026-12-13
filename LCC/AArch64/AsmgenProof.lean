/- Connect executable Asmgen translation to Op and Asm semantics. -/
import LCC.AArch64.ImmediateProof
import LCC.AArch64.AsmgenOp
import LCC.AArch64.Eval

namespace LCC.AArch64.Asmgen
open Asm

/-- The compiled result agrees with evaluation and every other register
    visible to Mach is preserved. The complete continuation remains. -/
def ImplementsConst {F V : Type} (ge : LCC.Genv.T F V) (sp : Val) (m : Mem)
    (op : Operation) (res : Mreg) (c k : Code) (rs : Regset) : Prop :=
  ∃ rs', Executes exec_move c rs k rs' ∧
    eval_operation ge sp op [] m = some (rs' (preg_of res)) ∧
    (∀ r, r ≠ res → rs' (preg_of r) = rs (preg_of r)) ∧ rs' .SP = rs .SP

private theorem const_effect {F V : Type} {ge : LCC.Genv.T F V} {sp : Val} {m : Mem}
    {op : Operation} {res : Mreg} {c k : Code} {rs : Regset} {rd : Ireg} {v : Val}
    (hr : preg_of res = .IR rd) (he : eval_operation ge sp op [] m = some v)
    (h : ∃ t, Executes exec_move c rs k t ∧ Effect rs rd v t) :
    ImplementsConst ge sp m op res c k rs := by
  obtain ⟨t, run, result⟩ := h
  refine ⟨t, run, ?_, ?_, result.preserved _ (by decide) (by simp)⟩
  · rw [hr, result.result, he]
  · intro r hne
    exact result.preserved _ (preg_not_reserved r).2.2.2.2
      (fun e => hne (preg_of_injective (e.trans hr.symm)))

theorem transl_intconst_correct {F V : Type} (ge : LCC.Genv.T F V) (sp : Val) (m : Mem)
    (reloc : Ident → Bool) (n : Int32) (res : Mreg) (c k : Code) (rs : Regset)
    (h : transl_op reloc (.Ointconst n) [] res k = .ok c) :
    ImplementsConst ge sp m (.Ointconst n) res c k rs := by
  change Res.bind (ireg_of res) (fun r => .ok (loadimm32 r n k)) = .ok c at h
  cases hr : preg_of res <;> simp only [ireg_of, hr, Res.bind, Res.ok.injEq] at h <;>
    try contradiction
  subst c
  exact const_effect hr rfl (loadimm32_correct _ _ _ _)

theorem transl_longconst_correct {F V : Type} (ge : LCC.Genv.T F V) (sp : Val) (m : Mem)
    (reloc : Ident → Bool) (n : Int64) (res : Mreg) (c k : Code) (rs : Regset)
    (h : transl_op reloc (.Olongconst n) [] res k = .ok c) :
    ImplementsConst ge sp m (.Olongconst n) res c k rs := by
  change Res.bind (ireg_of res) (fun r => .ok (loadimm64 r n k)) = .ok c at h
  cases hr : preg_of res <;> simp only [ireg_of, hr, Res.bind, Res.ok.injEq] at h <;>
    try contradiction
  subst c
  exact const_effect hr rfl (loadimm64_correct _ _ _ _)

end LCC.AArch64.Asmgen
