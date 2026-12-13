/- AArch64 sign/zero extension followed by a shifted move or arithmetic. -/
import LCC.AArch64.AsmField

namespace LCC.AArch64.Asmgen
open Asm

def extend_word (ext : Extension) (v : Val) :=
  match ext with
  | .Xsgn32 => Val.longofint v
  | .Xuns32 => Val.longofintu v

theorem extend_le (ext : Extension) (a : Amount64) {x y : Val} (le : Val.lessdef x y) :
    Val.lessdef (AArch64.eval_extend ext x a) (AArch64.eval_extend ext y a) := by
  cases le
  · exact .lessdef_refl _
  · cases ext <;> exact .lessdef_undef _

theorem eval_transl_extension (ext : Extension) (a : Amount64) (x : Val) :
    Asm.eval_extend x (transl_extension ext a) = AArch64.eval_extend ext x a := by
  cases ext <;> rfl

private theorem extend_zero (ext : Extension) (x : Val) :
    Val.shll (extend_word ext x) (.Vint I32.zero) = extend_word ext x := by
  cases ext <;> cases x <;> try rfl
  all_goals
    change Val.Vlong (I64.shl' _ I32.zero) = _
    rw [I64.shl'_zero]
    rfl

private theorem zero_add_shift (x : Val) (n : Int32) :
    Val.addl (.Vlong I64.zero) (Val.shll x (.Vint n)) = Val.shll x (.Vint n) := by
  cases x <;> try rfl
  simp only [Val.shll]
  split
  · simp [Val.addl, I64.add, show I64.zero = 0 from rfl]
  · rfl

section
variable (rel : Relocation) (ge : Asm.Genv) (rs : Regset) (rd : Ireg)
    (ext : Extension) (a : Amount64) (k : Code)

theorem move_extended_plan (ra : Ireg) :
    Writes rel ge (.IR rd) (AArch64.eval_extend ext (rs (.IR ra)) a) k
      (move_extended rd ra ext a k) rs := by
  change Writes _ _ _ (Val.shll (extend_word ext (rs (.IR ra))) (.Vint a)) _ _ _
  unfold move_extended
  split
  next hz =>
    rw [hz, extend_zero]
    cases ext <;> exact .last (by simp) (fun _ _ => rfl)
  next =>
    let x := extend_word ext (rs (.IR ra))
    have last : Writes rel ge (.IR rd) (Val.shll x (.Vint a)) k
        (.Padd .X rd .XZR rd (.SOlsl a) :: k) (write rs (.IR rd) x) := by
      refine .last (by simp) ?_
      intro tf m
      change Outcome.Next (write _ _ (Val.addl (.Vlong I64.zero)
        (Val.shll (write rs (.IR rd) x (.IR rd)) (.Vint a)))) m = _
      rw [(write_effect rs rd x).result, zero_add_shift]
    cases ext <;> exact .first (.inl rfl) (by simp) (fun _ _ => rfl) last

theorem arith_extended_plan (ra rb : Ireg) (safe : ra ≠ .X16) (sub : Bool) :
    Writes rel ge (.IR rd)
      ((if sub then Val.subl else Val.addl) (rs (.IR ra)) (AArch64.eval_extend ext (rs (.IR rb)) a))
      k (arith_extended (if sub then Instruction.Psubext else Instruction.Paddext)
        (if sub then Instruction.Psub .X else Instruction.Padd .X) rd ra rb ext a k) rs := by
  by_cases h : I32.ltu a.val (I32.repr 5) = true
  · rw [arith_extended, if_pos h]
    cases sub <;> cases ext <;> exact .last (by simp) (fun _ _ => rfl)
  · rw [arith_extended, if_neg h]
    let x := extend_word ext (rs (.IR rb))
    let t := write rs (.IR .X16) x
    have read : t (.IR ra) = rs (.IR ra) :=
      (write_effect rs .X16 x).preserved _ (by simp) (by simp [safe])
    have last : Writes rel ge (.IR rd)
        ((if sub then Val.subl else Val.addl) (rs (.IR ra)) (Val.shll x (.Vint a))) k
        ((if sub then Instruction.Psub .X else Instruction.Padd .X) rd ra .X16 (.SOlsl a) :: k) t := by
      refine .last (by cases sub <;> simp) ?_
      intro tf m
      rw [← read, ← show t (.IR .X16) = x from (write_effect rs .X16 x).result]
      cases sub <;> rfl
    cases ext <;> exact .first (.inr rfl) (by simp) (fun _ _ => rfl) last

end
end LCC.AArch64.Asmgen
