/- Complete operation simulation, with successful translation ruling out
   malformed argument lists and residual long operations. -/
import LCC.ARM.SelectProof
import LCC.ARM.ConversionProof

namespace LCC.ARM.Asmgen

open Asm Asm.Preg Asm.Ireg Asm.ShiftOp Asm.Instruction

variable {cfg : Config} {syms : Symbols} {vp : ValidPtr} {ms : Mach.regset} {sp v : Val}
  {rs : Regset} {k tc : Code} {op : Operation} {args : List Mreg} {dst : Mreg}
  {ge : Mach.genv} {te : Genv Asm.Fundef} {s : List Mach.Stackframe}
  {fb : Block} {c : Mach.Code} {m : Mem}

set_option maxHeartbeats 1200000 in
theorem transl_op_cases (tr : transl_op cfg op args dst k = .ok tc) :
    CoreOp op args ∨ ExtraOp op args ∨ (∃ cond, op = .Ocmp cond) ∨
      ∃ cond ty a b rest, op = .Osel cond ty ∧ args = a :: b :: rest := by
  unfold transl_op at tr
  split at tr <;> first
    | contradiction
    | exact .inl (by constructor)
    | exact .inr (.inl (by constructor))
    | exact .inr (.inr (.inl ⟨_,rfl⟩))
    | exact .inr (.inr (.inr ⟨_,_,_,_,_,rfl,rfl⟩))

theorem transl_op_correct (ag : Agree ms sp rs)
    (tr : transl_op cfg op args dst k = .ok tc)
    (ev : eval_operation cfg syms sp op (Mach.reglist ms args) vp = some v) :
    Results cfg syms vp rs k dst v (destroyed_by_op cfg op) tc := by
  rcases transl_op_cases tr with core | extra | ⟨cond,rfl⟩ | ⟨cond,ty,a,b,rest,rfl,rfl⟩
  · exact (core.correct ag tr ev).results
  · exact extra.correct ag tr ev
  · simp only [eval_operation,Option.some.injEq] at ev
    subst v
    exact (cmp_correct ag tr).results
  · simp only [eval_operation,Mach.reglist,List.map_cons,Option.some.injEq] at ev
    subst v
    exact (sel_correct ag tr).results

theorem exec_Mop (env : EnvMatch cfg ge te) (ext : ExternalCall)
    (hm : Match cfg ge te (.State s fb sp (.Mop op args dst :: c) ms m) ⟨rs,m⟩)
    (ev : eval_operation cfg ge.symbols sp op (Mach.reglist ms args) (Mem.valid_pointer m) = some v) :
    ∃ out, QuietProgress cfg te ext ⟨rs,m⟩ ⟨out,m⟩ ∧ Match cfg ge te
      (.State s fb sp c (Mach.Regmap.set dst v (Mach.undef_regs (destroyed_by_op cfg op) ms)) m)
      ⟨out,m⟩ := by
  cases hm with
  | state stack find tr body pc ag parent =>
    rw [transl_code] at body
    obtain ⟨k,hk,gen⟩ := Res.bind_inversion body
    rw [← env.symbols] at ev
    obtain ⟨out, run, res, sp', keep⟩ := transl_op_correct ag gen ev
    obtain ⟨steps, pc'⟩ := run.steps pc ext
    refine ⟨out,steps,.state stack find tr hk pc' ⟨sp'.trans ag.stack,?_⟩ ?_⟩
    · intro r
      by_cases hr : r = dst
      · subst r; simpa only [Mach.Regmap.set, ↓reduceIte] using res
      simp only [Mach.Regmap.set, hr, ↓reduceIte]
      by_cases hd : r ∈ destroyed_by_op cfg op
      · exact .inl (Mach.undef_regs_same _ _ _ hd)
      · rw [Mach.undef_regs_other _ _ _ hd, keep _ hr hd]; exact ag.data _
    · intro h
      have move : op = .Omove := by
        cases op <;> first | rfl | contradiction
      subst op
      simp only [it1_is_parent, Bool.and_eq_true, bne_iff_ne] at h
      exact (keep .R12 (Ne.symm h.2) (by simp [destroyed_by_op])).trans (parent h.1)

end LCC.ARM.Asmgen
