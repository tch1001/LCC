/- Comparison values and conditional selection in both register banks. -/
import LCC.AArch64.AsmCond

namespace LCC.AArch64.Asmgen
open Asm Smallstep

inductive ChoicePlan (rel : Relocation) (ge : Asm.Genv) (m : Mem) (dst : Preg)
    (v : Val) (k ac : Code) (rs : Regset) : Prop where
  | plain {w} (run : Writes rel ge dst w k ac rs) (le : Val.lessdef v w)
  | tested {i cc ob} (plan : CondPlan rel ge m cc ob (i :: k) ac rs)
      (plain : ∀ l, i ≠ .Plabel l)
      (finish : ∀ t : Regset, (∀ r, t (preg_of r) = rs (preg_of r)) →
        (∀ b, ob = some b → eval_testcond cc t = some b) →
        ∃ w, Writes rel ge dst w k (i :: k) t ∧ Val.lessdef v w)

theorem ChoicePlan.steps [ExternalCalls] (abi : Archi.AbiKind)
    {rel : Relocation} {ge : Asm.Genv} {m : Mem} {dst : Mreg} {v : Val}
    {k ac : Code} {rs : Regset} (plan : ChoicePlan rel ge m (preg_of dst) v k ac rs)
    (loc : Located ge rs ac) :
    ∃ t, Plus (Step abi rel) ge (.State rs m) E0 (.State t m) ∧ Located ge t k ∧
      t .SP = rs .SP ∧ SameBlock rs t ∧ Val.lessdef v (t (preg_of dst)) ∧
      ∀ r, r ≠ dst → t (preg_of r) = rs (preg_of r) := by
  cases plan with
  | plain run le =>
    obtain ⟨t, steps, next, tsp, same, result, kept⟩ := run.steps abi m loc
    exact ⟨t, steps, next, tsp, same, by rw [result]; exact le, kept⟩
  | tested plan _ finish =>
    obtain ⟨t, steps, ready, tsp, same, kept, test⟩ := plan.steps abi loc
    obtain ⟨w, run, le⟩ := finish t kept test
    obtain ⟨u, tail, done, usp, same', result, saved⟩ := run.steps abi m ready
    exact ⟨u, plus_trans _ steps tail rfl, done, usp.trans tsp, fun b h => same' b (same b h),
      by rw [result]; exact le, fun r ne => (saved r ne).trans (kept r)⟩

def condition_value (rs : Regset) (m : Mem) (c : Condition) (args : List Mreg) :=
  eval_condition c (Mach.reglist (rs ∘ preg_of) args) m

theorem cmp_plan (rel : Relocation) (ge : Asm.Genv) (m : Mem) (rs : Regset)
    {c : Condition} {args : List Mreg} {k ac : Code} {dst : Mreg} {reloc : Ident → Bool}
    (tr : transl_op reloc (.Ocmp c) args dst k = .ok ac) :
    ChoicePlan rel ge m (preg_of dst) (Val.of_optbool (condition_value rs m c args)) k ac rs := by
  change Res.bind (ireg_of dst)
    (fun rd => transl_cond c args (.Pcset rd (cond_for_cond c) :: k)) = .ok ac at tr
  obtain ⟨rd, hd, tr⟩ := Res.bind_inversion tr
  rw [ireg_of_eq hd]
  refine .tested (condition_plan rel ge m rs tr) (by simp) ?_
  intro t _ test
  exact ⟨Val.of_optbool (eval_testcond (cond_for_cond c) t),
    .last (by simp) (fun _ _ => rfl), Val.of_optbool_lessdef _ _ test⟩

private theorem same_choice (ob : Option Bool) (x : Val) (ty : Typ) :
    Val.lessdef (Val.select ob x x ty) x := by
  cases ob
  · exact .lessdef_undef _
  · simpa [Val.select] using Val.lessdef_normalize x ty

private theorem selected (ob : Option Bool) (x y : Val) (ty : Typ) (cc : Testcond) (t : Regset)
    (test : ∀ b, ob = some b → eval_testcond cc t = some b) :
    Val.lessdef (Val.select ob x y ty) (Asm.select cc t x y) := by
  cases ob with
  | none => exact .lessdef_undef _
  | some b =>
    rw [Asm.select, test b rfl]
    cases b <;> exact Val.lessdef_normalize _ _

def select_value (rs : Regset) (m : Mem) (c : Condition) (ty : Typ) (a b : Mreg) (args : List Mreg) :=
  Val.select (condition_value rs m c args) (rs (preg_of a)) (rs (preg_of b)) ty

theorem select_plan (rel : Relocation) (ge : Asm.Genv) (m : Mem) (rs : Regset)
    {c : Condition} {ty : Typ} {a b : Mreg} {args : List Mreg} {k ac : Code}
    {dst : Mreg} {reloc : Ident → Bool}
    (tr : transl_op reloc (.Osel c ty) (a :: b :: args) dst k = .ok ac) :
    ChoicePlan rel ge m (preg_of dst) (select_value rs m c ty a b args) k ac rs := by
  change (match preg_of dst with
    | .IR rd => Res.bind (ireg_of a) (fun r1 => Res.bind (ireg_of b) (fun r2 =>
        if r1 = r2 then .ok (Instruction.Pmov rd r1 :: k)
        else transl_cond c args (.Pcsel rd r1 r2 (cond_for_cond c) :: k)))
    | .FR rd => Res.bind (freg_of a) (fun r1 => Res.bind (freg_of b) (fun r2 =>
        if r1 = r2 then .ok (Instruction.Pfmov rd r1 :: k)
        else transl_cond c args (.Pfsel rd r1 r2 (cond_for_cond c) :: k)))
    | _ => Res.error (msg "Asmgen.Osel")) = .ok ac at tr
  unfold select_value
  cases hd : preg_of dst <;> simp only [hd] at tr <;> try contradiction
  case IR rd =>
    obtain ⟨r1, ha, tr⟩ := Res.bind_inversion tr
    obtain ⟨r2, hb, tr⟩ := Res.bind_inversion tr
    have ha' := ireg_of_eq ha
    have hb' := ireg_of_eq hb
    rw [ha', hb']
    split at tr
    next h =>
      subst r2
      cases tr
      exact .plain (.last (by simp) (fun _ _ => rfl)) (same_choice _ _ _)
    next =>
      refine .tested (condition_plan rel ge m rs tr) (by simp) ?_
      intro t kept test
      have read1 := kept a
      have read2 := kept b
      rw [ha'] at read1
      rw [hb'] at read2
      rw [← read1, ← read2]
      exact ⟨Asm.select (cond_for_cond c) t (t (.IR r1)) (t (.IR r2)),
        .last (by simp) (fun _ _ => rfl), selected _ _ _ _ _ _ test⟩
  case FR rd =>
    obtain ⟨r1, ha, tr⟩ := Res.bind_inversion tr
    obtain ⟨r2, hb, tr⟩ := Res.bind_inversion tr
    have ha' := freg_of_eq ha
    have hb' := freg_of_eq hb
    rw [ha', hb']
    split at tr
    next h =>
      subst r2
      cases tr
      exact .plain (.last (by simp) (fun _ _ => rfl)) (same_choice _ _ _)
    next =>
      refine .tested (condition_plan rel ge m rs tr) (by simp) ?_
      intro t kept test
      have read1 := kept a
      have read2 := kept b
      rw [ha'] at read1
      rw [hb'] at read2
      rw [← read1, ← read2]
      exact ⟨Asm.select (cond_for_cond c) t (t (.FR r1)) (t (.FR r2)),
        .last (by simp) (fun _ _ => rfl), selected _ _ _ _ _ _ test⟩

theorem select_refine {c : Condition} {ty : Typ} {a b : Mreg} {args : List Mreg}
    {ms : Mach.regset} {rs : Regset} {m tm : Mem}
    (agree : Agree ms rs) (ext : Mem.«extends» m tm) :
    Val.lessdef (Val.select (eval_condition c (Mach.reglist ms args) m) (ms a) (ms b) ty)
      (select_value rs tm c ty a b args) := by
  apply Val.select_lessdef _ _ _ _ _ _ _ _ (agree a) (agree b)
  cases h : eval_condition c (Mach.reglist ms args) m with
  | none => exact .inl rfl
  | some v => exact .inr (condition_refine c agree ext h).symm

end LCC.AArch64.Asmgen
