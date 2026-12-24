/- Producing comparison values and selections, including comparisons
   that return no Boolean and selections with equal alternatives. -/
import LCC.ARM.ConditionProof

namespace LCC.ARM.Asmgen

open Asm Asm.Preg Asm.Ireg Asm.ShiftOp Asm.Instruction

variable {cfg : Config} {syms : Symbols} {vp : ValidPtr} {ms : Mach.regset} {sp v : Val}
  {rs : Regset} {k tc : Code} {i : Asm.Instruction} {cond : Condition} {args : List Mreg}
  {dst a b : Mreg}

def Flags (cfg : Config) (syms : Symbols) (vp : ValidPtr) (rs : Regset)
    (k tc : Code) : Prop :=
  ∃ out, Straight cfg syms vp tc rs k out ∧
    ∀ t, t ≠ IR RA → if_preg t = true → out t = rs t

theorem Flags.integer {x y : Val}
    (e : exec_data cfg syms vp i rs = some (nextinstr (compare_int rs x y vp))) :
    Flags cfg syms vp rs k (i :: k) := by
  refine ⟨_, .one e rfl, ?_⟩
  intro t _ ht
  cases t <;> first | contradiction | rfl

theorem Flags.sum {x y : Val}
    (e : exec_data cfg syms vp i rs = some (nextinstr (addFlags rs x y))) :
    Flags cfg syms vp rs k (i :: k) := by
  refine ⟨_, .one e ?_, ?_⟩
  · cases x <;> cases y <;> rfl
  · intro t _ ht
    cases t <;> try contradiction
    all_goals unfold addFlags; split <;> rfl

theorem Flags.floating {x y : Val}
    (e : exec_data cfg syms vp i rs = some (nextinstr (compare_float rs x y))) :
    Flags cfg syms vp rs k (i :: k) := by
  refine ⟨_, .one e ?_, ?_⟩
  · cases x <;> cases y <;> rfl
  · intro t _ ht
    cases t <;> try contradiction
    all_goals unfold compare_float; split <;> rfl

theorem Flags.single {x y : Val}
    (e : exec_data cfg syms vp i rs = some (nextinstr (compare_float32 rs x y))) :
    Flags cfg syms vp rs k (i :: k) := by
  refine ⟨_, .one e ?_, ?_⟩
  · cases x <;> cases y <;> rfl
  · intro t _ ht
    cases t <;> try contradiction
    all_goals unfold compare_float32; split <;> rfl

theorem Flags.scratch {n : Int32} (h : ∀ mid, Flags cfg syms vp mid k tc) :
    Flags cfg syms vp rs k (loadimm cfg IR14 n tc) := by
  obtain ⟨mid,steps,_,keep⟩ := loadimm_correct cfg syms vp rs tc IR14 n
  obtain ⟨out,run,hold⟩ := h mid
  exact ⟨out,steps.trans run,fun t ne ok => (hold t ne ok).trans (keep t ne ok)⟩

theorem transl_cond_total (tr : transl_cond cfg cond args k = .ok tc) :
    Flags cfg syms vp rs k tc := by
  unfold transl_cond at tr
  split at tr <;> try contradiction
  all_goals obtain ⟨x,hx,h⟩ := Res.bind_inversion tr
  case h_5 | h_6 =>
    cases h
    split
    · exact .integer rfl
    split
    · exact .sum rfl
    · exact .scratch (fun _ => .integer rfl)
  case h_9 | h_10 | h_13 | h_14 =>
    cases h
    first | exact .floating rfl | exact .single rfl
  all_goals
    obtain ⟨y,hy,e⟩ := Res.bind_inversion h
    cases e
    first | exact .integer rfl | exact .floating rfl | exact .single rfl

theorem transl_cond_partial (ag : Agree ms sp rs) (tr : transl_cond cfg cond args k = .ok tc) :
    ∃ out, Straight cfg syms vp tc rs k out ∧
      (∀ t, t ≠ IR RA → if_preg t = true → out t = rs t) ∧
      (∀ b, eval_condition cond (Mach.reglist ms args) vp = some b →
        eval_testcond (cond_for_cond cond) out = some b) := by
  cases ev : eval_condition cond (Mach.reglist ms args) vp with
  | none =>
    obtain ⟨out,run,keep⟩ := transl_cond_total (rs := rs) (syms := syms) (vp := vp) tr
    exact ⟨out,run,keep,by simp⟩
  | some b =>
    obtain ⟨out,run,flags,keep⟩ := transl_cond_correct (syms := syms) ag tr ev
    exact ⟨out,run,keep,by intro b' e; cases e; exact flags⟩

theorem after_cond {mid : Regset} (run : Straight cfg syms vp tc rs (i :: k) mid)
    (keep : ∀ t, t ≠ IR RA → if_preg t = true → mid t = rs t)
    (endstep : RegWrites cfg syms vp mid k dst v (i :: k)) :
    RegWrites cfg syms vp rs k dst v tc := by
  obtain ⟨out,last,res,hold⟩ := endstep
  exact ⟨out,run.trans last,res,fun t ne nr ok => (hold t ne nr ok).trans (keep t nr ok)⟩

theorem cmp_correct (ag : Agree ms sp rs) (tr : transl_op cfg (.Ocmp cond) args dst k = .ok tc) :
    RegWrites cfg syms vp rs k dst
      (Val.of_optbool (eval_condition cond (Mach.reglist ms args) vp)) tc := by
  simp only [transl_op] at tr
  obtain ⟨d,hd,h⟩ := Res.bind_inversion tr
  obtain ⟨mid,run,keep,flags⟩ := transl_cond_partial (syms := syms) (vp := vp) ag h
  apply after_cond run keep
  apply RegWrites.integer (ireg_of_ok hd)
  · apply writes_plain; rfl
  · cases ev : eval_condition cond (Mach.reglist ms args) vp with
    | none => exact .inl rfl
    | some b =>
      rw [flags b ev]
      cases b <;> exact .inr rfl

theorem Lessdef.normalize {x y : Val} (ty : Typ) (h : Lessdef x y) :
    Lessdef (Val.normalize x ty) y := by
  obtain rfl|rfl := h
  · exact .inl rfl
  · cases x <;> cases ty <;> first | exact .inl rfl | exact .inr rfl

theorem select_same {x y u : Val} (ty : Typ) (test : Option Bool)
    (hx : Lessdef x u) (hy : Lessdef y u) : Lessdef (Val.select test x y ty) u := by
  match test with
  | none => exact .inl rfl
  | some true => exact hx.normalize ty
  | some false => exact hy.normalize ty

theorem select_ite {x y u w : Val} (ty : Typ) {test test' : Option Bool}
    (hx : Lessdef x u) (hy : Lessdef y w)
    (ht : ∀ b, test = some b → test' = some b) :
    Lessdef (Val.select test x y ty) (ite_val test' u w) := by
  cases test with
  | none => exact .inl rfl
  | some yes =>
    rw [ht _ rfl]
    cases yes
    · exact hy.normalize ty
    · exact hx.normalize ty

theorem sel_correct {ty : Typ} (ag : Agree ms sp rs)
    (tr : transl_op cfg (.Osel cond ty) (a :: b :: args) dst k = .ok tc) :
    RegWrites cfg syms vp rs k dst
      (Val.select (eval_condition cond (Mach.reglist ms args) vp) (ms a) (ms b) ty) tc := by
  simp only [transl_op] at tr
  split at tr <;> try contradiction
  next d hd =>
    obtain ⟨x,hx,h⟩ := Res.bind_inversion tr
    obtain ⟨y,hy,e⟩ := Res.bind_inversion h
    split at e
    next eq =>
      subst y
      cases e
      apply RegWrites.integer hd
      · apply writes_nf; rfl
      · exact select_same ty _ (ag.integer hx) (ag.integer hy)
    next =>
      obtain ⟨mid,run,keep,flags⟩ := transl_cond_partial (syms := syms) (vp := vp) ag e
      apply after_cond run keep
      apply RegWrites.integer hd
      · apply writes_plain; rfl
      · have nx := (preg_of_data a).2.2.1
        have ny := (preg_of_data b).2.2.1
        rw [ireg_of_ok hx] at nx
        rw [ireg_of_ok hy] at ny
        simp only [eval_shift_op,keep _ nx rfl,keep _ ny rfl]
        exact select_ite ty (ag.integer hx) (ag.integer hy) flags
  next d hd =>
    obtain ⟨x,hx,h⟩ := Res.bind_inversion tr
    obtain ⟨y,hy,e⟩ := Res.bind_inversion h
    split at e
    next eq =>
      subst y
      cases e
      exact .floating hd rfl (select_same ty _ (ag.floating hx) (ag.floating hy))
    next =>
      obtain ⟨mid,run,keep,flags⟩ := transl_cond_partial (syms := syms) (vp := vp) ag e
      apply after_cond run keep
      apply RegWrites.floating hd
      · rfl
      · rw [keep (FR x) (by simp) rfl,keep (FR y) (by simp) rfl]
        exact select_ite ty (ag.floating hx) (ag.floating hy) flags

end LCC.ARM.Asmgen
