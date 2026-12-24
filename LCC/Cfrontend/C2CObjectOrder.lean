/-
  Every evaluation order of an expression reaches the value and the cells
  given by the rules in C2CObjectExpr, up to the numbers of the blocks that
  the calls have created.
-/
import LCC.Cfrontend.C2CObjectMemory
import LCC.Cfrontend.C2CCallEffect

namespace LCC.Cfrontend.C2CProof.Objects
open Csem Ctypes Csyntax Cop
open Mem (valid_block)
open Calls (Redex)

/-- What the program provides: names have blocks and calls come back, in
    every memory that the rules allow. Blocks that `j` learns in a call are
    counted in its footprint. -/
structure Arena [ExternalCalls] (S : Site) (w : World) (ge : genv) (e : env)
    (r : Int32 × Trace) : Prop where
  env : S.env = ge.genv_cenv
  local_ : Local S
  still : Realizes.Still ge
  find : ∀ {id ty b}, S.find id ty b → ∃ b', w.map b = some (b', 0) ∧
    (PTree.get id e = some (b', ty) ∨
      PTree.get id e = none ∧ Genv.find_symbol ge.genv_genv id = some b')
  call : ∀ {j σ m b t vs v σ' X W R T b' vs'}, Realizes w j σ m → S.call b t vs σ v σ' X W R T →
    j b = some (b', 0) → Val.inject_list j vs vs' →
    ∃ fd, Genv.find_funct ge.genv_genv (.Vptr b' POfs.zero) = some fd ∧ type_of_fundef fd = t ∧
      ((∀ b, W b S.mark → j b = none) → ∀ k O, call_cont k = k →
        (∀ j' v' m', inject_incr j j' → (∀ b x, j b = none → j' b = some x → W b S.mark) →
          Val.inject j' v v' → Realizes w j' σ' m' → Runs ge r (O ++ T) (.Returnstate v' k m')) →
        Runs ge r O (.Callstate fd vs' k m))

/-- The blocks that are still to be created have no number yet. -/
def Room (S : Site) (j : Val.Meminj) (W : Foot) : Prop :=
  ∀ b, W b S.mark → j b = none

variable [ExternalCalls] {S : Site} {w : World} {ge : genv} {e : env} {r : Int32 × Trace}
  {j : Val.Meminj} {σ σ' : Cells} {m : Mem} {X W : Foot} {R : Slots} {T O : Trace}

def Done : kind → expr → Prop
  | .RV, a => ∃ v ty, a = .Eval v ty
  | .LV, a => ∃ b o f ty, a = .Eloc b o f ty

private theorem under {K₀ K : kind} {a : expr} {C : expr → expr} (hc : context K K₀ C)
    (h : Done K a ∨ ∃ K' D a', context K' K D ∧ a = D a' ∧ Redex ge e m K' a')
    (top : Done K a → ∃ K' D a', context K' K₀ D ∧ C a = D a' ∧ Redex ge e m K' a') :
    ∃ K' D a', context K' K₀ D ∧ C a = D a' ∧ Redex ge e m K' a' := by
  rcases h with h | ⟨K', D, a', hD, rfl, hr⟩
  · exact top h
  · exact ⟨K', fun x => C (D x), a', Cstrategy.context_compose _ _ _ hc _ D hD, rfl, hr⟩

mutual
/-- An expression with a value is a value or has a redex somewhere. -/
theorem Den.reducible (A : Arena S w ge e r) {σ σ' : Cells} {K : Mode} {a : expr} {v : Val}
    {X W : Foot} {R : Slots} {T : Trace} (h : Den S j σ K a v σ' X W R T) (hm : Realizes w j σ m) :
    Done K.kind a ∨ ∃ K' C a', context K' K.kind C ∧ a = C a' ∧ Redex ge e m K' a' := by
  have here : ∀ {K a}, Redex ge e m K a →
      ∃ K' C a', context K' K C ∧ a = C a' ∧ Redex ge e m K' a' :=
    fun hr => ⟨_, _, _, .ctx_top _, rfl, hr⟩
  match h with
  | .value _ => exact .inl ⟨_, _, rfl⟩
  | .loc _ => exact .inl ⟨_, _, _, _, rfl⟩
  | .name hf =>
    obtain ⟨b', _, h | ⟨h, h'⟩⟩ := A.find hf
    · exact .inr (here (.left (.red_var_local _ _ _ _ h)))
    · exact .inr (here (.left (.red_var_global _ _ _ _ h h')))
  | .sizeof => exact .inr (here (.right (.red_sizeof _ _ _)))
  | .alignof => exact .inr (here (.right (.red_alignof _ _ _)))
  | .deref ha =>
    refine .inr (under (.ctx_deref _ _ _ (.ctx_top _)) (ha.reducible A hm) ?_)
    rintro ⟨v, ty, rfl⟩
    cases ha with
    | value hv =>
      obtain ⟨b', rfl, _⟩ := hm.pointer hv
      exact here (.left (.red_deref _ _ _ _ _))
  | .struct ha h₁ h₂ h₃ =>
    refine .inr (under (.ctx_field _ _ _ _ (.ctx_top _)) (ha.reducible A hm) ?_)
    rintro ⟨v, ty, rfl⟩
    cases ha with
    | value hv =>
      obtain ⟨b', rfl, _⟩ := hm.pointer hv
      cases h₁
      rw [A.env] at h₂ h₃
      exact here (.left (.red_field_struct _ _ _ _ _ _ _ _ _ _ h₂ h₃))
  | .union ha h₁ h₂ h₃ =>
    refine .inr (under (.ctx_field _ _ _ _ (.ctx_top _)) (ha.reducible A hm) ?_)
    rintro ⟨v, ty, rfl⟩
    cases ha with
    | value hv =>
      obtain ⟨b', rfl, _⟩ := hm.pointer hv
      cases h₁
      rw [A.env] at h₂ h₃
      exact here (.left (.red_field_union _ _ _ _ _ _ _ _ _ _ h₂ h₃))
  | .fetch ha ht hf =>
    refine .inr (under (.ctx_rvalof _ _ _ (.ctx_top _)) (ha.reducible A hm) ?_)
    rintro ⟨b', o', f', ty', rfl⟩
    cases ht
    cases ha with
    | loc hj =>
      obtain ⟨u, hd, _⟩ := hm.fetch A.still hf hj
      exact here (.right (.red_rvalof _ _ _ _ _ _ _ hd))
  | .addrof ha =>
    refine .inr (under (.ctx_addrof _ _ _ (.ctx_top _)) (ha.reducible A hm) ?_)
    rintro ⟨b', o', f', ty', rfl⟩
    cases ha with
    | loc => exact here (.right (.red_addrof _ _ _ _ _))
  | .unop ha hs =>
    refine .inr (under (.ctx_unop _ _ _ _ (.ctx_top _)) (ha.reducible A hm) ?_)
    rintro ⟨v, ty, rfl⟩
    cases ha with
    | value hv =>
      obtain ⟨u, hu, _⟩ := hs (hm.knows _) hv
      exact here (.right (.red_unop _ _ _ _ _ _ hu))
  | .cast ha hs =>
    refine .inr (under (.ctx_cast _ _ _ (.ctx_top _)) (ha.reducible A hm) ?_)
    rintro ⟨v, ty, rfl⟩
    cases ha with
    | value hv =>
      obtain ⟨u, hu, _⟩ := hs (hm.knows _) hv
      exact here (.right (.red_cast _ _ _ _ _ hu))
  | .paren ha hs =>
    refine .inr (under (.ctx_paren _ _ _ _ (.ctx_top _)) (ha.reducible A hm) ?_)
    rintro ⟨v, ty, rfl⟩
    cases ha with
    | value hv =>
      obtain ⟨u, hu, _⟩ := hs (hm.knows _) hv
      exact here (.right (.red_paren _ _ _ _ _ _ hu))
  | .binop ha hb _ hj hs =>
    refine .inr (under (.ctx_binop_left _ _ _ _ _ (.ctx_top _)) (ha.reducible A hm) ?_)
    rintro ⟨v, ty, rfl⟩
    refine under (.ctx_binop_right _ _ _ _ _ (.ctx_top _)) (hb.reducible A hm) ?_
    rintro ⟨v', ty', rfl⟩
    cases ha with
    | value hv =>
      cases hb with
      | value hv' =>
        cases hj.eq.trans (merge_no _ _)
        obtain ⟨u, hu, _⟩ := hs (hm.knows _) hv hv'
        rw [A.env] at hu
        exact here (.right (.red_binop _ _ _ _ _ _ _ _ hu))
  | .andTrue ha hs _ _ _ =>
    refine .inr (under (.ctx_seqand _ _ _ _ (.ctx_top _)) (ha.reducible A hm) ?_)
    rintro ⟨v, ty, rfl⟩
    cases ha with
    | value hv =>
      exact here (.right (.red_seqand_true _ _ _ _ _ (hs (hm.knows _) hv)))
  | .andFalse ha hs =>
    refine .inr (under (.ctx_seqand _ _ _ _ (.ctx_top _)) (ha.reducible A hm) ?_)
    rintro ⟨v, ty, rfl⟩
    cases ha with
    | value hv =>
      exact here (.right (.red_seqand_false _ _ _ _ _ (hs (hm.knows _) hv)))
  | .orTrue ha hs =>
    refine .inr (under (.ctx_seqor _ _ _ _ (.ctx_top _)) (ha.reducible A hm) ?_)
    rintro ⟨v, ty, rfl⟩
    cases ha with
    | value hv =>
      exact here (.right (.red_seqor_true _ _ _ _ _ (hs (hm.knows _) hv)))
  | .orFalse ha hs _ _ _ =>
    refine .inr (under (.ctx_seqor _ _ _ _ (.ctx_top _)) (ha.reducible A hm) ?_)
    rintro ⟨v, ty, rfl⟩
    cases ha with
    | value hv =>
      exact here (.right (.red_seqor_false _ _ _ _ _ (hs (hm.knows _) hv)))
  | .cond ha hs _ _ _ =>
    refine .inr (under (.ctx_condition _ _ _ _ _ (.ctx_top _)) (ha.reducible A hm) ?_)
    rintro ⟨v, ty, rfl⟩
    cases ha with
    | value hv =>
      exact here (.right (.red_condition _ _ _ _ _ _ _ (hs (hm.knows _) hv)))
  | .comma ha hty _ _ =>
    refine .inr (under (.ctx_comma _ _ _ _ (.ctx_top _)) (ha.reducible A hm) ?_)
    rintro ⟨v, ty, rfl⟩
    exact here (.right (.red_comma _ _ _ _ _ hty))
  | .assign ha hty hb hap hk hs hw =>
    refine .inr (under (.ctx_assign_left _ _ _ _ (.ctx_top _)) (ha.reducible A hm) ?_)
    rintro ⟨b', o', f', ty', rfl⟩
    refine under (.ctx_assign_right _ _ _ _ (.ctx_top _)) (hb.reducible A hm) ?_
    rintro ⟨v', ty'', rfl⟩
    cases hty
    cases ha with
    | loc hj =>
      cases hb with
      | value hv =>
        cases hk.eq.trans (merge_no _ _)
        rw [A.env] at hw
        obtain ⟨u, hu, hi⟩ := hs (hm.knows _) hv
        obtain ⟨m', _, ha, _⟩ := hm.store A.still hw hj hi
        exact here (.right (.red_assign _ _ _ _ _ _ _ _ _ _ _ hu ha))
  | .update ha hty hb _ hk hf _ _ _ =>
    refine .inr (under (.ctx_assignop_left _ _ _ _ _ _ (.ctx_top _)) (ha.reducible A hm) ?_)
    rintro ⟨b', o', f', ty', rfl⟩
    refine under (.ctx_assignop_right _ _ _ _ _ _ (.ctx_top _)) (hb.reducible A hm) ?_
    rintro ⟨v', ty'', rfl⟩
    cases hty
    cases ha with
    | loc hj =>
      cases hb with
      | value hv =>
        cases hk.eq.trans (merge_no _ _)
        obtain ⟨u, hd, _⟩ := hm.fetch A.still hf hj
        exact here (.right (.red_assignop _ _ _ _ _ _ _ _ _ _ _ hd))
  | .step ha hty hf _ _ _ =>
    refine .inr (under (.ctx_postincr _ _ _ _ (.ctx_top _)) (ha.reducible A hm) ?_)
    rintro ⟨b', o', f', ty', rfl⟩
    cases hty
    cases ha with
    | loc hj =>
      obtain ⟨u, hd, _⟩ := hm.fetch A.still hf hj
      exact here (.right (.red_postincr _ _ _ _ _ _ _ _ _ hd rfl))
  | .call ha hc hs _ hk hd _ =>
    refine .inr (under (.ctx_call_left _ _ _ _ (.ctx_top _)) (ha.reducible A hm) ?_)
    rintro ⟨v, ty, rfl⟩
    cases ha with
    | value hv =>
      rcases hs.reducible A hm with ⟨vs', hargs, hvs, he⟩ | ⟨K', C, a', hC, rfl, hr⟩
      · obtain ⟨b', rfl, hj⟩ := hm.pointer hv
        cases he
        cases hk.eq'.trans (merge_no _ _)
        obtain ⟨fd, hf, ht, _⟩ := A.call hm hd hj hvs
        exact here (.call (.red_call _ _ _ _ _ _ _ _ _ _ hf hargs ht hc))
      · exact ⟨K', _, a', .ctx_call_right _ _ _ _ hC, rfl, hr⟩

theorem DenArgs.reducible (A : Arena S w ge e r) {σ σ' : Cells} {el : exprlist}
    {ts : List Ctypes.type} {vs : List Val} {X W : Foot} {R : Slots} {T : Trace}
    (h : DenArgs S j σ el ts vs σ' X W R T) (hm : Realizes w j σ m) :
    (∃ vs', cast_arguments m el ts vs' ∧ Val.inject_list j vs vs' ∧ σ' = σ) ∨
      ∃ K' C a', contextlist K' C ∧ el = C a' ∧ Redex ge e m K' a' := by
  match h with
  | .nil => exact .inl ⟨[], .cast_args_nil, .inject_list_nil, rfl⟩
  | .cons ha hc hs _ hj =>
    rcases ha.reducible A hm with ⟨v, ty, rfl⟩ | ⟨K', C, a', hC, rfl, hr⟩
    · rcases hs.reducible A hm with ⟨vs', ht, hvs, rfl⟩ | ⟨K', C, a', hC, rfl, hr⟩
      · cases ha with
        | value hv =>
          cases hj.eq'.trans (merge_no _ _)
          obtain ⟨u, hu, hi⟩ := hc (hm.knows _) hv
          exact .inl ⟨u :: vs', .cast_args_cons _ _ _ _ _ _ _ hu ht, .inject_list_cons hi hvs,
            rfl⟩
      · exact .inr ⟨K', _, a', .ctx_list_tail _ _ _ hC, rfl, hr⟩
    · exact .inr ⟨K', _, a', .ctx_list_head _ _ _ hC, rfl, hr⟩
end

/-- No hole of an expression with a value is stuck. -/
theorem Den.safe (A : Arena S w ge e r) {K : Mode} {a : expr} {v : Val}
    (h : Den S j σ K a v σ' X W R T) (hm : Realizes w j σ m) : imm_safe ge e K.kind a m := by
  rcases h.reducible A hm with hd | ⟨K', C, a', hC, rfl, hr⟩
  · cases K with
    | LV => obtain ⟨b, o, f, ty, rfl⟩ := hd; constructor
    | RV => obtain ⟨v, ty, rfl⟩ := hd; constructor
  · exact hr.safe hC

omit [ExternalCalls] in
/-- Cells that differ only in touched bytes are equal in a slot that is at most updated. -/
theorem On.clean {σ σ₁ : Cells} {X : Foot} {R : Slots} (h : ∀ b o, ¬ X b o → σ₁ b o = σ b o) :
    ∀ r, Clean X R r → ∃ d, On r σ₁ (bump r d σ) :=
  fun r hc => ⟨0, by rw [bump_zero]; exact fun b o hb => h b o (hc.1 b o hb)⟩

omit [ExternalCalls] in
/-- Two values meet in the cells of the second. -/
theorem Joins.still (σ σ₂ : Cells) (Q : Slots) : Joins σ σ σ₂ σ₂ no idle Q :=
  ⟨fun b o _ => by rw [merge_no], fun _ h => h.elim⟩

omit [ExternalCalls] in
theorem Rest.still {K : Mode} {a a' : expr} {v : Val} {X₁ W₁ : Foot} {R₁ : Slots}
    (h : Den S j σ K a' v σ' X₁ W₁ R₁ T) (hx : ∀ b o, X₁ b o → X b o) (hw : ∀ b o, W₁ b o → W b o)
    (hq : ∀ r, R₁ r → R r) (ht : typeof a' = typeof a) (hr : rank a' < rank a) :
    Rest S j K a a' v σ σ σ' X W X₁ W₁ no R R₁ T T [] :=
  ⟨⟨fun _ _ _ => rfl, hx, hw, fun _ _ h => h.elim, hq, On.clean (X := X) fun _ _ _ => rfl⟩, h, ht, hr, rfl⟩

theorem Den.lred (A : Arena S w ge e r) {f : bitfield} {a a' : expr} {v : Val} {m' : Mem}
    (h : Den S j σ (.LV f) a v σ' X W R T) (hm : Realizes w j σ m) (hr : lred ge e a m a' m') :
    m' = m ∧ ∃ X₁ W₁ R₁, Rest S j (.LV f) a a' v σ σ σ' X W X₁ W₁ no R R₁ T T [] := by
  have nil : ∀ {X : Foot} b o, no b o → X b o := fun _ _ h => h.elim
  have nir : ∀ {R : Slots} r, idle r → R r := fun _ h => h.elim
  cases h with
  | loc => cases hr
  | name hf =>
    obtain ⟨b', hw, h⟩ := A.find hf
    have hj := hm.incr _ _ _ hw
    cases hr with
    | red_var_local _ _ _ _ hi =>
      rcases h with h | ⟨h, _⟩ <;> cases h.symm.trans hi
      exact ⟨rfl, _, _, _, .still (.loc hj) nil nil nir rfl (by simp [rank])⟩
    | red_var_global _ _ _ _ hn hs =>
      rcases h with h | ⟨_, h⟩
      · cases h.symm.trans hn
      · cases h.symm.trans hs
        exact ⟨rfl, _, _, _, .still (.loc hj) nil nil nir rfl (by simp [rank])⟩
  | deref ha =>
    cases hr with
    | red_deref =>
      cases ha with
      | value hv =>
        obtain ⟨b', he, hj⟩ := hm.pointer hv
        cases he
        exact ⟨rfl, _, _, _, .still (.loc hj) nil nil nir rfl (by simp [rank])⟩
  | struct ha h₁ h₂ h₃ =>
    rw [A.env] at h₂ h₃
    cases hr with
    | red_field_struct _ _ _ _ _ _ _ _ _ _ k₂ k₃ =>
      cases ha with
      | value hv =>
        obtain ⟨b', he, hj⟩ := hm.pointer hv
        cases he; cases h₁
        cases h₂.symm.trans k₂
        cases h₃.symm.trans k₃
        exact ⟨rfl, _, _, _, .still (.loc hj) nil nil nir rfl (by simp [rank])⟩
    | red_field_union => cases h₁
  | union ha h₁ h₂ h₃ =>
    rw [A.env] at h₂ h₃
    cases hr with
    | red_field_union _ _ _ _ _ _ _ _ _ _ k₂ k₃ =>
      cases ha with
      | value hv =>
        obtain ⟨b', he, hj⟩ := hm.pointer hv
        cases he; cases h₁
        cases h₂.symm.trans k₂
        cases h₃.symm.trans k₃
        exact ⟨rfl, _, _, _, .still (.loc hj) nil nil nir rfl (by simp [rank])⟩
    | red_field_struct => cases h₁

/-- Head reductions are silent and respect the value and the final cells
    given by the rules. An assignment moves to other cells. -/
theorem Den.rred (A : Arena S w ge e r) {a a' : expr} {v : Val} {t : Trace} {m' : Mem}
    (h : Den S j σ .RV a v σ' X W R T) (hm : Realizes w j σ m) (hr : rred ge a m t a' m') :
    t = E0 ∧ ∃ σ₁ X₁ W₁ R₁, Realizes w j σ₁ m' ∧
      Rest S j .RV a a' v σ σ₁ σ' X W X₁ W₁ no R R₁ T T [] := by
  have nil : ∀ {X : Foot} b o, no b o → X b o := fun _ _ h => h.elim
  have nir : ∀ {R : Slots} r, idle r → R r := fun _ h => h.elim
  have inq : ∀ {R Q : Slots} r, Q r → also R Q r := fun _ h => .inr h
  have ap : Apart no no idle no no idle [] [] := ⟨nofun, nofun, fun _ _ h => h.elim, .inl rfl⟩
  have inr : ∀ {X Y : Foot} b o, Y b o → join X Y b o := fun _ _ h => .inr h
  cases hr with
  | red_rvalof b ofs bf ty _ _ w hd =>
    cases h with
    | fetch hl _ hf =>
      cases hl with
      | loc hj =>
        obtain ⟨u, _, hi, hu⟩ := hm.fetch A.still hf hj
        obtain ⟨rfl, rfl⟩ := hu _ _ hd
        exact ⟨rfl, σ, _, _, _, hm, .still (.value hi) nil nil nir rfl (by simp [rank])⟩
  | red_addrof =>
    cases h with
    | addrof hl =>
      cases hl with
      | loc hj =>
        exact ⟨rfl, σ, _, _, _, hm, .still (.value (Realizes.ptr hj _)) nil nil nir rfl (by simp [rank])⟩
  | red_unop _ _ _ _ _ _ hs' =>
    cases h with
    | unop ha hs =>
      cases ha with
      | value hv =>
        obtain ⟨u, hu, hi⟩ := hs (hm.knows _) hv
        cases hu.symm.trans hs'
        exact ⟨rfl, σ, _, _, _, hm, .still (.value hi) nil nil nir rfl (by simp [rank])⟩
  | red_binop _ _ _ _ _ _ _ _ hs' =>
    cases h with
    | binop ha hb _ hj hs =>
      cases ha with
      | value hv =>
        cases hb with
        | value hv' =>
          cases hj.eq.trans (merge_no _ _)
          rw [A.env] at hs
          obtain ⟨u, hu, hi⟩ := hs (hm.knows _) hv hv'
          cases hu.symm.trans hs'
          exact ⟨rfl, σ, _, _, _, hm, .still (.value hi) nil nil nir rfl (by simp [rank])⟩
  | red_cast _ _ _ _ _ hs' =>
    cases h with
    | cast ha hs =>
      cases ha with
      | value hv =>
        obtain ⟨u, hu, hi⟩ := hs (hm.knows _) hv
        cases hu.symm.trans hs'
        exact ⟨rfl, σ, _, _, _, hm, .still (.value hi) nil nil nir rfl (by simp [rank])⟩
  | red_paren _ _ _ _ _ _ hs' =>
    cases h with
    | paren ha hs =>
      cases ha with
      | value hv =>
        obtain ⟨u, hu, hi⟩ := hs (hm.knows _) hv
        cases hu.symm.trans hs'
        exact ⟨rfl, σ, _, _, _, hm, .still (.value hi) nil nil nir rfl (by simp [rank])⟩
  | red_seqand_true _ _ _ _ _ hs' =>
    cases h with
    | andTrue ha _ hb _ hs =>
      cases ha
      exact ⟨rfl, σ, _, _, _, hm, .still (.paren hb hs) (fun _ _ => Or.imp_left .inr) inr inq rfl (by simp [rank])⟩
    | andFalse ha hs =>
      cases ha with
      | value hv => cases (hs (hm.knows _) hv).symm.trans hs'
  | red_seqand_false _ _ _ _ _ hs' =>
    cases h with
    | andTrue ha hs =>
      cases ha with
      | value hv => cases (hs (hm.knows _) hv).symm.trans hs'
    | andFalse ha hs =>
      cases ha
      exact ⟨rfl, σ, _, _, _, hm, .still (.value (.inject_int _)) nil nil nir rfl (by simp [rank])⟩
  | red_seqor_true _ _ _ _ _ hs' =>
    cases h with
    | orFalse ha hs =>
      cases ha with
      | value hv => cases (hs (hm.knows _) hv).symm.trans hs'
    | orTrue ha hs =>
      cases ha
      exact ⟨rfl, σ, _, _, _, hm, .still (.value (.inject_int _)) nil nil nir rfl (by simp [rank])⟩
  | red_seqor_false _ _ _ _ _ hs' =>
    cases h with
    | orFalse ha _ hb _ hs =>
      cases ha
      exact ⟨rfl, σ, _, _, _, hm, .still (.paren hb hs) (fun _ _ => Or.imp_left .inr) inr inq rfl (by simp [rank])⟩
    | orTrue ha hs =>
      cases ha with
      | value hv => cases (hs (hm.knows _) hv).symm.trans hs'
  | red_condition _ _ _ _ _ b _ hs' =>
    cases h with
    | cond ha hv hb _ hs =>
      cases ha with
      | value hi =>
        cases (hv (hm.knows _) hi).symm.trans hs'
        refine ⟨rfl, σ, _, _, _, hm, .still (.paren hb hs) (fun _ _ => Or.imp_left .inr) inr inq rfl ?_⟩
        cases b <;> simp only [rank, if_true, if_false, Bool.false_eq_true] <;> omega
  | red_comma _ _ _ _ _ hty =>
    cases h with
    | comma ha _ hb =>
      cases ha
      exact ⟨rfl, σ, _, _, _, hm, .still hb inr inr inq hty (by simp only [rank]; omega)⟩
  | red_sizeof =>
    cases h
    rw [A.env]
    exact ⟨rfl, σ, _, _, _, hm, .still (.value (.inject_long _)) nil nil nir rfl (by simp [rank])⟩
  | red_alignof =>
    cases h
    rw [A.env]
    exact ⟨rfl, σ, _, _, _, hm, .still (.value (.inject_long _)) nil nil nir rfl (by simp [rank])⟩
  | red_assign b ofs ty bf v₂ ty₂ _ w _ _ w' hs' hstore =>
    cases h with
    | assign hl hty ha _ hk hs hst =>
      cases hl with
      | loc hj =>
        cases ha with
        | value hv =>
          cases hk.eq.trans (merge_no _ _)
          have hf := hst.frame
          have hsub := hst.sub
          rw [A.env] at hst
          obtain ⟨u, hu, hi⟩ := hs (hm.knows _) hv
          cases hu.symm.trans hs'
          obtain ⟨m₁, x', _, hx, hm₁, huniq⟩ := hm.store A.still hst hj hi
          obtain ⟨rfl, rfl, rfl⟩ := huniq _ _ _ hstore
          exact ⟨rfl, _, _, _, _, hm₁, ⟨fun b o hn => hf b o fun h => hn (.inr h), nil, nil,
            fun _ _ h => h.elim, nir,
            On.clean fun b o hn => hf b o fun h => hn (.inl (.inr (hsub b o h)))⟩,
            .value hx, rfl, by simp [rank], rfl⟩
  | red_assignop op b ofs ty bf v₂ ty₂ res _ _ old hd =>
    cases h with
    | update hl hty ha _ hk hf hs hs' hst =>
      cases hl with
      | loc hj =>
        cases ha with
        | value hv =>
          cases hk.eq.trans (merge_no _ _)
          obtain ⟨u, _, hi, hu⟩ := hm.fetch A.still hf hj
          obtain ⟨rfl, rfl⟩ := hu _ _ hd
          refine ⟨rfl, σ, _, _, _, hm, .still (.assign (.loc hj) rfl
            (.binop (.value hi) (.value hv) ap (Joins.still _ _ _) hs)
            ⟨nofun, nofun, fun _ _ h => h.elim, .inl rfl⟩ (Joins.still _ _ _) hs' hst) ?_ ?_
            (by rintro r (h | h | h) <;> exact h.elim) rfl (by simp [rank])⟩
          · rintro b o (((h | (h | h) | h) | h) | h)
            · exact h.elim
            · exact h.elim
            · exact h.elim
            · exact .inr h
            · exact .inl (.inr (.inr h))
            · exact .inr h
          · rintro b o ((h | h | h) | h)
            · exact h.elim
            · exact h.elim
            · exact h.elim
            · exact .inr h
  | red_postincr d b ofs ty bf _ _ old op hd hop =>
    cases h with
    | step hl hty hf hs hs' hst =>
      cases hl with
      | loc hj =>
        obtain ⟨u, _, hi, hu⟩ := hm.fetch A.still hf hj
        obtain ⟨rfl, rfl⟩ := hu _ _ hd
        subst hop
        refine ⟨rfl, σ, _, _, _, hm, .still (.comma (.assign (.loc hj) rfl
            (.binop (.value hi) (.value (.inject_int _)) ap (Joins.still _ _ _) hs)
            ⟨nofun, nofun, fun _ _ h => h.elim, .inl rfl⟩ (Joins.still _ _ _) hs' hst) rfl (.value hi)
            (fun _ _ h => h.elim))
            ?_ ?_ (by rintro r ((h | h | h) | h) <;> exact h.elim) rfl (by simp [rank])⟩
        · rintro b o ((((h | (h | h) | h) | h) | h) | h)
          · exact h.elim
          · exact h.elim
          · exact h.elim
          · exact .inr h
          · exact .inl (.inr (.inr h))
          · exact .inr h
          · exact h.elim
        · rintro b o (((h | h | h) | h) | h)
          · exact h.elim
          · exact h.elim
          · exact h.elim
          · exact .inr h
          · exact h.elim
  | _ => cases h

omit [ExternalCalls] in
theorem DenArgs.cast_eq {el : exprlist} {ts : List Ctypes.type}
    {vs ws : List Val} (h : DenArgs S j σ el ts vs σ' X W R T) (hm : Realizes w j σ m)
    (hc : cast_arguments m el ts ws) : Val.inject_list j vs ws ∧ σ' = σ ∧ T = [] := by
  induction hc generalizing vs σ' X W R T with
  | cast_args_nil => cases h; exact ⟨.inject_list_nil, rfl, rfl⟩
  | cast_args_cons _ _ _ _ _ _ _ hw _ ih =>
    cases h with
    | cons ha hs hr _ hj =>
      cases ha with
      | value hv =>
        obtain ⟨hl, rfl, rfl⟩ := ih hr
        cases hj.eq'.trans (merge_no _ _)
        obtain ⟨u, hu, hi⟩ := hs (hm.knows _) hv
        cases hu.symm.trans hw
        exact ⟨.inject_list_cons hi hl, rfl, rfl⟩

/-- A call redex enters the function of the rules with their arguments, in
    the cells that all arguments together have produced. It returns with
    the cells of the rules, whatever the numbers of its blocks. -/
theorem Den.callred (A : Arena S w ge e r) {a : expr} {v : Val} {fd : fundef} {vs : List Val}
    {ty : Ctypes.type} (h : Den S j σ .RV a v σ' X W R T) (hm : Realizes w j σ m)
    (hroom : Room S j W) (hr : callred ge a m fd vs ty) :
    typeof a = ty ∧ 0 < rank a ∧ ∃ U : Foot, (∀ b o, U b o → W b o) ∧
      ∀ k O, call_cont k = k →
        (∀ j' v' m', inject_incr j j' → (∀ b x, j b = none → j' b = some x → U b S.mark) →
          Val.inject j' v v' → Realizes w j' σ' m' → Runs ge r (O ++ T) (.Returnstate v' k m')) →
        Runs ge r O (.Callstate fd vs k m) := by
  cases hr with
  | red_call _ _ _ _ _ _ _ _ _ _ hf hargs ht hc =>
    cases h with
    | call ha hc' hs _ hk hR _ =>
      cases ha with
      | value hv =>
        obtain ⟨b', rfl, hj⟩ := hm.pointer hv
        cases hc'.symm.trans hc
        obtain ⟨hl, rfl, rfl⟩ := hs.cast_eq hm hargs
        cases hk.eq'.trans (merge_no _ _)
        obtain ⟨fd', hf', _, next⟩ := A.call hm hR hj hl
        cases hf'.symm.trans hf
        exact ⟨rfl, by simp [rank], _, fun _ _ h => .inr h,
          next fun b h => hroom b (.inr h)⟩

variable {f : function} {k : cont}

/-- What is left after a step that has emitted `t`: an expression with the
    same value and the same final cells, and fewer reductions to perform. -/
def After (S : Site) (w : World) (j : Val.Meminj) (W : Foot) (T : Trace) (a : expr) (v : Val) (σ' : Cells)
    (z : expr) (j' : Val.Meminj) (m' : Mem) (t : Trace) : Prop :=
  (∀ b x, j b = none → j' b = some x → W b S.mark) ∧
  ∃ σ₁ X₁ W₁ R₁ T₁, (∀ b o, W₁ b o → W b o) ∧ Realizes w j' σ₁ m' ∧ Room S j' W₁ ∧
    Den S j' σ₁ .RV z v σ' X₁ W₁ R₁ T₁ ∧ typeof z = typeof a ∧ rank z < rank a ∧ T = t ++ T₁

/-- One step of an expression that has a value. Either a reduction inside
    this activation, or entry to a call whose return fills the hole. -/
theorem Den.estep (A : Arena S w ge e r) {a : expr} {v : Val} {t : Trace} {s : state}
    (h : Den S j σ .RV a v σ' X W R T) (hm : Realizes w j σ m) (hroom : Room S j W)
    (hs : estep ge (.ExprState f a k e m) t s) :
    t = E0 ∧ ((∃ z m', s = .ExprState f z k e m' ∧ After S w j W T a v σ' z j m' []) ∨
      ∃ fd vs C ty u, s = .Callstate fd vs (.Kcall f e C ty k) m ∧
        ∀ O, (∀ j' v' m', inject_incr j j' → After S w j W T a v σ' (C (.Eval v' ty)) j' m' u →
          Runs ge r (O ++ u) (.Returnstate v' (.Kcall f e C ty k) m')) → Runs ge r O s) := by
  cases hs with
  | step_lred C _ x _ _ _ y m' hr hc =>
    obtain ⟨M, _, τ, Y, V, P, E, hM, _, hb, rep⟩ := Den.context A.local_ hc x .RV rfl σ v _ _ _ _ _ h
    cases M <;> cases hM
    obtain ⟨rfl, _, _, _, q⟩ := hb.lred A hm hr
    obtain ⟨X₁, W₁, R₁, T₁, q'⟩ := rep _ _ _ _ _ _ _ _ _ (fun _ _ _ h => h) q
    exact ⟨rfl, .inl ⟨C y, _, rfl, fun b x h k => by rw [h] at k; contradiction, σ, _, _, _, _, q'.writes, hm,
      fun b h => hroom b (q'.writes b _ h),
      q'.den, q'.type, q'.less, q'.trace⟩⟩
  | step_rred C _ x _ _ _ _ y m' hr hc =>
    obtain ⟨M, _, τ, Y, V, P, E, hM, _, hw, rep⟩ := Den.context A.local_ hc x .RV rfl σ v _ _ _ _ _ h
    cases M <;> cases hM
    obtain ⟨rfl, σ₁, Y₁, V₁, P₁, hm', q⟩ := hw.rred A hm hr
    obtain ⟨X₁, W₁, R₁, T₁, q'⟩ := rep _ _ _ _ _ _ _ _ _ (fun _ _ _ h => h) q
    exact ⟨rfl, .inl ⟨C y, _, rfl, fun b x h k => by rw [h] at k; contradiction, σ₁, _, _, _, _, q'.writes, hm',
      fun b h => hroom b (q'.writes b _ h),
      q'.den, q'.type, q'.less, q'.trace⟩⟩
  | step_call C _ x _ _ _ fd vs ty hr hc =>
    obtain ⟨M, u, τ, Y, V, P, E, hM, hV, hw, rep⟩ := Den.context A.local_ hc x .RV rfl σ v _ _ _ _ _ h
    cases M <;> cases hM
    obtain ⟨ht, hpos, U, hU, next⟩ := hw.callred A hm (fun b h => hroom b (hV b _ h)) hr
    refine ⟨rfl, .inr ⟨fd, vs, C, ty, E, rfl, fun O H => next _ O rfl fun j' v' m' hj hnew hv hm' => ?_⟩⟩
    refine H j' v' m' hj ?_
    obtain ⟨X₁, W₁, R₁, T₁, q⟩ := rep j' (.Eval v' ty) τ no no
      (fun b o => o = S.mark ∧ U b o) idle [] E hj
      ⟨⟨(hw.facts A.local_).frame, fun _ _ h => h.elim, fun _ _ h => h.elim,
        fun b o h => ⟨h.1, hU b o h.2, fun h => h.elim⟩, fun _ h => h.elim,
        (hw.facts A.local_).move⟩, .value hv, ht.symm,
        by simpa [rank] using hpos, (List.append_nil _).symm⟩
    refine ⟨fun b x h k => hV b _ (hU b _ (hnew b x h k)), τ, X₁, W₁, R₁, T₁, q.writes, hm', fun b hb => ?_,
      q.den, q.type, q.less, q.trace⟩
    have h₀ := hroom b (q.writes b _ hb)
    cases hj' : j' b with
    | none => rfl
    | some x =>
      exact absurd hb (q.gone b _ ⟨rfl, hnew b x h₀ hj'⟩).2.2
  | step_stuck C _ x _ _ _ K hc hn =>
    obtain ⟨M, u, τ, Y, V, P, E, rfl, _, hw, _⟩ := Den.context A.local_ hc x .RV rfl σ v _ _ _ _ _ h
    exact (hn (hw.safe A hm)).elim

theorem Den.progress (A : Arena S w ge e r) {a : expr} {v : Val} (f : function) (k : cont)
    (h : Den S j σ .RV a v σ' X W R T) (hm : Realizes w j σ m) :
    (∃ v', a = .Eval v' (typeof a) ∧ Val.inject j v v' ∧ σ' = σ ∧ T = []) ∨
      ∃ t z, Csem.step ge (.ExprState f a k e m) t z := by
  rcases h.reducible A hm with ⟨u, ty, rfl⟩ | ⟨K', C, a', hC, rfl, hr⟩
  · cases h with
    | value hv => exact .inl ⟨u, rfl, hv, rfl, rfl⟩
  · obtain ⟨t, s, hs⟩ := hr.step hC f k
    exact .inr ⟨t, s, .inl hs⟩

omit [ExternalCalls] in
theorem Den.of_val {a : expr} {v u : Val} {ty : Ctypes.type}
    (h : Den S j σ .RV a v σ' X W R T) (ha : a = .Eval u ty) :
    ∃ v', a = .Eval v' (typeof a) ∧ Val.inject j v v' ∧ σ' = σ ∧ T = [] := by
  subst ha
  cases h with
  | value hv => exact ⟨u, rfl, hv, rfl, rfl⟩

/-- Every evaluation order reaches the value and the final cells, with the
    same events. -/
theorem Den.runs (A : Arena S w ge e r) {j : Val.Meminj} {m : Mem} {σ σ' : Cells} {a : expr}
    {v : Val} {X W : Foot} {R : Slots} {T O : Trace} (h : Den S j σ .RV a v σ' X W R T)
    (hm : Realizes w j σ m)
    (hroom : Room S j W)
    (next : ∀ j' v' m', inject_incr j j' → (∀ b x, j b = none → j' b = some x → W b S.mark) →
      Val.inject j' v v' → Realizes w j' σ' m' →
        Runs ge r (O ++ T) (.ExprState f (.Eval v' (typeof a)) k e m')) :
    Runs ge r O (.ExprState f a k e m) := by
  by_cases ha : ∃ v', a = .Eval v' (typeof a) ∧ Val.inject j v v' ∧ σ' = σ ∧ T = []
  · obtain ⟨v', ha, hv, hs, rfl⟩ := ha
    have := next j v' m (fun _ _ _ h => h) (fun b x h k => by rw [h] at k; contradiction) hv
      (by rw [hs]; exact hm)
    rw [List.append_nil] at this
    rw [ha]; exact this
  obtain ⟨t, z, hz⟩ := (h.progress A f k hm).resolve_left ha
  have inv : ∀ t s, Csem.step ge (.ExprState f a k e m) t s →
      Csem.estep ge (.ExprState f a k e m) t s := by
    rintro t s (hs | hs)
    · exact hs
    · cases hs <;> exact (ha (h.of_val rfl)).elim
  have trans : ∀ {j₁ j₂ j₃ : Val.Meminj}, inject_incr j₁ j₂ → inject_incr j₂ j₃ →
      inject_incr j₁ j₃ := fun h₁ h₂ b c d h => h₂ _ _ _ (h₁ _ _ _ h)
  refine .next (by intro x hx; cases hx) ⟨_, _, hz⟩ ?_
  intro t s hs
  obtain ⟨rfl, hq⟩ := h.estep A hm hroom (inv t s hs)
  rw [E0, List.append_nil]
  rcases hq with
    ⟨z, m', rfl, _, σ₁, X₁, W₁, R₁, T₁, hW, hm', hr', hd, ht, hl, rfl⟩ | ⟨fd, vs, C, ty, u, rfl, H⟩
  · exact Den.runs A hd hm' hr' (by
      rw [ht]; exact fun j₂ v₂ m₂ h₂ hn => next j₂ v₂ m₂ h₂ fun b x h k => hW b _ (hn b x h k))
  · refine H O fun j' v' m' hj q => Runs.returned ?_
    obtain ⟨hnew, σ₁, X₁, W₁, R₁, T₁, hW, hm', hr', hd, ht, hl, rfl⟩ := q
    refine Den.runs A hd hm' hr' ?_
    rw [ht, List.append_assoc]
    refine fun j₂ v₂ m₂ h₂ hn => next j₂ v₂ m₂ (trans hj h₂) fun b x h k => ?_
    cases hb : j' b with
    | none => exact hW b _ (hn b x hb k)
    | some y => exact hnew b y h hb
termination_by rank a

end LCC.Cfrontend.C2CProof.Objects
