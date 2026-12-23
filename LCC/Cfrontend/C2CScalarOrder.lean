/-
  Every evaluation order of an expression with side effects and calls
  reaches the value and the cells given by the rules in C2CScalarExpr.
  The memory enters only through three properties of an invariant: known
  cells can be read, typed cells can be written, and calls come back.
-/
import LCC.Cfrontend.C2CScalarExpr
import LCC.Cfrontend.C2CCallEffect

namespace LCC.Cfrontend.C2CProof.Scalars
open Csem Ctypes Csyntax Cop
open Calls (Redex)

/-- `I σ m` says that the memory m realizes the cells σ. Everything else
    that an activation needs from m is part of I as well. -/
structure Arena [ExternalCalls] (ge : genv) (L : Block → Option Ctypes.type) (R : Results)
    (r : Int32) (I : Cells → Mem → Prop) : Prop where
  local_ : Local R
  read : ∀ {σ m b ty v}, I σ m → L b = some ty → σ b = some v →
    ∃ chunk, plainChunk ty = some chunk ∧ Mem.loadv chunk m (.Vptr b POfs.zero) = some v
  write : ∀ {σ m b ty w}, I σ m → L b = some ty → val_casted w ty →
    ∃ chunk m', plainChunk ty = some chunk ∧
      Mem.storev chunk m (.Vptr b POfs.zero) w = some m' ∧ I (σ.set b w) m'
  call : ∀ {σ m fd vs v σ' X W}, I σ m → R fd vs σ v σ' X W → ∀ k, call_cont k = k →
    (∀ m', I σ' m' → Exits ge r (.Returnstate v k m')) → Exits ge r (.Callstate fd vs k m)

variable [ExternalCalls] {ge : genv} {e : env} {L : Block → Option Ctypes.type} {R : Results}
  {r : Int32} {I : Cells → Mem → Prop} {m : Mem}

theorem deref_cell (A : Arena ge L R r I) {σ : Cells} {b ty v} (hI : I σ m) (hL : L b = some ty)
    (hv : σ b = some v) : deref_loc ge ty m b POfs.zero .Full E0 v := by
  obtain ⟨chunk, hc, hl⟩ := A.read hI hL hv
  obtain ⟨hmode, hvol⟩ := plainChunk_inv hc
  exact .deref_loc_value _ _ hmode hvol hl

theorem deref_cell_inv (A : Arena ge L R r I) {σ : Cells} {b ty v t w} (hI : I σ m)
    (hL : L b = some ty) (hv : σ b = some v) (hd : deref_loc ge ty m b POfs.zero .Full t w) :
    t = E0 ∧ w = v := by
  obtain ⟨chunk, hc, hl⟩ := A.read hI hL hv
  exact plain_load_inv hc hl hd

theorem assign_cell (A : Arena ge L R r I) {σ : Cells} {b ty w} (hI : I σ m) (hL : L b = some ty)
    (hw : val_casted w ty) :
    ∃ m', assign_loc ge ty m b POfs.zero .Full w E0 m' w ∧ I (σ.set b w) m' := by
  obtain ⟨chunk, m', hc, hs, hI'⟩ := A.write hI hL hw
  obtain ⟨hmode, hvol⟩ := plainChunk_inv hc
  exact ⟨m', .assign_loc_value _ _ _ hmode hvol hs, hI'⟩

theorem assign_cell_inv (A : Arena ge L R r I) {σ : Cells} {b ty w t m' w'} (hI : I σ m)
    (hL : L b = some ty) (hw : val_casted w ty)
    (ha : assign_loc ge ty m b POfs.zero .Full w t m' w') : t = E0 ∧ w' = w ∧ I (σ.set b w) m' := by
  obtain ⟨chunk, m₁, hc, hs, hI'⟩ := A.write hI hL hw
  obtain ⟨hmode, hvol⟩ := plainChunk_inv hc
  cases ha with
  | assign_loc_value _ _ _ hm _ hs' =>
    cases hmode.symm.trans hm
    cases hs.symm.trans hs'
    exact ⟨rfl, rfl, hI'⟩
  | assign_loc_volatile _ _ _ _ _ hv _ => rw [hvol] at hv; contradiction
  | assign_loc_copy _ _ _ _ hm => rw [hmode] at hm; contradiction

private theorem under {K : kind} {a : expr} {C : expr → expr} (hc : context .RV K C)
    (h : (∃ v ty, a = .Eval v ty) ∨
      ∃ K' D a', context K' .RV D ∧ a = D a' ∧ Redex ge e m K' a')
    (top : ∀ v ty, a = .Eval v ty → ∃ K' D a', context K' K D ∧ C a = D a' ∧ Redex ge e m K' a') :
    ∃ K' D a', context K' K D ∧ C a = D a' ∧ Redex ge e m K' a' := by
  rcases h with ⟨v, ty, rfl⟩ | ⟨K', D, a', hD, rfl, hr⟩
  · exact top v ty rfl
  · exact ⟨K', fun x => C (D x), a', Cstrategy.context_compose _ _ _ hc _ D hD, rfl, hr⟩

theorem Den.place_reducible {σ σ' : Cells} {l : expr} {v : Val} {X W : List Block}
    (h : Den ge e L R σ .LV l v σ' X W) :
    (∃ b ty, l = .Eloc b POfs.zero .Full ty) ∨ Redex ge e m .LV l := by
  cases h with
  | loc => exact .inl ⟨_, _, rfl⟩
  | slot hi => exact .inr (.left (.red_var_local _ _ _ _ hi))
  | symbol hi hs => exact .inr (.left (.red_var_global _ _ _ _ hi hs))

private theorem atPlace {K : kind} {σ σ' : Cells} {l : expr} {v : Val} {X W : List Block}
    {C : expr → expr} (hc : context .LV K C) (h : Den ge e L R σ .LV l v σ' X W)
    (top : ∀ b ty, l = .Eloc b POfs.zero .Full ty →
      ∃ K' D a', context K' K D ∧ C l = D a' ∧ Redex ge e m K' a') :
    ∃ K' D a', context K' K D ∧ C l = D a' ∧ Redex ge e m K' a' := by
  rcases h.place_reducible (m := m) with ⟨b, ty, rfl⟩ | hr
  · exact top b ty rfl
  · exact ⟨_, C, l, hc, rfl, hr⟩

mutual
/-- An expression with a value is a value or has a redex somewhere. -/
theorem Den.reducible (A : Arena ge L R r I) {σ σ' : Cells} {a : expr} {v : Val}
    {X W : List Block} (h : Den ge e L R σ .RV a v σ' X W) (hI : I σ m) :
    (∃ v ty, a = .Eval v ty) ∨ ∃ K' C a', context K' .RV C ∧ a = C a' ∧ Redex ge e m K' a' := by
  have here : ∀ {a}, Redex ge e m .RV a →
      ∃ K' C a', context K' .RV C ∧ a = C a' ∧ Redex ge e m K' a' :=
    fun hr => ⟨_, _, _, .ctx_top _, rfl, hr⟩
  match h with
  | .value _ v ty => exact .inl ⟨_, _, rfl⟩
  | .load hl ht hL hv =>
    refine .inr (atPlace (.ctx_rvalof _ _ _ (.ctx_top _)) hl ?_)
    rintro b ty rfl
    subst ht
    cases hl
    exact here (.right (.red_rvalof _ _ _ _ _ _ _ (deref_cell A hI hL hv)))
  | .ref hl ht hm =>
    refine .inr (atPlace (.ctx_rvalof _ _ _ (.ctx_top _)) hl ?_)
    rintro b ty rfl
    subst ht
    exact here (.right (.red_rvalof _ _ _ _ _ _ _ (.deref_loc_reference hm)))
  | .unop ha hs =>
    refine .inr (under (.ctx_unop _ _ _ _ (.ctx_top _)) (ha.reducible A hI) ?_)
    rintro v ty rfl
    cases ha
    exact here (.right (.red_unop _ _ _ _ _ _ (hs m)))
  | .cast ha hs =>
    refine .inr (under (.ctx_cast _ _ _ (.ctx_top _)) (ha.reducible A hI) ?_)
    rintro v ty rfl
    cases ha
    exact here (.right (.red_cast _ _ _ _ _ (hs m)))
  | .paren ha hs =>
    refine .inr (under (.ctx_paren _ _ _ _ (.ctx_top _)) (ha.reducible A hI) ?_)
    rintro v ty rfl
    cases ha
    exact here (.right (.red_paren _ _ _ _ _ _ (hs m)))
  | .binop ha hb _ hs =>
    refine .inr (under (.ctx_binop_left _ _ _ _ _ (.ctx_top _)) (ha.reducible A hI) ?_)
    rintro v ty rfl
    cases ha
    refine under (.ctx_binop_right _ _ _ _ _ (.ctx_top _)) (hb.reducible A hI) ?_
    rintro w ty' rfl
    cases hb
    exact here (.right (.red_binop _ _ _ _ _ _ _ _ (hs m)))
  | .andTrue ha hv _ _ =>
    refine .inr (under (.ctx_seqand _ _ _ _ (.ctx_top _)) (ha.reducible A hI) ?_)
    rintro v ty rfl
    cases ha
    exact here (.right (.red_seqand_true _ _ _ _ _ (hv m)))
  | .andFalse ha hv =>
    refine .inr (under (.ctx_seqand _ _ _ _ (.ctx_top _)) (ha.reducible A hI) ?_)
    rintro v ty rfl
    cases ha
    exact here (.right (.red_seqand_false _ _ _ _ _ (hv m)))
  | .orTrue ha hv =>
    refine .inr (under (.ctx_seqor _ _ _ _ (.ctx_top _)) (ha.reducible A hI) ?_)
    rintro v ty rfl
    cases ha
    exact here (.right (.red_seqor_true _ _ _ _ _ (hv m)))
  | .orFalse ha hv _ _ =>
    refine .inr (under (.ctx_seqor _ _ _ _ (.ctx_top _)) (ha.reducible A hI) ?_)
    rintro v ty rfl
    cases ha
    exact here (.right (.red_seqor_false _ _ _ _ _ (hv m)))
  | .cond ha hv _ _ =>
    refine .inr (under (.ctx_condition _ _ _ _ _ (.ctx_top _)) (ha.reducible A hI) ?_)
    rintro v ty rfl
    cases ha
    exact here (.right (.red_condition _ _ _ _ _ _ _ (hv m)))
  | .comma ha hty _ =>
    refine .inr (under (.ctx_comma _ _ _ _ (.ctx_top _)) (ha.reducible A hI) ?_)
    rintro v ty rfl
    cases ha
    exact here (.right (.red_comma _ _ _ _ _ hty))
  | .assign hl hty hL ha hs =>
    refine .inr (atPlace (.ctx_assign_left _ _ _ _ (.ctx_top _)) hl ?_)
    rintro b ty rfl
    subst hty
    cases hl
    refine under (.ctx_assign_right _ _ _ _ (.ctx_top _)) (ha.reducible A hI) ?_
    rintro v ty' rfl
    cases ha
    obtain ⟨m', hm, _⟩ := assign_cell A hI hL (cast_val_is_casted _ _ _ _ m (hs m))
    exact here (.right (.red_assign _ _ _ _ _ _ _ _ _ _ _ (hs m) hm))
  | .update hl hty hL ha hold hs hs' =>
    refine .inr (atPlace (.ctx_assignop_left _ _ _ _ _ _ (.ctx_top _)) hl ?_)
    rintro b ty rfl
    subst hty
    cases hl
    refine under (.ctx_assignop_right _ _ _ _ _ _ (.ctx_top _)) (ha.reducible A hI) ?_
    rintro v ty' rfl
    cases ha
    exact here (.right (.red_assignop _ _ _ _ _ _ _ _ _ _ _ (deref_cell A hI hL hold)))
  | .step hl hty hL hold hs hs' =>
    refine .inr (atPlace (.ctx_postincr _ _ _ _ (.ctx_top _)) hl ?_)
    rintro b ty rfl
    subst hty
    cases hl
    exact here (.right (.red_postincr _ _ _ _ _ _ _ _ _ (deref_cell A hI hL hold) rfl))
  | .call ha hc hf hfd hs _ =>
    refine .inr (under (.ctx_call_left _ _ _ _ (.ctx_top _)) (ha.reducible A hI) ?_)
    rintro v ty rfl
    cases ha
    rcases hs.reducible A hI with hargs | ⟨K', C, a', hC, rfl, hr⟩
    · exact here (.call (.red_call _ _ _ _ _ _ _ _ _ _ hf hargs hfd hc))
    · exact ⟨K', _, a', .ctx_call_right _ _ _ _ hC, rfl, hr⟩

theorem DenArgs.reducible (A : Arena ge L R r I) {σ σ' : Cells} {el : exprlist}
    {ts : List Ctypes.type} {vs : List Val} {X W : List Block}
    (h : DenArgs ge e L R σ el ts vs σ' X W) (hI : I σ m) :
    cast_arguments m el ts vs ∨
      ∃ K' C a', contextlist K' C ∧ el = C a' ∧ Redex ge e m K' a' := by
  match h with
  | .nil _ => exact .inl .cast_args_nil
  | .cons ha hc hs _ =>
    rcases ha.reducible A hI with ⟨v, ty, rfl⟩ | ⟨K', C, a', hC, rfl, hr⟩
    · cases ha
      rcases hs.reducible A hI with ht | ⟨K', C, a', hC, rfl, hr⟩
      · exact .inl (.cast_args_cons _ _ _ _ _ _ _ (hc m) ht)
      · exact .inr ⟨K', _, a', .ctx_list_tail _ _ _ hC, rfl, hr⟩
    · exact .inr ⟨K', _, a', .ctx_list_head _ _ _ hC, rfl, hr⟩
end

/-- No hole of an expression with a value is stuck. -/
theorem Den.safe (A : Arena ge L R r I) {σ σ' : Cells} {K : kind} {a : expr} {v : Val}
    {X W : List Block} (h : Den ge e L R σ K a v σ' X W) (hI : I σ m) :
    imm_safe ge e K a m := by
  cases K with
  | LV =>
    rcases h.place_reducible (m := m) with ⟨b, ty, rfl⟩ | hr
    · constructor
    · exact hr.safe (.ctx_top _)
  | RV =>
    rcases h.reducible A hI with ⟨v, ty, rfl⟩ | ⟨K', C, a', hC, rfl, hr⟩
    · constructor
    · exact hr.safe hC

omit [ExternalCalls] in
theorem Den.lred {σ σ' : Cells} {a a' : expr} {v : Val} {X W : List Block} {m' : Mem}
    (h : Den ge e L R σ .LV a v σ' X W) (hr : lred ge e a m a' m') :
    m' = m ∧ Rest ge e L R .LV a a' v σ σ σ' X W X W := by
  suffices m' = m ∧ Den ge e L R σ .LV a' v σ' X W ∧ typeof a' = typeof a ∧ rank a' < rank a from
    ⟨this.1, fun _ _ => rfl, List.Subset.refl _, List.Subset.refl _, this.2.1, this.2.2.1, this.2.2.2⟩
  cases h with
  | loc => cases hr
  | slot hi =>
    cases hr with
    | red_var_local _ _ _ _ hi' =>
      cases hi.symm.trans hi'
      exact ⟨rfl, .loc _ _ _, rfl, by simp [rank]⟩
    | red_var_global _ _ _ _ hn => rw [hi] at hn; contradiction
  | symbol hi hs =>
    cases hr with
    | red_var_local _ _ _ _ hi' => rw [hi] at hi'; contradiction
    | red_var_global _ _ _ _ _ hs' =>
      cases hs.symm.trans hs'
      exact ⟨rfl, .loc _ _ _, rfl, by simp [rank]⟩

omit [ExternalCalls] in
private theorem deref_inv {b : Block} {ty : Ctypes.type} {t : Trace} {w : Val}
    (hm : access_mode ty = .By_reference) (hd : deref_loc ge ty m b POfs.zero .Full t w) :
    t = E0 ∧ w = .Vptr b POfs.zero := by
  cases hd with
  | deref_loc_value _ _ hm' => rw [hm] at hm'; contradiction
  | deref_loc_volatile _ _ _ hm' => rw [hm] at hm'; contradiction
  | deref_loc_reference | deref_loc_copy => exact ⟨rfl, rfl⟩

omit [ExternalCalls] in
/-- A step that leaves the cells alone. -/
private theorem still {σ σ' : Cells} {a a' : expr} {v : Val} {X W X₁ W₁ : List Block}
    (hx : X₁ ⊆ X) (hw : W₁ ⊆ W) (h : Den ge e L R σ .RV a' v σ' X₁ W₁)
    (ht : typeof a' = typeof a) (hr : rank a' < rank a) :
    Rest ge e L R .RV a a' v σ σ σ' X W X₁ W₁ := ⟨fun _ _ => rfl, hx, hw, h, ht, hr⟩

/-- Head reductions are silent and respect the value and the final cells
    given by the rules. An assignment moves to other cells. -/
theorem Den.rred (A : Arena ge L R r I) {σ σ' : Cells} {a a' : expr} {v : Val}
    {X W : List Block} {t : Trace} {m' : Mem} (h : Den ge e L R σ .RV a v σ' X W) (hI : I σ m)
    (hr : rred ge a m t a' m') :
    t = E0 ∧ ∃ σ₁ X₁ W₁, I σ₁ m' ∧ Rest ge e L R .RV a a' v σ σ₁ σ' X W X₁ W₁ := by
  have nil {Z : List Block} : List.Subset [] Z := List.nil_subset Z
  cases hr with
  | red_rvalof b ofs bf ty _ _ w hd =>
    cases h with
    | load hl _ hL hv =>
      cases hl
      obtain ⟨rfl, rfl⟩ := deref_cell_inv A hI hL hv hd
      exact ⟨rfl, σ, _, _, hI, still nil nil (.value _ _ _) rfl (by simp [rank])⟩
    | ref hl _ hc =>
      cases hl
      obtain ⟨rfl, rfl⟩ := deref_inv hc hd
      exact ⟨rfl, σ, _, _, hI, still nil nil (.value _ _ _) rfl (by simp [rank])⟩
  | red_unop _ _ _ _ _ _ hs' =>
    cases h with
    | unop ha hs =>
      cases ha
      cases (hs m).symm.trans hs'
      exact ⟨rfl, σ, _, _, hI, still nil nil (.value _ _ _) rfl (by simp [rank])⟩
  | red_binop _ _ _ _ _ _ _ _ hs' =>
    cases h with
    | binop ha hb _ hs =>
      cases ha; cases hb
      cases (hs m).symm.trans hs'
      exact ⟨rfl, σ, _, _, hI, still nil nil (by rw [merge_nil]; exact .value _ _ _) rfl
        (by simp [rank])⟩
  | red_cast _ _ _ _ _ hs' =>
    cases h with
    | cast ha hs =>
      cases ha
      cases (hs m).symm.trans hs'
      exact ⟨rfl, σ, _, _, hI, still nil nil (.value _ _ _) rfl (by simp [rank])⟩
  | red_paren _ _ _ _ _ _ hs' =>
    cases h with
    | paren ha hs =>
      cases ha
      cases (hs m).symm.trans hs'
      exact ⟨rfl, σ, _, _, hI, still nil nil (.value _ _ _) rfl (by simp [rank])⟩
  | red_seqand_true _ _ _ _ _ hs' =>
    cases h with
    | andTrue ha _ hb hs =>
      cases ha
      exact ⟨rfl, σ, _, _, hI, still (List.Subset.refl _) (List.Subset.refl _) (.paren hb hs) rfl
        (by simp [rank])⟩
    | andFalse ha hs =>
      cases ha
      cases (hs m).symm.trans hs'
  | red_seqand_false _ _ _ _ _ hs' =>
    cases h with
    | andTrue ha hs =>
      cases ha
      cases (hs m).symm.trans hs'
    | andFalse ha hs =>
      cases ha
      exact ⟨rfl, σ, _, _, hI, still nil nil (.value _ _ _) rfl (by simp [rank])⟩
  | red_seqor_true _ _ _ _ _ hs' =>
    cases h with
    | orFalse ha hs =>
      cases ha
      cases (hs m).symm.trans hs'
    | orTrue ha hs =>
      cases ha
      exact ⟨rfl, σ, _, _, hI, still nil nil (.value _ _ _) rfl (by simp [rank])⟩
  | red_seqor_false _ _ _ _ _ hs' =>
    cases h with
    | orFalse ha _ hb hs =>
      cases ha
      exact ⟨rfl, σ, _, _, hI, still (List.Subset.refl _) (List.Subset.refl _) (.paren hb hs) rfl
        (by simp [rank])⟩
    | orTrue ha hs =>
      cases ha
      cases (hs m).symm.trans hs'
  | red_condition _ _ _ _ _ b _ hs' =>
    cases h with
    | cond ha hv hb hs =>
      cases ha
      cases (hv m).symm.trans hs'
      refine ⟨rfl, σ, _, _, hI, still (List.Subset.refl _) (List.Subset.refl _) (.paren hb hs) rfl ?_⟩
      cases b <;> simp only [rank, if_true, if_false, Bool.false_eq_true] <;> omega
  | red_comma _ _ _ _ _ hty =>
    cases h with
    | comma ha _ hb =>
      cases ha
      exact ⟨rfl, σ, _, _, hI, still (List.Subset.refl _) (List.Subset.refl _) hb hty
        (by simp only [rank]; omega)⟩
  | red_assign b ofs ty bf v₂ ty₂ _ w _ _ w' hs' hstore =>
    cases h with
    | assign hl hty hL ha hs =>
      cases hl; cases ha
      cases (hs m).symm.trans hs'
      obtain ⟨rfl, rfl, hI'⟩ := assign_cell_inv A hI hL (cast_val_is_casted _ _ _ _ m hs') hstore
      refine ⟨rfl, _, _, _, hI', ?_, nil, nil, .value _ _ _, rfl, by simp [rank]⟩
      intro c hc
      simp only [List.mem_singleton] at hc
      simp [Cells.set, hc]
  | red_assignop op b ofs ty bf v₂ ty₂ res _ _ old hd =>
    cases h with
    | update hl hty hL ha hold hs hs' =>
      cases hl; cases ha
      obtain ⟨rfl, rfl⟩ := deref_cell_inv A hI hL hold hd
      refine ⟨rfl, σ, _, _, hI, still (List.Subset.refl _) (List.Subset.refl _)
        (.assign (.loc _ _ _) rfl hL (X := []) (W := []) ?_ hs') rfl (by simp [rank])⟩
      have := Den.binop (ge := ge) (e := e) (L := L) (R := R) (ty := res) (.value σ old ty)
        (.value σ v₂ ty₂) ⟨nofun, nofun⟩ hs
      rwa [merge_nil] at this
  | red_postincr d b ofs ty bf _ _ old op hd hop =>
    cases h with
    | step hl hty hL hold hs hs' =>
      cases hl
      obtain ⟨rfl, rfl⟩ := deref_cell_inv A hI hL hold hd
      subst hop
      refine ⟨rfl, σ, _, _, hI, still (X₁ := [b] ++ []) (W₁ := [b] ++ []) (List.Subset.refl _)
        (List.Subset.refl _) (.comma (.assign (.loc _ _ _) rfl hL (X := []) (W := []) ?_ hs') rfl
          (.value _ _ _)) rfl (by simp [rank])⟩
      have := Den.binop (ge := ge) (e := e) (L := L) (R := R) (ty := incrdecr_type ty)
        (.value σ old ty) (.value σ (.Vint I32.one) type_int32s) ⟨nofun, nofun⟩ hs
      rwa [merge_nil] at this
  | _ => cases h

omit [ExternalCalls] in
theorem DenArgs.cast_eq {σ σ' : Cells} {el : exprlist} {ts : List Ctypes.type}
    {vs ws : List Val} {X W : List Block}
    (h : DenArgs ge e L R σ el ts vs σ' X W) (hc : cast_arguments m el ts ws) :
    ws = vs ∧ σ' = σ := by
  induction hc generalizing vs σ' X W with
  | cast_args_nil => cases h; exact ⟨rfl, rfl⟩
  | cast_args_cons _ _ _ _ _ _ _ hw _ ih =>
    cases h with
    | cons ha hs hr _ =>
      cases ha
      cases (hs m).symm.trans hw
      obtain ⟨rfl, rfl⟩ := ih hr
      exact ⟨rfl, merge_nil _ _⟩

omit [ExternalCalls] in
/-- A call redex enters exactly the function and arguments of the rules,
    in the cells that all arguments together have produced. -/
theorem Den.callred {σ σ' : Cells} {a : expr} {v : Val} {fd : fundef} {vs : List Val}
    {ty : Ctypes.type} {X W : List Block}
    (h : Den ge e L R σ .RV a v σ' X W) (hr : callred ge a m fd vs ty) :
    ∃ Y V, Y ⊆ X ∧ V ⊆ W ∧ R fd vs σ v σ' Y V ∧ typeof a = ty ∧ 0 < rank a := by
  cases hr with
  | red_call _ _ _ _ _ _ _ _ _ _ hf hargs ht hc =>
    cases h with
    | call ha hc' hf' ht' hs hR =>
      cases ha
      cases hf'.symm.trans hf
      cases hc'.symm.trans hc
      obtain ⟨rfl, rfl⟩ := hs.cast_eq hargs
      exact ⟨_, _, List.subset_append_right _ _, List.subset_append_right _ _, hR, rfl,
        by simp [rank]⟩

variable {f : function} {k : cont}

/-- One step of an expression that has a value. Either a reduction inside
    this activation, or entry to a call whose return fills the hole. -/
theorem Den.estep (A : Arena ge L R r I) {σ σ' : Cells} {a : expr} {v : Val} {X W : List Block}
    {t : Trace} {s : state} (h : Den ge e L R σ .RV a v σ' X W) (hI : I σ m)
    (hs : estep ge (.ExprState f a k e m) t s) :
    t = E0 ∧ ((∃ z m' σ₁ X₁ W₁, s = .ExprState f z k e m' ∧ I σ₁ m' ∧
        Rest ge e L R .RV a z v σ σ₁ σ' X W X₁ W₁) ∨
      ∃ fd vs C ty w σ₁ Y V X₁ W₁, s = .Callstate fd vs (.Kcall f e C ty k) m ∧
        R fd vs σ w σ₁ Y V ∧
        Rest ge e L R .RV a (C (.Eval w ty)) v σ σ₁ σ' X W X₁ W₁) := by
  cases hs with
  | step_lred C _ x _ _ _ y m' hr hc =>
    obtain ⟨b, τ, Y, V, _, hb, rep⟩ := Den.context A.local_ hc x σ v _ _ _ h
    obtain ⟨rfl, q⟩ := hb.lred hr
    obtain ⟨X₁, W₁, q'⟩ := rep _ _ _ _ q
    exact ⟨rfl, .inl ⟨C y, _, σ, _, _, rfl, hI, q'⟩⟩
  | step_rred C _ x _ _ _ _ y m' hr hc =>
    obtain ⟨w, τ, Y, V, _, hw, rep⟩ := Den.context A.local_ hc x σ v _ _ _ h
    obtain ⟨rfl, σ₁, Y₁, V₁, hI', q⟩ := hw.rred A hI hr
    obtain ⟨X₁, W₁, q'⟩ := rep _ _ _ _ q
    exact ⟨rfl, .inl ⟨C y, _, σ₁, _, _, rfl, hI', q'⟩⟩
  | step_call C _ x _ _ _ fd vs ty hr hc =>
    obtain ⟨w, τ, Y, V, _, hw, rep⟩ := Den.context A.local_ hc x σ v _ _ _ h
    obtain ⟨Y', V', hY, hV, hR, ht, hpos⟩ := hw.callred hr
    obtain ⟨X₁, W₁, q'⟩ := rep (.Eval w ty) τ [] []
      ⟨fun b hb => A.local_.frame hR b fun hm => hb (hV hm), List.nil_subset _, List.nil_subset _,
        .value _ _ _, ht.symm, by simpa [rank] using hpos⟩
    exact ⟨rfl, .inr ⟨fd, vs, C, ty, w, τ, Y', V', X₁, W₁, rfl, hR, q'⟩⟩
  | step_stuck C _ x _ _ _ K hc hn =>
    obtain ⟨w, τ, Y, V, _, hw, _⟩ := Den.context A.local_ hc x σ v _ _ _ h
    exact (hn (hw.safe A hI)).elim

theorem Den.progress (A : Arena ge L R r I) {σ σ' : Cells} {a : expr} {v : Val}
    {X W : List Block} (f : function) (k : cont) (h : Den ge e L R σ .RV a v σ' X W)
    (hI : I σ m) :
    (a = .Eval v (typeof a) ∧ σ' = σ) ∨ ∃ t z, Csem.step ge (.ExprState f a k e m) t z := by
  rcases h.reducible A hI with ⟨w, ty, rfl⟩ | ⟨K', C, a', hC, rfl, hr⟩
  · cases h; exact .inl ⟨rfl, rfl⟩
  · obtain ⟨t, s, hs⟩ := hr.step hC f k
    exact .inr ⟨t, s, .inl hs⟩

omit [ExternalCalls] in
theorem Den.of_val {σ σ' : Cells} {a : expr} {v w : Val} {ty : Ctypes.type} {X W : List Block}
    (h : Den ge e L R σ .RV a v σ' X W) (ha : a = .Eval w ty) :
    a = .Eval v (typeof a) ∧ σ' = σ := by
  subst ha; cases h; exact ⟨rfl, rfl⟩

/-- Every evaluation order reaches the value and the final cells. -/
theorem Den.exits (A : Arena ge L R r I) {m : Mem} {σ σ' : Cells} {a : expr} {v : Val}
    {X W : List Block} (h : Den ge e L R σ .RV a v σ' X W) (hI : I σ m)
    (next : ∀ m', I σ' m' → Exits ge r (.ExprState f (.Eval v (typeof a)) k e m')) :
    Exits ge r (.ExprState f a k e m) := by
  by_cases ha : a = .Eval v (typeof a) ∧ σ' = σ
  · rw [ha.1]; exact next m (by rw [ha.2]; exact hI)
  obtain ⟨t, z, hz⟩ := (h.progress A f k hI).resolve_left ha
  have inv : ∀ t s, Csem.step ge (.ExprState f a k e m) t s →
      Csem.estep ge (.ExprState f a k e m) t s := by
    rintro t s (hs | hs)
    · exact hs
    · cases hs <;> exact (ha (h.of_val rfl)).elim
  obtain ⟨rfl, _⟩ := h.estep A hI (inv t z hz)
  refine .next (by intro x hx; cases hx) ⟨_, hz⟩ (fun t s hs => (h.estep A hI (inv t s hs)).1) ?_
  intro t s hs
  rcases (h.estep A hI (inv t s hs)).2 with ⟨z, m', σ₁, X₁, W₁, rfl, hI', q⟩ |
    ⟨fd, vs, C, ty, w, σ₁, Y, V, X₁, W₁, rfl, hw, q⟩
  · have := q.less
    exact Den.exits A q.den hI' (by rw [q.type]; exact next)
  · refine A.call hI hw _ rfl fun m' hI' => Calls.Exits.returned ?_
    have := q.less
    exact Den.exits A q.den hI' (by rw [q.type]; exact next)
termination_by rank a

end LCC.Cfrontend.C2CProof.Scalars
