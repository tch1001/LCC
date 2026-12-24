/-- `SplitLongproof.eval_addl`. -/
theorem eval_addl (_hptr : Archi.ptr64 = false) :
    binary_constructor_sound prog sp e m addl Val.addl := by
  intro le a x b y ha hb
  have dfl : ∃ v, EvalExpr ge sp e m le
      (.Ebuiltin (.EF_builtin "__builtin_addl" sig_ll_l) (.Econs a (.Econs b .Enil))) v ∧
      Val.lessdef (Val.addl x y) v :=
    ⟨Val.addl x y, eval_builtin_2 prog sp e m (.BI_standard .BI_addl) le "__builtin_addl"
      sig_ll_l a b x y _ ha hb rfl rfl, .lessdef_refl _⟩
  have eq_zero : ∀ {n : Int64}, I64.eq n I64.zero = true → n = I64.zero :=
    fun h => by simpa [I64.eq] using h
  simp only [addl]
  split
  · rename_i ca cb
    cases is_longconst_sound prog sp e m le a x _ ca ha
    cases is_longconst_sound prog sp e m le b y _ cb hb
    exact ⟨_, eval_longconst prog sp e m le _, .lessdef_refl _⟩
  · rename_i ca _
    split
    · rename_i hz
      cases is_longconst_sound prog sp e m le a x _ ca ha
      cases eq_zero hz
      refine ⟨y, hb, ?_⟩
      cases y <;> try exact .lessdef_undef _
      show Val.lessdef (.Vlong (I64.add I64.zero _)) _
      rw [I64.add_commut, I64.add_zero]; exact .lessdef_refl _
    · exact dfl
  · rename_i cb _
    split
    · rename_i hz
      cases is_longconst_sound prog sp e m le b y _ cb hb
      cases eq_zero hz
      refine ⟨x, ha, ?_⟩
      cases x <;> try exact .lessdef_undef _
      show Val.lessdef (.Vlong (I64.add _ I64.zero)) _
      rw [I64.add_zero]; exact .lessdef_refl _
    · exact dfl
  · exact dfl

/-- `SplitLongproof.eval_subl`. -/
theorem eval_subl (_hptr : Archi.ptr64 = false) :
    binary_constructor_sound prog sp e m subl Val.subl := by
  intro le a x b y ha hb
  have dfl : ∃ v, EvalExpr ge sp e m le
      (.Ebuiltin (.EF_builtin "__builtin_subl" sig_ll_l) (.Econs a (.Econs b .Enil))) v ∧
      Val.lessdef (Val.subl x y) v :=
    ⟨Val.subl x y, eval_builtin_2 prog sp e m (.BI_standard .BI_subl) le "__builtin_subl"
      sig_ll_l a b x y _ ha hb rfl rfl, .lessdef_refl _⟩
  have eq_zero : ∀ {n : Int64}, I64.eq n I64.zero = true → n = I64.zero :=
    fun h => by simpa [I64.eq] using h
  simp only [subl]
  split
  · rename_i ca cb
    cases is_longconst_sound prog sp e m le a x _ ca ha
    cases is_longconst_sound prog sp e m le b y _ cb hb
    exact ⟨_, eval_longconst prog sp e m le _, .lessdef_refl _⟩
  · rename_i ca _
    split
    · rename_i hz
      cases is_longconst_sound prog sp e m le a x _ ca ha
      cases eq_zero hz
      have h : Val.subl (.Vlong I64.zero) y = Val.negl y := by
        cases y <;> rfl
      rw [h]
      exact eval_negl prog sp e m le b y hb
    · exact dfl
  · rename_i cb _
    split
    · rename_i hz
      cases is_longconst_sound prog sp e m le b y _ cb hb
      cases eq_zero hz
      refine ⟨x, ha, ?_⟩
      cases x <;> try exact .lessdef_undef _
      show Val.lessdef (.Vlong (I64.sub _ I64.zero)) _
      rw [I64.sub, I64.zero_def, BitVec.sub_zero]; exact .lessdef_refl _
    · exact dfl
  · exact dfl

/-- `SplitLongproof.eval_shrxlimm`. The helpers are declared: a shift by a constant
    out of range is a call. -/
theorem eval_shrxlimm (le : Letenv) (a : Expr) (n : Int32) (x z : Val)
    (hhelpers : helper_functions_declared prog hf)
    (ha : EvalExpr ge sp e m le a x)
    (hshrx : Val.shrxl x (.Vint n) = some z) :
    ∃ v, EvalExpr ge sp e m le (@shrxlimm hf a n) v ∧
      Val.lessdef z v := by
  have hz := Val.shrxl_shrl_2 n x z hshrx
  unfold shrxlimm
  split
  · rename_i hn
    rw [if_pos hn] at hz
    exact ⟨x, ha, hz ▸ .lessdef_refl _⟩
  · rename_i hn
    rw [if_neg hn] at hz
    have hx : EvalExpr ge sp e m (x :: le) (.Eletvar 0) x :=
      .eval_Eletvar (x :: le) 0 x (by simp)
    obtain ⟨v₁, h₁, l₁⟩ :=
      eval_shrlimm prog hf sp e m (I32.repr 63) hhelpers (x :: le) (.Eletvar 0) x hx
    obtain ⟨v₂, h₂, l₂⟩ :=
      eval_shrluimm prog hf sp e m (I32.sub (I32.repr 64) n) hhelpers (x :: le) _ v₁ h₁
    obtain ⟨v₃, h₃, l₃⟩ :=
      eval_addl prog sp e m rfl (x :: le) (.Eletvar 0) x _ v₂ hx h₂
    obtain ⟨v₄, h₄, l₄⟩ := eval_shrlimm prog hf sp e m n hhelpers (x :: le) _ v₃ h₃
    refine ⟨v₄, .eval_Elet le a _ x v₄ ha h₄, ?_⟩
    have mono : ∀ {v w : Val} (f : Val → Val), Val.lessdef v w → f .Vundef = .Vundef →
        Val.lessdef (f v) (f w) := by
      intro v w f h hf
      cases h with
      | lessdef_refl _ => exact .lessdef_refl _
      | lessdef_undef _ => rw [hf]; exact .lessdef_undef _
    subst hz
    refine Val.lessdef_trans _ _ _ (mono (fun v => Val.shrl v (.Vint n)) ?_ rfl) l₄
    refine Val.lessdef_trans _ _ _ (Val.addl_lessdef _ _ _ _ (.lessdef_refl _) ?_) l₃
    exact Val.lessdef_trans _ _ _ (mono (fun v => Val.shrlu v _) l₁ rfl) l₂

omit [ExternalCalls] in
/-- Unsigned comparison of split words. -/
private theorem ult_append (h₁ l₁ h₂ l₂ : Int32) :
    BitVec.ult (h₁ ++ l₁ : BitVec 64) (h₂ ++ l₂)
      = if h₁ = h₂ then BitVec.ult l₁ l₂ else BitVec.ult h₁ h₂ := by
  simp only [BitVec.ult_eq_decide, toNat_append32]
  have hl₁ : l₁.toNat < 2 ^ 32 := l₁.isLt
  have hl₂ : l₂.toNat < 2 ^ 32 := l₂.isLt
  by_cases he : h₁ = h₂
  · subst he
    rw [if_pos rfl]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    omega
  · have hne : h₁.toNat ≠ h₂.toNat := fun hc => he (BitVec.toNat_inj.mp hc)
    simp only [he, if_false]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    omega

omit [ExternalCalls] in
private theorem not_ult_swap (a b : Int32) (h : a ≠ b) :
    (!BitVec.ult b a) = BitVec.ult a b := by
  have hne : a.toNat ≠ b.toNat := fun hc => h (BitVec.toNat_inj.mp hc)
  apply Bool.eq_iff_iff.mpr
  simp only [BitVec.ult_eq_decide, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq]
  omega

omit [ExternalCalls] in
/-- `Int64.decompose_ltu` and `Int64.decompose_leu`, for all comparisons. -/
private theorem decompose_cmpu (c : Comparison) (x y : Int64) :
    I64.cmpu c x y =
      if I32.eq (I64.hiword x) (I64.hiword y) then I32.cmpu c (I64.loword x) (I64.loword y)
      else I32.cmpu (split_high_comparison c) (I64.hiword x) (I64.hiword y) := by
  have words : ∀ hi₁ lo₁ hi₂ lo₂ : Int32,
      I64.cmpu c (I64.ofwords hi₁ lo₁) (I64.ofwords hi₂ lo₂) =
        if I32.eq hi₁ hi₂ then I32.cmpu c lo₁ lo₂
        else I32.cmpu (split_high_comparison c) hi₁ hi₂ := by
    intro hi₁ lo₁ hi₂ lo₂
    by_cases he : hi₁ = hi₂
    · subst he
      cases c <;>
        simp [I64.cmpu, I32.cmpu, i64_eq_decide, i32_eq_decide, I64.ltu, I32.ltu,
          I64.ofwords_eq_append, append_eq_iff, ult_append]
    · have hne2 : hi₂ ≠ hi₁ := fun hc => he hc.symm
      cases c <;>
        simp only [I64.cmpu, I32.cmpu, i64_eq_decide, i32_eq_decide,
          I64.ltu, I32.ltu, I64.ofwords_eq_append, split_high_comparison,
          append_eq_iff, ult_append] <;>
        simp [he, hne2, not_ult_swap hi₁ hi₂ he, not_ult_swap hi₂ hi₁ hne2]
  have h := words (I64.hiword x) (I64.loword x) (I64.hiword y) (I64.loword y)
  rwa [I64.ofwords_recompose, I64.ofwords_recompose] at h

/-- `SplitLongproof.eval_cmplu`. -/
theorem eval_cmplu (c : Comparison) (le : Letenv)
    (a : Expr) (x : Val) (b : Expr) (y v : Val)
    (ha : EvalExpr ge sp e m le a x)
    (hb : EvalExpr ge sp e m le b y)
    (hcmp : Val.cmplu (Mem.valid_pointer m) c x y = some v)
    (_hptr : Archi.ptr64 = false) :
    EvalExpr ge sp e m le (cmplu c a b) v := by
  obtain ⟨p, q, rfl, rfl, rfl⟩ : ∃ p q, x = .Vlong p ∧ y = .Vlong q ∧
      v = Val.of_bool (I64.cmpu c p q) := by
    cases x <;> cases y <;> simp [Val.cmplu, Val.cmplu_bool, Archi.ptr64] at hcmp
    exact ⟨_, _, rfl, rfl, hcmp.symm⟩
  have hxor : EvalExpr ge sp e m le (xorl a b) (.Vlong (I64.xor p q)) := by
    obtain ⟨vx, hex, lex⟩ := eval_xorl prog sp e m le a (.Vlong p) b (.Vlong q) ha hb
    cases lex; exact hex
  unfold cmplu
  cases c with
  | Ceq =>
      simp only [I64.cmpu]
      rw [int64_eq_xor]; exact eval_cmpl_eq_zero prog sp e m le _ _ hxor
  | Cne =>
      simp only [I64.cmpu]
      rw [int64_eq_xor]; exact eval_cmpl_ne_zero prog sp e m le _ _ hxor
  | Clt => rw [decompose_cmpu]; exact eval_cmplu_gen prog sp e m .Clt .Clt a b le p q ha hb
  | Cle => rw [decompose_cmpu]; exact eval_cmplu_gen prog sp e m .Clt .Cle a b le p q ha hb
  | Cgt => rw [decompose_cmpu]; exact eval_cmplu_gen prog sp e m .Cgt .Cgt a b le p q ha hb
  | Cge => rw [decompose_cmpu]; exact eval_cmplu_gen prog sp e m .Cgt .Cge a b le p q ha hb

omit [ExternalCalls] in
/-- `SplitLongproof.select_long_unsupported`. -/
theorem select_long_unsupported : SelectOp.select_supported .Tlong = false := rfl

/-- `SplitLongproof.eval_select_long`. -/
theorem eval_select_long (le : Letenv) (cond : Condition)
    (args : ExprList) (values : List Val)
    (ifso : Expr) (v₁ : Val) (ifnot : Expr) (v₂ : Val)
    (hargs : EvalExprList ge sp e m le args values)
    (hifso : EvalExpr ge sp e m le ifso v₁)
    (hifnot : EvalExpr ge sp e m le ifnot v₂) :
    ∃ v, EvalExpr ge sp e m le (select_long cond args ifso ifnot) v ∧
      Val.lessdef
        (Val.select (eval_condition cond values m) v₁ v₂ .Tlong) v := by
  have parts : ∀ v vhi vlo : Val, Val.lessdef (Val.normalize (Val.hiword v) .Tint) vhi →
      Val.lessdef (Val.normalize (Val.loword v) .Tint) vlo →
      Val.lessdef (Val.normalize v .Tlong) (Val.longofwords vhi vlo) := by
    intro v vhi vlo hhi hlo
    cases v <;> try exact .lessdef_undef _
    cases hhi; cases hlo
    simp only [Val.hiword, Val.loword, Val.longofwords, Val.normalize, I64.ofwords_recompose]
    exact .lessdef_refl _
  unfold select_long
  rw [if_neg (by rw [select_long_unsupported]; decide)]
  refine eval_bind_exprs_gen
    (Val.lessdef (Val.select (eval_condition cond values m) v₁ v₂ .Tlong))
    (.eval_Econs _ _ _ _ _ hifso (.eval_Econs _ _ _ _ _ hifnot hargs)) ?_
  intro lifted h
  cases h with
  | eval_Econs _ b₁ _ _ _ h₁ h =>
      cases h with
      | eval_Econs _ b₂ _ _ _ h₂ hrest =>
          obtain ⟨vhi, ehi, lhi⟩ := SelectOpproof.eval_select ge sp e m _ .Tint cond _ _
            _ _ _ _ select_int_supported hrest
            (eval_op1 prog sp e m _ .Ohighlong b₁ v₁ _ h₁ rfl)
            (eval_op1 prog sp e m _ .Ohighlong b₂ v₂ _ h₂ rfl)
          obtain ⟨vlo, elo, llo⟩ := SelectOpproof.eval_select ge sp e m _ .Tint cond _ _
            _ _ _ _ select_int_supported hrest
            (eval_op1 prog sp e m _ .Olowlong b₁ v₁ _ h₁ rfl)
            (eval_op1 prog sp e m _ .Olowlong b₂ v₂ _ h₂ rfl)
          refine ⟨Val.longofwords vhi vlo, eval_makelong prog sp e m _ _ _ _ _ ehi elo, ?_⟩
          rcases hc : eval_condition cond values m with _ | _ | _
          · exact .lessdef_undef _
          · rw [hc] at lhi llo; exact parts v₂ _ _ lhi llo
          · rw [hc] at lhi llo; exact parts v₁ _ _ lhi llo
