private theorem cmpu_ptr_diff [CompilerOptions] (valid : Block → Int → Bool)
    (c : Comparison) {b₁ b₂ : Block} {ofs₁ ofs₂ : Ptrofs} (hne : b₁ ≠ b₂) :
    cmatch (Val.cmpu_bool valid c (.Vptr b₁ ofs₁) (.Vptr b₂ ofs₂))
      (cmp_different_blocks c) := by
  simp only [Val.cmpu_bool, Archi.ptr64, Bool.false_eq_true,
    if_false, if_neg hne]
  cases hv : valid b₁ (POfs.unsigned ofs₁) && valid b₂ (POfs.unsigned ofs₂)
  · simp only [Bool.false_eq_true, if_false]
    exact cmp_different_blocks_none c
  · simp only [if_true]
    exact cmp_different_blocks_sound c

private theorem cmpu_ptr_same [CompilerOptions] (valid : Block → Int → Bool)
    (c : Comparison) {b : Block} {ofs₁ ofs₂ : Ptrofs} :
    cmatch (Val.cmpu_bool valid c (.Vptr b ofs₁) (.Vptr b ofs₂))
      (.Maybe (I32.cmpu c ofs₁ ofs₂)) := by
  simp only [Val.cmpu_bool, Archi.ptr64, Bool.false_eq_true,
    if_false, if_true]
  cases hv : Val.weak_valid_ptr valid b (POfs.unsigned ofs₁) &&
      Val.weak_valid_ptr valid b (POfs.unsigned ofs₂)
  · simp only [Bool.false_eq_true, if_false]
    exact .cmatch_maybe_none _
  · simp only [if_true]
    exact .cmatch_maybe_some _

/-- `ValueDomain.pcmp_sound`. -/
theorem pcmp_sound [CompilerOptions] (valid : Block → Int → Bool)
    (c : Comparison) {bc : block_classification} {b₁ b₂ : Block}
    {ofs₁ ofs₂ : Ptrofs} {p₁ p₂ : aptr}
    (h₁ : pmatch bc b₁ ofs₁ p₁) (h₂ : pmatch bc b₂ ofs₂ p₂) :
    cmatch (Val.cmpu_bool valid c (.Vptr b₁ ofs₁) (.Vptr b₂ ofs₂))
      (pcmp c p₁ p₂) := by
  cases h₁ <;> cases h₂
  all_goals first | exact .cmatch_top _ | skip
  case pmatch_gl.pmatch_gl id₁ hg₁ id₂ hg₂ =>
    by_cases hid : id₁ = id₂
    · subst id₂
      have hb : b₁ = b₂ := bc.bc_glob b₁ b₂ id₁ hg₁ hg₂
      subst b₂
      dsimp only [pcmp, pcmpGl]
      simp only [if_true]
      exact cmpu_ptr_same valid c
    · dsimp only [pcmp, pcmpGl]
      simp only [if_neg hid]
      exact .cmatch_top _
  case pmatch_stk.pmatch_stk hs₁ hs₂ =>
    have hb : b₁ = b₂ := bc.bc_stack b₁ b₂ hs₁ hs₂
    subst b₂
    exact cmpu_ptr_same valid c
  all_goals
    apply cmpu_ptr_diff valid c
    intro hb
    subst b₂
    simp_all

/-- `ValueDomain.pcmp_sound_64`: 64-bit comparisons of 32-bit pointers have no value. -/
theorem pcmp_sound_64 [CompilerOptions] (valid : Block → Int → Bool)
    (c : Comparison) {bc : block_classification} {b₁ b₂ : Block}
    {ofs₁ ofs₂ : Ptrofs} {p₁ p₂ : aptr}
    (_h₁ : pmatch bc b₁ ofs₁ p₁) (_h₂ : pmatch bc b₂ ofs₂ p₂) :
    cmatch (Val.cmplu_bool valid c (.Vptr b₁ ofs₁) (.Vptr b₂ ofs₂))
      (pcmp c p₁ p₂) :=
  pcmp_none c p₁ p₂

/-- `ValueDomain.cmpu_bool_sound`. -/
theorem cmpu_bool_sound [CompilerOptions] (valid : Block → Int → Bool)
    (c : Comparison) {bc : block_classification} {v w : Val} {x y : aval}
    (hx : vmatch bc v x) (hy : vmatch bc w y) :
    cmatch (Val.cmpu_bool valid c v w) (cmpu_bool c x y) := by
  have IP : ∀ i b ofs, Val.cmpu_bool valid c (.Vint i) (.Vptr b ofs) = none ∨
      Val.cmpu_bool valid c (.Vint i) (.Vptr b ofs) = Val.cmp_different_blocks c := by
    intro i b ofs
    simp only [Val.cmpu_bool, Archi.ptr64, Bool.false_eq_true, if_false]
    split <;> simp
  have PI : ∀ i b ofs, Val.cmpu_bool valid c (.Vptr b ofs) (.Vint i) = none ∨
      Val.cmpu_bool valid c (.Vptr b ofs) (.Vint i) = Val.cmp_different_blocks c := by
    intro i b ofs
    simp only [Val.cmpu_bool, Archi.ptr64, Bool.false_eq_true, if_false]
    split <;> simp
  have IP1 : ∀ i b ofs, cmatch (Val.cmpu_bool valid c (.Vint i) (.Vptr b ofs))
      (if I32.eq i I32.zero then cmp_different_blocks c else .Btop) := by
    intro i b ofs
    split
    · rcases IP i b ofs with e | e <;> rw [e]
      · exact cmp_different_blocks_none c
      · exact cmp_different_blocks_sound c
    · exact .cmatch_top _
  have PI1 : ∀ i b ofs, cmatch (Val.cmpu_bool valid c (.Vptr b ofs) (.Vint i))
      (if I32.eq i I32.zero then cmp_different_blocks c else .Btop) := by
    intro i b ofs
    split
    · rcases PI i b ofs with e | e <;> rw [e]
      · exact cmp_different_blocks_none c
      · exact cmp_different_blocks_sound c
    · exact .cmatch_top _
  have IP2 : ∀ i b ofs itv, cmatch (Val.cmpu_bool valid c (.Vint i) (.Vptr b ofs))
      (cmp_intv (swapComparison c) itv (I32.unsigned i)) := by
    intro i b ofs itv
    rcases IP i b ofs with e | e <;> rw [e]
    · exact cmp_intv_None _ _ _
    · exact cmp_intv_different_blocks_2 c itv _
  have PI2 : ∀ i b ofs itv, cmatch (Val.cmpu_bool valid c (.Vptr b ofs) (.Vint i))
      (cmp_intv c itv (I32.unsigned i)) := by
    intro i b ofs itv
    rcases PI i b ofs with e | e <;> rw [e]
    · exact cmp_intv_None _ _ _
    · exact cmp_intv_different_blocks c itv _
  have none1 : ∀ i, cmatch none (if I32.eq i I32.zero then cmp_different_blocks c else .Btop) := by
    intro i
    split
    · exact cmp_different_blocks_none c
    · exact .cmatch_top none
  have hx' := hx
  have hy' := hy
  cases hx <;> cases hy <;> simp only [cmpu_bool]
  all_goals first
    | exact .cmatch_top _
    | exact IP1 _ _ _
    | exact PI1 _ _ _
    | exact IP2 _ _ _ _
    | exact PI2 _ _ _ _
    | exact pcmp_sound valid c (by assumption) (by assumption)
    | exact pcmp_none c _ _
    | exact cmpu_intv_sound valid c hx'
    | exact cmpu_intv_sound_2 valid c hy'
    | exact cmp_intv_None _ _ _
    | exact none1 _
    | (simp only [Val.cmpu_bool]; constructor)

/-- `ValueDomain.cmplu_bool_sound`. -/
theorem cmplu_bool_sound [CompilerOptions] (valid : Block → Int → Bool)
    (c : Comparison) {bc : block_classification} {v w : Val} {x y : aval}
    (hx : vmatch bc v x) (hy : vmatch bc w y) :
    cmatch (Val.cmplu_bool valid c v w) (cmplu_bool c x y) := by
  have hnone : ∀ i, cmatch none (if I64.eq i I64.zero then cmp_different_blocks c else .Btop) := by
    intro i
    split
    · exact cmp_different_blocks_none c
    · exact .cmatch_top none
  cases hx <;> cases hy <;> simp only [cmplu_bool]
  all_goals first
    | exact .cmatch_top _
    | exact hnone _
    | exact pcmp_none c _ _
    | (simp only [Val.cmplu_bool]; constructor)
