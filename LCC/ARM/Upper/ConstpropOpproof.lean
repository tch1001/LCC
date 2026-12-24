/-
  LCC — Lean C Compiler
  Port of CompCert `arm/ConstpropOpproof.v`: strength reduction preserves the
  values of operators, conditions and addressing modes, up to `Val.lessdef`.
-/
import LCC.ARM.Upper.ConstpropOp
import LCC.ARM.Upper.FloatAlgebra

namespace LCC.ARM.Upper

variable [Conf]
set_option linter.unusedSectionVars false

namespace ConstpropOpproof

open ValueDomain ValueAOp ConstpropOp

/-! ## Shifts of constants -/

theorem static_shift_correct (s : Shift) (n : Int32) :
    eval_shift s (.Vint n) = .Vint (static_shift s n) := by
  cases s with
  | _ x => simp [eval_shift, static_shift, Val.shl, Val.shru, Val.shr, Val.ror, x.s_range]

private theorem swap_cmpf_bool (c : Comparison) (x y : Val) :
    Val.cmpf_bool (swapComparison c) x y = Val.cmpf_bool c y x := by
  cases x <;> cases y <;> simp [Val.cmpf_bool, Float.cmp_swap]

private theorem swap_cmpfs_bool (c : Comparison) (x y : Val) :
    Val.cmpfs_bool (swapComparison c) x y = Val.cmpfs_bool c y x := by
  cases x <;> cases y <;> simp [Val.cmpfs_bool, Float32'.cmp_swap]

/-! ## Abstract values that are constants -/

section Constants
variable {bc : block_classification}

theorem int_of {v : Val} {n : Int32} (h : vmatch bc v (.I n)) : v = .Vint n := by
  cases h; rfl
theorem float_of {v : Val} {n : Float} (h : vmatch bc v (.F n)) : v = .Vfloat n := by
  cases h; rfl
theorem single_of {v : Val} {n : Float32'} (h : vmatch bc v (.FS n)) : v = .Vsingle n := by
  cases h; rfl

variable [CompilerOptions] {ae : AE.t} {e : RTL.regset}

theorem regs_match (args : List reg) (hmatch : ematch bc e ae) :
    ListForall2 (vmatch bc) (e ## args) (args.map (fun r => AE.get r ae)) := by
  induction args with
  | nil => exact .nil
  | cons r args ih => exact .cons (hmatch r) ih

theorem match₁ {r : reg} {a : aval} (hmatch : ematch bc e ae)
    (h : [a] = [r].map (fun r => AE.get r ae)) : vmatch bc (e # r) a := by
  cases h; exact hmatch r

theorem match₃ {r₁ r₂ r₃ : reg} {a₁ a₂ a₃ : aval} (hmatch : ematch bc e ae)
    (h : [a₁, a₂, a₃] = [r₁, r₂, r₃].map (fun r => AE.get r ae)) :
    vmatch bc (e # r₁) a₁ ∧ vmatch bc (e # r₂) a₂ ∧ vmatch bc (e # r₃) a₃ := by
  cases h; exact ⟨hmatch r₁, hmatch r₂, hmatch r₃⟩

theorem match₂ {r₁ r₂ : reg} {a₁ a₂ : aval} (hmatch : ematch bc e ae)
    (h : [a₁, a₂] = [r₁, r₂].map (fun r => AE.get r ae)) :
    vmatch bc (e # r₁) a₁ ∧ vmatch bc (e # r₂) a₂ := by
  cases h; exact ⟨hmatch r₁, hmatch r₂⟩

end Constants

/-- The result of an optimised operator refines `v`. -/
def Refines (ge : RTL.genv) (sp : Block) (e : RTL.regset) (m : Mem) (v : Val)
    (r : Operation × List reg) : Prop :=
  ∃ w, eval_operation ge (.Vptr sp POfs.zero) r.1 (e ## r.2) m = some w ∧ Val.lessdef v w

section Prefix

variable [CompilerOptions]
variable (bc : block_classification) (ge : RTL.genv)
variable (GENV : genv_match bc ge)
variable (sp : Block) (STACK : bc sp = .BCstack)
variable (ae : AE.t) (e : RTL.regset) (m : Mem)
variable (MATCH : ematch bc e ae)

include GENV MATCH in
/-- `ConstpropOpproof.match_G`. -/
theorem match_G (r : reg) (id : Ident) (ofs : Ptrofs)
    (hget : AE.get r ae = .Ptr (.Gl id ofs)) :
    Val.lessdef (Regmap.get r e) (Genv.symbol_address ge id ofs) := by
  apply vmatch_ptr_gl GENV
  rw [← hget]
  exact MATCH r

include STACK MATCH in
/-- `ConstpropOpproof.match_S`. -/
theorem match_S (r : reg) (ofs : Ptrofs)
    (hget : AE.get r ae = .Ptr (.Stk ofs)) :
    Val.lessdef (Regmap.get r e) (.Vptr sp ofs) := by
  apply vmatch_ptr_stk (hsp := STACK)
  rw [← hget]
  exact MATCH r

include GENV STACK in
/-- `ConstpropOpproof.const_for_result_correct`. -/
theorem const_for_result_correct (a : aval) (op : Operation) (v : Val)
    (hconst : const_for_result a = some op) (hmatch : vmatch bc v a) :
    ∃ v', eval_operation ge (.Vptr sp POfs.zero) op [] m = some v' ∧ Val.lessdef v v' := by
  unfold const_for_result at hconst
  split at hconst
  · cases hconst; cases hmatch; exact ⟨_, rfl, .lessdef_refl _⟩
  · cases hconst
    cases hmatch with
    | vmatch_iu => exact ⟨_, rfl, .lessdef_refl _⟩
    | vmatch_iu_undef => exact ⟨_, rfl, .lessdef_undef _⟩
  · split at hconst <;> cases hconst
    cases hmatch; exact ⟨_, rfl, .lessdef_refl _⟩
  · split at hconst <;> cases hconst
    cases hmatch; exact ⟨_, rfl, .lessdef_refl _⟩
  · cases hconst; exact ⟨_, rfl, vmatch_ptr_gl GENV hmatch⟩
  · rename_i ofs
    cases hconst
    refine ⟨.Vptr sp ofs, ?_, vmatch_ptr_stk hmatch STACK⟩
    change some (Val.Vptr sp (POfs.add POfs.zero ofs)) = _
    rw [POfs.add_commut, POfs.add_zero]
  · cases hconst

include MATCH in
/-- `ConstpropOpproof.cond_strength_reduction_correct`. -/
theorem cond_strength_reduction_correct (cond : Condition) (args : List reg) (vl : List aval)
    (hvl : vl = args.map (fun r => AE.get r ae)) :
    let (cond', args') := cond_strength_reduction cond args vl
    eval_condition cond' (e ## args') m = eval_condition cond (e ## args) m := by
  fun_cases cond_strength_reduction cond args vl
  all_goals first
    | rfl
    | (obtain ⟨h₁, h₂⟩ := match₂ MATCH hvl
       try replace h₁ := int_of h₁
       try replace h₂ := int_of h₂
       try replace h₁ := float_of h₁
       try replace h₂ := float_of h₂
       try replace h₁ := single_of h₁
       try replace h₂ := single_of h₂
       try subst_vars
       simp only [List.map, eval_condition, ARM.eval_condition, h₁, h₂, static_shift_correct,
         Val.swap_cmp_bool, Val.swap_cmpu_bool,
         swap_cmpf_bool, swap_cmpfs_bool])

include MATCH in
/-- `ConstpropOpproof.make_cmp_base_correct`. -/
theorem make_cmp_base_correct (c : Condition) (args : List reg) (vl : List aval)
    (hvl : vl = args.map (fun r => AE.get r ae)) :
    Refines ge sp e m (Val.of_optbool (eval_condition c (e ## args) m)) (make_cmp_base c args vl) := by
  have h := cond_strength_reduction_correct bc ae e m MATCH c args vl hvl
  unfold make_cmp_base
  cases hred : cond_strength_reduction c args vl with
  | mk c' args' =>
    rw [hred] at h
    refine ⟨Val.of_optbool (eval_condition c' (e ## args') m), rfl, ?_⟩
    rw [h]
    exact .lessdef_refl _

omit [CompilerOptions] in
theorem one_bit {v : Val} {x : aval} (hmatch : vmatch bc v x)
    (hincl : vincl x (.Uns .Ptop 1) = true) :
    v = .Vundef ∨ v = .Vint I32.zero ∨ v = .Vint I32.one :=
  vmatch_Uns_1 (vmatch_ge (vincl_ge hincl) hmatch)

include MATCH in
/-- `ConstpropOpproof.make_cmp_correct`. -/
theorem make_cmp_correct (c : Condition) (args : List reg) (vl : List aval)
    (hvl : vl = args.map (fun r => AE.get r ae)) :
    Refines ge sp e m (Val.of_optbool (eval_condition c (e ## args) m)) (make_cmp c args vl) := by
  have base := make_cmp_base_correct bc ge sp ae e m MATCH c args vl hvl
  fun_cases make_cmp c args vl
  case case5 => exact base
  all_goals
    first | unfold make_cmp_imm_eq | unfold make_cmp_imm_ne
    split
    · rename_i h
      obtain ⟨hn, hincl⟩ := Bool.and_eq_true_iff.mp h
      cases I32.same_if_eq _ _ hn
      refine ⟨_, rfl, ?_⟩
      simp only [List.map]
      rcases one_bit bc (match₁ MATCH hvl) hincl with h | h | h <;> rw [h] <;>
        first | exact .lessdef_undef _ | exact .lessdef_refl _
    · split
      · rename_i h
        obtain ⟨hn, hincl⟩ := Bool.and_eq_true_iff.mp h
        cases I32.same_if_eq _ _ hn
        refine ⟨_, rfl, ?_⟩
        simp only [List.map]
        rcases one_bit bc (match₁ MATCH hvl) hincl with h | h | h <;> rw [h] <;>
          first | exact .lessdef_undef _ | exact .lessdef_refl _
      · exact base

include MATCH in
/-- `ConstpropOpproof.make_select_correct`. -/
theorem make_select_correct (c : Condition) (ty : Typ) (r₁ r₂ : reg)
    (args : List reg) (vl : List aval)
    (hvl : vl = args.map (fun r => AE.get r ae)) :
    let (op', args') := make_select c ty r₁ r₂ args vl
    ∃ v, eval_operation ge (.Vptr sp POfs.zero) op' (e ## args') m = some v ∧
      Val.lessdef
        (Val.select (eval_condition c (e ## args) m) (e # r₁) (e # r₂) ty) v := by
  unfold make_select
  cases hresolve : resolve_branch (eval_static_condition c vl) with
  | some b =>
      refine ⟨if b then e # r₁ else e # r₂, ?_, ?_⟩
      · cases b <;> rfl
      · cases heval : eval_condition c (e ## args) m with
        | none =>
            simp only [Val.select]
            exact .lessdef_undef _
        | some b' =>
            have hstatic : cmatch (some b') (eval_static_condition c vl) := by
              rw [← heval]
              apply eval_static_condition_sound bc c (e ## args) m vl
              simpa only [hvl] using regs_match args MATCH
            have hb : b = b' := resolve_branch_sound hstatic hresolve
            subst b'
            simpa only [Val.select, heval] using
              Val.lessdef_normalize (if b then e # r₁ else e # r₂) ty
  | none =>
      cases hred : cond_strength_reduction c args vl with
      | mk c' args' =>
          refine ⟨Val.select (eval_condition c' (e ## args') m)
            (e # r₁) (e # r₂) ty, rfl, ?_⟩
          have hc := cond_strength_reduction_correct bc ae e m MATCH c args vl hvl
          rw [hred] at hc
          rw [hc]
          exact .lessdef_refl _

end Prefix

/-! ## Operators with a constant argument -/

section StrengthReduction

variable (bc : block_classification) (ge : RTL.genv) (sp : Block) (e : RTL.regset) (m : Mem)

/-- Closes `Val.lessdef (op x constant) y` by cases on `x`. -/
local macro "by_value" x:term " using " "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (cases $x:term <;> simp [$ls,*] <;> constructor))

theorem make_addimm_correct (n : Int32) (r : reg) :
    Refines ge sp e m (Val.add (e # r) (.Vint n)) (make_addimm n r) := by
  unfold make_addimm
  split
  · cases I32.same_if_eq _ _ ‹_›
    refine ⟨e # r, rfl, ?_⟩
    by_value (e # r) using [Val.add, I32.add_zero]
  · exact ⟨_, rfl, .lessdef_refl _⟩

private theorem ltu_zero_32 : I32.ltu I32.zero I32.iwordsize = true := by decide

theorem make_shlimm_correct (n : Int32) (r₁ r₂ : reg) (h : e # r₂ = .Vint n) :
    Refines ge sp e m (Val.shl (e # r₁) (.Vint n)) (make_shlimm n r₁ r₂) := by
  unfold make_shlimm
  split
  · cases I32.same_if_eq _ _ ‹_›
    refine ⟨e # r₁, rfl, ?_⟩
    by_value (e # r₁) using [Val.shl, I32.shl_zero, ltu_zero_32]
  · split
    · refine ⟨_, rfl, ?_⟩
      simp only [eval_shift, mk_shift_amount_eq n ‹_›]
      exact .lessdef_refl _
    · refine ⟨_, rfl, ?_⟩
      simp only [h]
      exact .lessdef_refl _

theorem make_shrimm_correct (n : Int32) (r₁ r₂ : reg) (h : e # r₂ = .Vint n) :
    Refines ge sp e m (Val.shr (e # r₁) (.Vint n)) (make_shrimm n r₁ r₂) := by
  unfold make_shrimm
  split
  · cases I32.same_if_eq _ _ ‹_›
    refine ⟨e # r₁, rfl, ?_⟩
    by_value (e # r₁) using [Val.shr, I32.shr_zero, ltu_zero_32]
  · split
    · refine ⟨_, rfl, ?_⟩
      simp only [eval_shift, mk_shift_amount_eq n ‹_›]
      exact .lessdef_refl _
    · refine ⟨_, rfl, ?_⟩
      simp only [h]
      exact .lessdef_refl _

theorem make_shruimm_correct (n : Int32) (r₁ r₂ : reg) (h : e # r₂ = .Vint n) :
    Refines ge sp e m (Val.shru (e # r₁) (.Vint n)) (make_shruimm n r₁ r₂) := by
  unfold make_shruimm
  split
  · cases I32.same_if_eq _ _ ‹_›
    refine ⟨e # r₁, rfl, ?_⟩
    by_value (e # r₁) using [Val.shru, I32.shru_zero, ltu_zero_32]
  · split
    · refine ⟨_, rfl, ?_⟩
      simp only [eval_shift, mk_shift_amount_eq n ‹_›]
      exact .lessdef_refl _
    · refine ⟨_, rfl, ?_⟩
      simp only [h]
      exact .lessdef_refl _

theorem make_mulimm_correct (n : Int32) (r₁ r₂ : reg) (h : e # r₂ = .Vint n) :
    Refines ge sp e m (Val.mul (e # r₁) (.Vint n)) (make_mulimm n r₁ r₂) := by
  unfold make_mulimm
  split
  · cases I32.same_if_eq _ _ ‹_›
    refine ⟨_, rfl, ?_⟩
    by_value (e # r₁) using [Val.mul, I32.mul_zero]
  · split
    · cases I32.same_if_eq _ _ ‹_›
      refine ⟨e # r₁, rfl, ?_⟩
      by_value (e # r₁) using [Val.mul, I32.mul_one]
    · split
      · rename_i l hp
        refine ⟨_, rfl, ?_⟩
        simp only [eval_shift,
          mk_shift_amount_eq l (I32.is_power2_range n l hp)]
        rw [Val.mul_pow2 _ n l hp]
        exact .lessdef_refl _
      · refine ⟨_, rfl, ?_⟩
        simp only [h]
        exact .lessdef_refl _

theorem make_divimm_correct (n : Int32) (r₁ r₂ : reg) (v : Val)
    (hdiv : Val.divs (e # r₁) (e # r₂) = some v) (h : e # r₂ = .Vint n) :
    Refines ge sp e m v (make_divimm n r₁ r₂) := by
  unfold make_divimm
  split
  · cases I32.same_if_eq _ _ ‹_›
    rw [h] at hdiv
    refine ⟨e # r₁, rfl, ?_⟩
    cases hx : e # r₁ <;> simp [Val.divs, hx] at hdiv
    rw [← hdiv.2, I32.divs_one]
    exact .lessdef_refl _
  · split
    · split
      · refine ⟨v, ?_, .lessdef_refl _⟩
        exact Val.divs_pow2 (e # r₁) n _ v ‹_› ‹_› (h ▸ hdiv)
      · exact ⟨v, hdiv, .lessdef_refl _⟩
    · exact ⟨v, hdiv, .lessdef_refl _⟩

theorem make_divuimm_correct (n : Int32) (r₁ r₂ : reg) (v : Val)
    (hdiv : Val.divu (e # r₁) (e # r₂) = some v) (h : e # r₂ = .Vint n) :
    Refines ge sp e m v (make_divuimm n r₁ r₂) := by
  unfold make_divuimm
  split
  · cases I32.same_if_eq _ _ ‹_›
    rw [h] at hdiv
    refine ⟨e # r₁, rfl, ?_⟩
    cases hx : e # r₁ <;> simp [Val.divu, hx] at hdiv
    rw [← hdiv.2, I32.divu_one]
    exact .lessdef_refl _
  · split
    · rename_i l hp
      refine ⟨_, rfl, ?_⟩
      simp only [eval_shift,
        mk_shift_amount_eq l (I32.is_power2_range n l hp)]
      rw [Val.divu_pow2 (e # r₁) n l v hp (h ▸ hdiv)]
      exact .lessdef_refl _
    · exact ⟨v, hdiv, .lessdef_refl _⟩

private theorem and_eq_left {i n : Int32} {width : Nat} (hi : is_uns width i)
    (hmask : I32.zero_ext width (I32.not n) = I32.zero) : I32.and i n = i := by
  apply I32.same_bits_eq
  intro bit hbit
  rw [I32.bits_and]
  by_cases hlow : bit < width
  · have hb := congrArg (fun x => I32.testbit x bit) hmask
    rw [I32.bits_zero_ext, if_pos hlow, I32.bits_not _ _ hbit,
      I32.bits_zero] at hb
    cases hn : I32.testbit n bit <;> simp [hn] at hb ⊢
  · rw [hi bit hbit (Nat.le_of_not_gt hlow)]
    rfl

theorem make_andimm_correct (n : Int32) (r : reg) (x : aval) (h : vmatch bc (e # r) x) :
    Refines ge sp e m (Val.and (e # r) (.Vint n)) (make_andimm n r x) := by
  unfold make_andimm
  split
  · cases I32.same_if_eq _ _ ‹_›
    refine ⟨_, rfl, ?_⟩
    by_value (e # r) using [Val.and, I32.and_zero]
  · split
    · cases I32.same_if_eq _ _ ‹_›
      refine ⟨e # r, rfl, ?_⟩
      by_value (e # r) using [Val.and, I32.and_mone]
    · split
      · split
        · refine ⟨e # r, rfl, ?_⟩
          have hmask := I32.same_if_eq _ _ ‹_›
          generalize e # r = y at h
          cases h with
          | vmatch_Uns _ i _ hi =>
            simp only [Val.and]
            rw [and_eq_left hi hmask]
            exact .lessdef_refl _
          | vmatch_Uns_undef => exact .lessdef_undef _
        · exact ⟨_, rfl, .lessdef_refl _⟩
      · exact ⟨_, rfl, .lessdef_refl _⟩

theorem make_orimm_correct (n : Int32) (r : reg) :
    Refines ge sp e m (Val.or (e # r) (.Vint n)) (make_orimm n r) := by
  unfold make_orimm
  split
  · cases I32.same_if_eq _ _ ‹_›
    refine ⟨e # r, rfl, ?_⟩
    by_value (e # r) using [Val.or, I32.or_zero]
  · split
    · cases I32.same_if_eq _ _ ‹_›
      refine ⟨_, rfl, ?_⟩
      by_value (e # r) using [Val.or, I32.or_mone]
    · exact ⟨_, rfl, .lessdef_refl _⟩

theorem make_xorimm_correct (n : Int32) (r : reg) :
    Refines ge sp e m (Val.xor (e # r) (.Vint n)) (make_xorimm n r) := by
  unfold make_xorimm
  split
  · cases I32.same_if_eq _ _ ‹_›
    refine ⟨e # r, rfl, ?_⟩
    by_value (e # r) using [Val.xor, I32.xor_zero]
  · split
    · cases I32.same_if_eq _ _ ‹_›
      refine ⟨Val.notint (e # r), rfl, ?_⟩
      by_value (e # r) using [Val.xor, Val.notint, I32.not]
    · exact ⟨_, rfl, .lessdef_refl _⟩

private theorem two_not_nan : (Float.of_int (I32.repr 2)).is_nan = false := by decide +kernel
private theorem two_not_nan32 : (Float32'.of_int (I32.repr 2)).is_nan = false := by
  decide +kernel

theorem make_mulfimm_correct (n : Float) (r₁ r₂ : reg) (h : e # r₂ = .Vfloat n) :
    Refines ge sp e m (Val.mulf (e # r₁) (e # r₂)) (make_mulfimm n r₁ r₁ r₂) := by
  unfold make_mulfimm
  split
  · subst n
    refine ⟨_, rfl, ?_⟩
    simp only [h]
    cases e # r₁ <;> first | exact .lessdef_undef _ | skip
    rename_i x
    change Val.lessdef (.Vfloat (FP64.mul x (Float.of_int (I32.repr 2)))) (.Vfloat (FP64.add x x))
    rw [FP64.mul2_add]
    exact .lessdef_refl _
  · exact ⟨_, rfl, .lessdef_refl _⟩

theorem make_mulfimm_correct_2 (n : Float) (r₁ r₂ : reg) (h : e # r₁ = .Vfloat n) :
    Refines ge sp e m (Val.mulf (e # r₁) (e # r₂)) (make_mulfimm n r₂ r₁ r₂) := by
  unfold make_mulfimm
  split
  · subst n
    refine ⟨_, rfl, ?_⟩
    simp only [h]
    cases e # r₂ <;> first | exact .lessdef_undef _ | skip
    rename_i x
    change Val.lessdef (.Vfloat (FP64.mul (Float.of_int (I32.repr 2)) x)) (.Vfloat (FP64.add x x))
    rw [FP64.mul2_add, FP64.mul_commut _ _ (.inl two_not_nan)]
    exact .lessdef_refl _
  · exact ⟨_, rfl, .lessdef_refl _⟩

theorem make_mulfsimm_correct (n : Float32') (r₁ r₂ : reg) (h : e # r₂ = .Vsingle n) :
    Refines ge sp e m (Val.mulfs (e # r₁) (e # r₂)) (make_mulfsimm n r₁ r₁ r₂) := by
  unfold make_mulfsimm
  split
  · subst n
    refine ⟨_, rfl, ?_⟩
    simp only [h]
    cases e # r₁ <;> first | exact .lessdef_undef _ | skip
    rename_i x
    change Val.lessdef (.Vsingle (FP32.mul x (Float32'.of_int (I32.repr 2)))) (.Vsingle (FP32.add x x))
    rw [FP32.mul2_add]
    exact .lessdef_refl _
  · exact ⟨_, rfl, .lessdef_refl _⟩

theorem make_mulfsimm_correct_2 (n : Float32') (r₁ r₂ : reg) (h : e # r₁ = .Vsingle n) :
    Refines ge sp e m (Val.mulfs (e # r₁) (e # r₂)) (make_mulfsimm n r₂ r₁ r₂) := by
  unfold make_mulfsimm
  split
  · subst n
    refine ⟨_, rfl, ?_⟩
    simp only [h]
    cases e # r₂ <;> first | exact .lessdef_undef _ | skip
    rename_i x
    change Val.lessdef (.Vsingle (FP32.mul (Float32'.of_int (I32.repr 2)) x)) (.Vsingle (FP32.add x x))
    rw [FP32.mul2_add, FP32.mul_commut _ _ (.inl two_not_nan32)]
    exact .lessdef_refl _
  · exact ⟨_, rfl, .lessdef_refl _⟩

theorem make_cast8signed_correct (r : reg) (x : aval) (h : vmatch bc (e # r) x) :
    Refines ge sp e m (Val.sign_ext 8 (e # r)) (make_cast8signed r x) := by
  unfold make_cast8signed
  split
  · refine ⟨e # r, rfl, ?_⟩
    replace h := vmatch_ge (vincl_ge ‹_›) h
    generalize e # r = y at h
    cases h with
    | vmatch_Sgn _ i _ hn hi =>
      simp only [Val.sign_ext]
      rw [(is_sgn_sign_ext _ i hn).1 hi]
      exact .lessdef_refl _
    | vmatch_Sgn_undef => exact .lessdef_undef _
  · exact ⟨_, rfl, .lessdef_refl _⟩

theorem make_cast16signed_correct (r : reg) (x : aval) (h : vmatch bc (e # r) x) :
    Refines ge sp e m (Val.sign_ext 16 (e # r)) (make_cast16signed r x) := by
  unfold make_cast16signed
  split
  · refine ⟨e # r, rfl, ?_⟩
    replace h := vmatch_ge (vincl_ge ‹_›) h
    generalize e # r = y at h
    cases h with
    | vmatch_Sgn _ i _ hn hi =>
      simp only [Val.sign_ext]
      rw [(is_sgn_sign_ext _ i hn).1 hi]
      exact .lessdef_refl _
    | vmatch_Sgn_undef => exact .lessdef_undef _
  · exact ⟨_, rfl, .lessdef_refl _⟩

private theorem mul_int_commut (x y : Int32) : I32.mul x y = I32.mul y x := I32.mul_commut x y

theorem make_mla_mulimm_correct (n₁ : Int32) (r₁ r₂ r₃ : reg) (h : e # r₁ = .Vint n₁) :
    Refines ge sp e m (Val.add (Val.mul (.Vint n₁) (e # r₂)) (e # r₃))
      (make_mla_mulimm n₁ r₁ r₂ r₃) := by
  unfold make_mla_mulimm
  split
  · cases I32.same_if_eq _ _ ‹_›
    refine ⟨e # r₃, rfl, ?_⟩
    rw [Val.mul_commut]
    cases e # r₂ <;> cases e # r₃ <;>
      simp only [Val.mul, Val.add, I32.mul_zero, I32.add_zero_l, Archi.ptr64, Bool.false_eq_true,
        if_false, show POfs.of_int I32.zero = POfs.zero from rfl, POfs.add_zero] <;>
      first | exact .lessdef_undef _ | exact .lessdef_refl _
  · split
    · cases I32.same_if_eq _ _ ‹_›
      refine ⟨_, rfl, ?_⟩
      simp only [List.map]
      rw [Val.mul_commut]
      cases e # r₂ <;> simp only [Val.mul, I32.mul_one] <;>
        first | exact .lessdef_refl _ | (cases e # r₃ <;> exact .lessdef_undef _)
    · refine ⟨_, rfl, ?_⟩
      simp only [List.map, h]
      exact .lessdef_refl _

theorem make_mla_addimm_correct (n₃ : Int32) (r₁ r₂ r₃ : reg) (h : e # r₃ = .Vint n₃) :
    Refines ge sp e m (Val.add (Val.mul (e # r₁) (e # r₂)) (.Vint n₃))
      (make_mla_addimm n₃ r₁ r₂ r₃) := by
  unfold make_mla_addimm
  split
  · cases I32.same_if_eq _ _ ‹_›
    refine ⟨_, rfl, ?_⟩
    simp only [List.map]
    cases e # r₁ <;> cases e # r₂ <;> simp only [Val.mul, Val.add, I32.add_zero] <;>
      first | exact .lessdef_undef _ | exact .lessdef_refl _
  · refine ⟨_, rfl, ?_⟩
    simp only [List.map, h]
    exact .lessdef_refl _

theorem make_mla_bothimm_correct (n₁ n₃ : Int32) (r₁ r₂ r₃ : reg)
    (h₁ : e # r₁ = .Vint n₁) (h₃ : e # r₃ = .Vint n₃) :
    Refines ge sp e m (Val.add (Val.mul (.Vint n₁) (e # r₂)) (.Vint n₃))
      (make_mla_bothimm n₁ n₃ r₁ r₂ r₃) := by
  unfold make_mla_bothimm
  split
  · cases I32.same_if_eq _ _ ‹_›
    refine ⟨_, rfl, ?_⟩
    rw [Val.mul_commut]
    cases e # r₂ <;> simp only [Val.mul, Val.add, I32.mul_zero, I32.add_zero_l] <;>
      first | exact .lessdef_undef _ | exact .lessdef_refl _
  · split
    · cases I32.same_if_eq _ _ ‹_›
      obtain ⟨w, hw, hless⟩ := make_addimm_correct ge sp e m n₃ r₂
      refine ⟨w, hw, ?_⟩
      rw [Val.mul_commut]
      cases hr : e # r₂ <;> simp only [Val.mul, I32.mul_one] <;> rw [hr] at hless <;>
        first | exact hless | exact .lessdef_undef _
    · split
      · cases I32.same_if_eq _ _ ‹_›
        obtain ⟨w, hw, hless⟩ := make_mulimm_correct ge sp e m n₁ r₂ r₁ h₁
        refine ⟨w, hw, ?_⟩
        rw [Val.mul_commut]
        cases hr : e # r₂ <;> simp only [Val.mul, Val.add, I32.add_zero] <;> rw [hr] at hless <;>
          first | exact hless | exact .lessdef_undef _
      · refine ⟨_, rfl, ?_⟩
        simp only [List.map, h₁, h₃]
        exact .lessdef_refl _

end StrengthReduction

/-! ## Whole operators and addressing modes -/

section Dispatcher

variable [CompilerOptions]
variable (bc : block_classification) (ge : RTL.genv)
variable (GENV : genv_match bc ge)
variable (sp : Block) (STACK : bc sp = .BCstack)
variable (ae : AE.t) (e : RTL.regset) (m : Mem)
variable (MATCH : ematch bc e ae)

include MATCH in
private theorem op_strength_reduction_other_refines (op : Operation) (args : List reg)
    (vl : List aval) (v : Val) (hvl : vl = args.map (fun r => AE.get r ae))
    (heval : eval_operation ge (.Vptr sp POfs.zero) op (e ## args) m = some v) :
    Refines ge sp e m v (op_strength_reduction_other op args vl) := by
  fun_cases op_strength_reduction_other op args vl with
  | case1 r₁ r₂ r₃ n₁ v₂ n₃ =>
    obtain ⟨h₁, h₂, h₃⟩ := match₃ MATCH hvl
    change some (Val.add (Val.mul (e # r₁) (e # r₂)) (e # r₃)) = some v at heval
    replace h₁ := int_of h₁
    replace h₃ := int_of h₃
    cases heval
    rw [h₁, h₃]
    exact make_mla_bothimm_correct ge sp e m n₁ n₃ r₁ r₂ r₃ h₁ h₃
  | case2 r₁ r₂ r₃ v₁ n₂ n₃ _ =>
    obtain ⟨h₁, h₂, h₃⟩ := match₃ MATCH hvl
    change some (Val.add (Val.mul (e # r₁) (e # r₂)) (e # r₃)) = some v at heval
    replace h₂ := int_of h₂
    replace h₃ := int_of h₃
    cases heval
    rw [h₂, h₃, Val.mul_commut]
    exact make_mla_bothimm_correct ge sp e m n₂ n₃ r₂ r₁ r₃ h₂ h₃
  | case3 r₁ r₂ r₃ n₁ v₂ v₃ _ =>
    obtain ⟨h₁, h₂, h₃⟩ := match₃ MATCH hvl
    change some (Val.add (Val.mul (e # r₁) (e # r₂)) (e # r₃)) = some v at heval
    replace h₁ := int_of h₁
    cases heval
    rw [h₁]
    exact make_mla_mulimm_correct ge sp e m n₁ r₁ r₂ r₃ h₁
  | case4 r₁ r₂ r₃ v₁ n₂ v₃ _ _ =>
    obtain ⟨h₁, h₂, h₃⟩ := match₃ MATCH hvl
    change some (Val.add (Val.mul (e # r₁) (e # r₂)) (e # r₃)) = some v at heval
    replace h₂ := int_of h₂
    cases heval
    rw [h₂, Val.mul_commut]
    exact make_mla_mulimm_correct ge sp e m n₂ r₂ r₁ r₃ h₂
  | case5 r₁ r₂ r₃ v₁ v₂ n₃ _ _ =>
    obtain ⟨h₁, h₂, h₃⟩ := match₃ MATCH hvl
    change some (Val.add (Val.mul (e # r₁) (e # r₂)) (e # r₃)) = some v at heval
    replace h₃ := int_of h₃
    cases heval
    rw [h₃]
    exact make_mla_addimm_correct ge sp e m n₃ r₁ r₂ r₃ h₃
  | case6 r₁ r₂ v₁ n₂ =>
    obtain ⟨h₁, h₂⟩ := match₂ MATCH hvl
    change some (Val.shl (e # r₁) (e # r₂)) = some v at heval
    replace h₂ := int_of h₂
    cases heval
    rw [h₂]
    exact make_shlimm_correct ge sp e m n₂ r₁ r₂ h₂
  | case7 r₁ r₂ v₁ n₂ =>
    obtain ⟨h₁, h₂⟩ := match₂ MATCH hvl
    change some (Val.shr (e # r₁) (e # r₂)) = some v at heval
    replace h₂ := int_of h₂
    cases heval
    rw [h₂]
    exact make_shrimm_correct ge sp e m n₂ r₁ r₂ h₂
  | case8 r₁ r₂ v₁ n₂ =>
    obtain ⟨h₁, h₂⟩ := match₂ MATCH hvl
    change some (Val.shru (e # r₁) (e # r₂)) = some v at heval
    replace h₂ := int_of h₂
    cases heval
    rw [h₂]
    exact make_shruimm_correct ge sp e m n₂ r₁ r₂ h₂
  | case9 =>
    rename_i c
    change some (Val.of_optbool (eval_condition c (e ## args) m)) = some v at heval
    cases heval
    exact make_cmp_correct bc ge sp ae e m MATCH c args vl hvl
  | case10 c ty r₁ r₂ args x₁ x₂ vl =>
    change some (Val.select (eval_condition c (e ## args) m) (e # r₁) (e # r₂) ty) = some v at heval
    cases heval
    cases hvl
    exact make_select_correct bc ge sp ae e m MATCH c ty r₁ r₂ args _ rfl
  | case11 r₁ r₂ v₁ n₂ =>
    obtain ⟨h₁, h₂⟩ := match₂ MATCH hvl
    change some (Val.mulf (e # r₁) (e # r₂)) = some v at heval
    replace h₂ := float_of h₂
    cases heval
    exact make_mulfimm_correct ge sp e m n₂ r₁ r₂ h₂
  | case12 r₁ r₂ n₁ v₂ _ =>
    obtain ⟨h₁, h₂⟩ := match₂ MATCH hvl
    change some (Val.mulf (e # r₁) (e # r₂)) = some v at heval
    replace h₁ := float_of h₁
    cases heval
    exact make_mulfimm_correct_2 ge sp e m n₁ r₁ r₂ h₁
  | case13 r₁ r₂ v₁ n₂ =>
    obtain ⟨h₁, h₂⟩ := match₂ MATCH hvl
    change some (Val.mulfs (e # r₁) (e # r₂)) = some v at heval
    replace h₂ := single_of h₂
    cases heval
    exact make_mulfsimm_correct ge sp e m n₂ r₁ r₂ h₂
  | case14 r₁ r₂ n₁ v₂ _ =>
    obtain ⟨h₁, h₂⟩ := match₂ MATCH hvl
    change some (Val.mulfs (e # r₁) (e # r₂)) = some v at heval
    replace h₁ := single_of h₁
    cases heval
    exact make_mulfsimm_correct_2 ge sp e m n₁ r₁ r₂ h₁
  | case15 => exact ⟨v, heval, .lessdef_refl _⟩

include MATCH in
private theorem op_strength_reduction_refines (op : Operation) (args : List reg)
    (vl : List aval) (v : Val) (hvl : vl = args.map (fun r => AE.get r ae))
    (heval : eval_operation ge (.Vptr sp POfs.zero) op (e ## args) m = some v) :
    Refines ge sp e m v (op_strength_reduction op args vl) := by
  fun_cases op_strength_reduction op args vl with
  | case1 r₁ v₁ =>
    have h₁ := match₁ MATCH hvl
    change some (Val.sign_ext 8 (e # r₁)) = some v at heval
    cases heval
    exact make_cast8signed_correct bc ge sp e m r₁ v₁ h₁
  | case2 r₁ v₁ =>
    have h₁ := match₁ MATCH hvl
    change some (Val.sign_ext 16 (e # r₁)) = some v at heval
    cases heval
    exact make_cast16signed_correct bc ge sp e m r₁ v₁ h₁
  | case3 r₁ r₂ n₁ v₂ =>
    obtain ⟨h₁, h₂⟩ := match₂ MATCH hvl
    change some (Val.add (e # r₁) (e # r₂)) = some v at heval
    replace h₁ := int_of h₁
    cases heval
    rw [h₁, Val.add_commut]
    exact make_addimm_correct ge sp e m n₁ r₂
  | case4 r₁ r₂ v₁ n₂ =>
    obtain ⟨h₁, h₂⟩ := match₂ MATCH hvl
    change some (Val.add (e # r₁) (e # r₂)) = some v at heval
    replace h₂ := int_of h₂
    cases heval
    rw [h₂]
    exact make_addimm_correct ge sp e m n₂ r₁
  | case5 s r₁ r₂ v₁ n₂ =>
    obtain ⟨h₁, h₂⟩ := match₂ MATCH hvl
    change some (Val.add (e # r₁) (eval_shift s (e # r₂))) = some v at heval
    replace h₂ := int_of h₂
    cases heval
    rw [h₂, static_shift_correct]
    exact make_addimm_correct ge sp e m (static_shift s n₂) r₁
  | case6 r₁ r₂ n₁ v₂ =>
    obtain ⟨h₁, h₂⟩ := match₂ MATCH hvl
    change some (Val.sub (e # r₁) (e # r₂)) = some v at heval
    replace h₁ := int_of h₁
    cases heval
    rw [h₁]
    exact ⟨_, rfl, .lessdef_refl _⟩
  | case7 r₁ r₂ v₁ n₂ =>
    obtain ⟨h₁, h₂⟩ := match₂ MATCH hvl
    change some (Val.sub (e # r₁) (e # r₂)) = some v at heval
    replace h₂ := int_of h₂
    cases heval
    rw [h₂, Val.sub_add_opp]
    exact make_addimm_correct ge sp e m (I32.neg n₂) r₁
  | case8 s r₁ r₂ v₁ n₂ =>
    obtain ⟨h₁, h₂⟩ := match₂ MATCH hvl
    change some (Val.sub (e # r₁) (eval_shift s (e # r₂))) = some v at heval
    replace h₂ := int_of h₂
    cases heval
    rw [h₂, static_shift_correct, Val.sub_add_opp]
    exact make_addimm_correct ge sp e m (I32.neg (static_shift s n₂)) r₁
  | case9 s r₁ r₂ v₁ n₂ =>
    obtain ⟨h₁, h₂⟩ := match₂ MATCH hvl
    change some (Val.sub (eval_shift s (e # r₂)) (e # r₁)) = some v at heval
    replace h₂ := int_of h₂
    cases heval
    rw [h₂, static_shift_correct]
    exact ⟨_, rfl, .lessdef_refl _⟩
  | case10 r₁ r₂ n₁ v₂ =>
    obtain ⟨h₁, h₂⟩ := match₂ MATCH hvl
    change some (Val.mul (e # r₁) (e # r₂)) = some v at heval
    replace h₁ := int_of h₁
    cases heval
    rw [h₁, Val.mul_commut]
    exact make_mulimm_correct ge sp e m n₁ r₂ r₁ h₁
  | case11 r₁ r₂ v₁ n₂ =>
    obtain ⟨h₁, h₂⟩ := match₂ MATCH hvl
    change some (Val.mul (e # r₁) (e # r₂)) = some v at heval
    replace h₂ := int_of h₂
    cases heval
    rw [h₂]
    exact make_mulimm_correct ge sp e m n₂ r₁ r₂ h₂
  | case12 r₁ r₂ v₁ n₂ =>
    obtain ⟨h₁, h₂⟩ := match₂ MATCH hvl
    change Val.divs (e # r₁) (e # r₂) = some v at heval
    replace h₂ := int_of h₂
    exact make_divimm_correct ge sp e m n₂ r₁ r₂ v heval h₂
  | case13 r₁ r₂ v₁ n₂ =>
    obtain ⟨h₁, h₂⟩ := match₂ MATCH hvl
    change Val.divu (e # r₁) (e # r₂) = some v at heval
    replace h₂ := int_of h₂
    exact make_divuimm_correct ge sp e m n₂ r₁ r₂ v heval h₂
  | case14 r₁ r₂ n₁ v₂ =>
    obtain ⟨h₁, h₂⟩ := match₂ MATCH hvl
    change some (Val.and (e # r₁) (e # r₂)) = some v at heval
    replace h₁ := int_of h₁
    cases heval
    rw [h₁, Val.and_commut]
    exact make_andimm_correct bc ge sp e m n₁ r₂ v₂ h₂
  | case15 r₁ r₂ v₁ n₂ =>
    obtain ⟨h₁, h₂⟩ := match₂ MATCH hvl
    change some (Val.and (e # r₁) (e # r₂)) = some v at heval
    replace h₂ := int_of h₂
    cases heval
    rw [h₂]
    exact make_andimm_correct bc ge sp e m n₂ r₁ v₁ h₁
  | case16 s r₁ r₂ v₁ n₂ =>
    obtain ⟨h₁, h₂⟩ := match₂ MATCH hvl
    change some (Val.and (e # r₁) (eval_shift s (e # r₂))) = some v at heval
    replace h₂ := int_of h₂
    cases heval
    rw [h₂, static_shift_correct]
    exact make_andimm_correct bc ge sp e m (static_shift s n₂) r₁ v₁ h₁
  | case17 r₁ r₂ n₁ v₂ =>
    obtain ⟨h₁, h₂⟩ := match₂ MATCH hvl
    change some (Val.or (e # r₁) (e # r₂)) = some v at heval
    replace h₁ := int_of h₁
    cases heval
    rw [h₁, Val.or_commut]
    exact make_orimm_correct ge sp e m n₁ r₂
  | case18 r₁ r₂ v₁ n₂ =>
    obtain ⟨h₁, h₂⟩ := match₂ MATCH hvl
    change some (Val.or (e # r₁) (e # r₂)) = some v at heval
    replace h₂ := int_of h₂
    cases heval
    rw [h₂]
    exact make_orimm_correct ge sp e m n₂ r₁
  | case19 s r₁ r₂ v₁ n₂ =>
    obtain ⟨h₁, h₂⟩ := match₂ MATCH hvl
    change some (Val.or (e # r₁) (eval_shift s (e # r₂))) = some v at heval
    replace h₂ := int_of h₂
    cases heval
    rw [h₂, static_shift_correct]
    exact make_orimm_correct ge sp e m (static_shift s n₂) r₁
  | case20 r₁ r₂ n₁ v₂ =>
    obtain ⟨h₁, h₂⟩ := match₂ MATCH hvl
    change some (Val.xor (e # r₁) (e # r₂)) = some v at heval
    replace h₁ := int_of h₁
    cases heval
    rw [h₁, Val.xor_commut]
    exact make_xorimm_correct ge sp e m n₁ r₂
  | case21 r₁ r₂ v₁ n₂ =>
    obtain ⟨h₁, h₂⟩ := match₂ MATCH hvl
    change some (Val.xor (e # r₁) (e # r₂)) = some v at heval
    replace h₂ := int_of h₂
    cases heval
    rw [h₂]
    exact make_xorimm_correct ge sp e m n₂ r₁
  | case22 s r₁ r₂ v₁ n₂ =>
    obtain ⟨h₁, h₂⟩ := match₂ MATCH hvl
    change some (Val.xor (e # r₁) (eval_shift s (e # r₂))) = some v at heval
    replace h₂ := int_of h₂
    cases heval
    rw [h₂, static_shift_correct]
    exact make_xorimm_correct ge sp e m (static_shift s n₂) r₁
  | case23 r₁ r₂ v₁ n₂ =>
    obtain ⟨h₁, h₂⟩ := match₂ MATCH hvl
    change some (Val.and (e # r₁) (Val.notint (e # r₂))) = some v at heval
    replace h₂ := int_of h₂
    cases heval
    rw [h₂]
    exact make_andimm_correct bc ge sp e m (I32.not n₂) r₁ v₁ h₁
  | case24 s r₁ r₂ v₁ n₂ =>
    obtain ⟨h₁, h₂⟩ := match₂ MATCH hvl
    change some (Val.and (e # r₁) (Val.notint (eval_shift s (e # r₂)))) = some v at heval
    replace h₂ := int_of h₂
    cases heval
    rw [h₂, static_shift_correct]
    exact make_andimm_correct bc ge sp e m (I32.not (static_shift s n₂)) r₁ v₁ h₁
  | case25 => exact op_strength_reduction_other_refines bc ge sp ae e m MATCH op args vl v hvl heval

include GENV STACK MATCH in
/-- `ConstpropOpproof.op_strength_reduction_correct`. -/
theorem op_strength_reduction_correct
    (op : Operation) (args : List reg) (vl : List aval) (v : Val)
    (hvl : vl = args.map (fun r => AE.get r ae))
    (heval : eval_operation ge (.Vptr sp POfs.zero) op (e ## args) m = some v) :
    let (op', args') := op_strength_reduction op args vl
    ∃ w, eval_operation ge (.Vptr sp POfs.zero) op' (e ## args') m = some w ∧
      Val.lessdef v w :=
  have _ := GENV
  have _ := STACK
  op_strength_reduction_refines bc ge sp ae e m MATCH op args vl v hvl heval

omit [CompilerOptions] in
private theorem add_int {v : Val} {b : Block} {n₁ : Ptrofs} (h : Val.lessdef v (.Vptr b n₁))
    (n : Int32) :
    Val.lessdef (Val.add v (.Vint n)) (.Vptr b (POfs.add n₁ (POfs.of_int n))) := by
  cases h
  · exact .lessdef_refl _
  · exact .lessdef_undef _

omit [CompilerOptions] in
private theorem stack_address (ofs : Ptrofs) :
    eval_addressing ge (.Vptr sp POfs.zero) (.Ainstack ofs) [] = some (.Vptr sp ofs) := by
  change some (Val.Vptr sp (POfs.add POfs.zero ofs)) = _
  rw [POfs.add_commut, POfs.add_zero]

include GENV STACK MATCH in
/-- `ConstpropOpproof.addr_strength_reduction_correct`. -/
theorem addr_strength_reduction_correct
    (addr : Addressing) (args : List reg) (vl : List aval) (res : Val)
    (hvl : vl = args.map (fun r => AE.get r ae))
    (heval : eval_addressing ge (.Vptr sp POfs.zero) addr (e ## args) = some res) :
    let (addr', args') := addr_strength_reduction addr args vl
    ∃ res', eval_addressing ge (.Vptr sp POfs.zero) addr' (e ## args') = some res' ∧
      Val.lessdef res res' := by
  have _ := GENV
  fun_cases addr_strength_reduction addr args vl with
  | case1 r₁ r₂ n₁ n₂ =>
    obtain ⟨h₁, h₂⟩ := match₂ MATCH hvl
    replace h₁ := vmatch_ptr_stk h₁ STACK
    change some (Val.add (e # r₁) (e # r₂)) = some res at heval
    cases heval
    refine ⟨_, stack_address ge sp _, ?_⟩
    rw [int_of h₂]
    exact add_int h₁ n₂
  | case2 r₁ r₂ n₁ n₂ =>
    obtain ⟨h₁, h₂⟩ := match₂ MATCH hvl
    replace h₂ := vmatch_ptr_stk h₂ STACK
    change some (Val.add (e # r₁) (e # r₂)) = some res at heval
    cases heval
    refine ⟨_, stack_address ge sp _, ?_⟩
    rw [int_of h₁, Val.add_commut, POfs.add_commut]
    exact add_int h₂ n₁
  | case3 r₁ r₂ n₁ v₂ =>
    obtain ⟨h₁, h₂⟩ := match₂ MATCH hvl
    change some (Val.add (e # r₁) (e # r₂)) = some res at heval
    cases heval
    refine ⟨_, rfl, ?_⟩
    rw [int_of h₁, Val.add_commut]
    exact .lessdef_refl _
  | case4 r₁ r₂ v₁ n₂ =>
    obtain ⟨h₁, h₂⟩ := match₂ MATCH hvl
    change some (Val.add (e # r₁) (e # r₂)) = some res at heval
    cases heval
    refine ⟨_, rfl, ?_⟩
    rw [int_of h₂]
    exact .lessdef_refl _
  | case5 s r₁ r₂ n₁ n₂ =>
    obtain ⟨h₁, h₂⟩ := match₂ MATCH hvl
    replace h₁ := vmatch_ptr_stk h₁ STACK
    change some (Val.add (e # r₁) (eval_shift s (e # r₂))) = some res at heval
    cases heval
    refine ⟨_, stack_address ge sp _, ?_⟩
    rw [int_of h₂, static_shift_correct]
    exact add_int h₁ _
  | case6 s r₁ r₂ v₁ n₂ =>
    obtain ⟨h₁, h₂⟩ := match₂ MATCH hvl
    change some (Val.add (e # r₁) (eval_shift s (e # r₂))) = some res at heval
    cases heval
    refine ⟨_, rfl, ?_⟩
    rw [int_of h₂, static_shift_correct]
    exact .lessdef_refl _
  | case7 n r₁ n₁ =>
    have h₁ := vmatch_ptr_stk (match₁ MATCH hvl) STACK
    change some (Val.add (e # r₁) (.Vint n)) = some res at heval
    cases heval
    exact ⟨_, stack_address ge sp _, add_int h₁ n⟩
  | case8 => exact ⟨res, heval, .lessdef_refl _⟩

end Dispatcher

end ConstpropOpproof
end LCC.ARM.Upper
