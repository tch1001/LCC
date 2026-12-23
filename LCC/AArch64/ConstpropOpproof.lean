/-
  Port of aarch64/ConstpropOpproof.v: strength reduction preserves the
  values of operators, conditions and addressing modes, up to `Val.lessdef`.
-/
import LCC.AArch64.ConstpropOp
import LCC.AArch64.FloatAlgebra
import LCC.AArch64.Shifts

namespace LCC.AArch64
namespace ConstpropOpproof

open ValueDomain ValueAOp ConstpropOp

/-! ## Shifts and extensions of constants -/

theorem static_shift_correct (s : Shift) (n : Int32) (a : Amount32) :
    eval_shift s (.Vint n) a = .Vint (static_shift s n a) := by
  have h : I32.ltu a.val I32.iwordsize = true :=
    i32_ltu_wordsize.mpr a.property
  cases s <;> simp [eval_shift, static_shift, Val.shl, Val.shru, Val.shr, Val.ror, h]

theorem static_shiftl_correct (s : Shift) (n : Int64) (a : Amount64) :
    eval_shiftl s (.Vlong n) a = .Vlong (static_shiftl s n a) := by
  have h : I32.ltu a.val I64.iwordsize' = true :=
    i64_ltu_wordsize.mpr a.property
  cases s <;> simp [eval_shiftl, static_shiftl, Val.shll, Val.shrlu, Val.shrl, Val.rorl, h]

theorem static_extend_correct (x : Extension) (n : Int32) (a : Amount64) :
    eval_extend x (.Vint n) a = .Vlong (static_extend x n a) := by
  have h : I32.ltu a.val I64.iwordsize' = true :=
    i64_ltu_wordsize.mpr a.property
  cases x <;> simp [eval_extend, static_extend, Val.shll, Val.longofint, Val.longofintu, h]

theorem shll_correct (n : Int64) (a : Amount64) :
    Val.shll (.Vlong n) (.Vint a.val) = .Vlong (I64.shl' n a.val) :=
  static_shiftl_correct .Slsl n a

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
theorem long_of {v : Val} {n : Int64} (h : vmatch bc v (.L n)) : v = .Vlong n := by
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
  · cases hconst; cases hmatch; exact ⟨_, rfl, .lessdef_refl _⟩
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
       try replace h₁ := long_of h₁
       try replace h₂ := long_of h₂
       try replace h₁ := float_of h₁
       try replace h₂ := float_of h₂
       try replace h₁ := single_of h₁
       try replace h₂ := single_of h₂
       try subst_vars
       simp only [List.map, eval_condition, h₁, h₂, static_shift_correct, static_shiftl_correct,
         Val.swap_cmp_bool, Val.swap_cmpu_bool, Val.swap_cmpl_bool, Val.swap_cmplu_bool,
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
    refine ⟨_, rfl, ?_⟩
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
private theorem ltu_zero_64 : I32.ltu I32.zero I64.iwordsize' = true := by decide

theorem make_shlimm_correct (n : Int32) (r₁ r₂ : reg) (h : e # r₂ = .Vint n) :
    Refines ge sp e m (Val.shl (e # r₁) (.Vint n)) (make_shlimm n r₁ r₂) := by
  unfold make_shlimm
  split
  · cases I32.same_if_eq _ _ ‹_›
    refine ⟨e # r₁, rfl, ?_⟩
    by_value (e # r₁) using [Val.shl, I32.shl_zero, ltu_zero_32]
  · split
    · refine ⟨_, rfl, ?_⟩
      simp only [eval_shift, mk_amount32_eq n (i32_ltu_wordsize.mp ‹_›)]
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
      simp only [eval_shift, mk_amount32_eq n (i32_ltu_wordsize.mp ‹_›)]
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
      simp only [eval_shift, mk_amount32_eq n (i32_ltu_wordsize.mp ‹_›)]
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
          mk_amount32_eq l (i32_ltu_wordsize.mp (I32.is_power2_range n l hp))]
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
        mk_amount32_eq l (i32_ltu_wordsize.mp (I32.is_power2_range n l hp))]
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
  · exact ⟨_, rfl, .lessdef_refl _⟩

theorem make_addlimm_correct (n : Int64) (r : reg) :
    Refines ge sp e m (Val.addl (e # r) (.Vlong n)) (make_addlimm n r) := by
  unfold make_addlimm
  split
  · cases I64.same_if_eq _ _ ‹_›
    refine ⟨e # r, rfl, ?_⟩
    cases e # r <;> simp [Val.addl, I64.add_zero] <;>
      first
        | exact .lessdef_undef _
        | exact .lessdef_refl _
        | (rw [show POfs.of_int64 I64.zero = POfs.zero from rfl, POfs.add_zero]
           exact .lessdef_refl _)
  · exact ⟨_, rfl, .lessdef_refl _⟩

theorem make_shllimm_correct (n : Int32) (r₁ r₂ : reg) (h : e # r₂ = .Vint n) :
    Refines ge sp e m (Val.shll (e # r₁) (.Vint n)) (make_shllimm n r₁ r₂) := by
  unfold make_shllimm
  split
  · cases I32.same_if_eq _ _ ‹_›
    refine ⟨e # r₁, rfl, ?_⟩
    by_value (e # r₁) using [Val.shll, I64.shl'_zero, ltu_zero_64]
  · split
    · refine ⟨_, rfl, ?_⟩
      simp only [eval_shiftl, mk_amount64_eq n (i64_ltu_wordsize.mp ‹_›)]
      exact .lessdef_refl _
    · refine ⟨_, rfl, ?_⟩
      simp only [h]
      exact .lessdef_refl _

theorem make_shrlimm_correct (n : Int32) (r₁ r₂ : reg) (h : e # r₂ = .Vint n) :
    Refines ge sp e m (Val.shrl (e # r₁) (.Vint n)) (make_shrlimm n r₁ r₂) := by
  unfold make_shrlimm
  split
  · cases I32.same_if_eq _ _ ‹_›
    refine ⟨e # r₁, rfl, ?_⟩
    by_value (e # r₁) using [Val.shrl, I64.shr'_zero, ltu_zero_64]
  · split
    · refine ⟨_, rfl, ?_⟩
      simp only [eval_shiftl, mk_amount64_eq n (i64_ltu_wordsize.mp ‹_›)]
      exact .lessdef_refl _
    · refine ⟨_, rfl, ?_⟩
      simp only [h]
      exact .lessdef_refl _

theorem make_shrluimm_correct (n : Int32) (r₁ r₂ : reg) (h : e # r₂ = .Vint n) :
    Refines ge sp e m (Val.shrlu (e # r₁) (.Vint n)) (make_shrluimm n r₁ r₂) := by
  unfold make_shrluimm
  split
  · cases I32.same_if_eq _ _ ‹_›
    refine ⟨e # r₁, rfl, ?_⟩
    by_value (e # r₁) using [Val.shrlu, I64.shru'_zero, ltu_zero_64]
  · split
    · refine ⟨_, rfl, ?_⟩
      simp only [eval_shiftl, mk_amount64_eq n (i64_ltu_wordsize.mp ‹_›)]
      exact .lessdef_refl _
    · refine ⟨_, rfl, ?_⟩
      simp only [h]
      exact .lessdef_refl _

theorem make_mullimm_correct (n : Int64) (r₁ r₂ : reg) (h : e # r₂ = .Vlong n) :
    Refines ge sp e m (Val.mull (e # r₁) (.Vlong n)) (make_mullimm n r₁ r₂) := by
  unfold make_mullimm
  split
  · cases I64.same_if_eq _ _ ‹_›
    refine ⟨_, rfl, ?_⟩
    by_value (e # r₁) using [Val.mull, I64.mul_zero]
  · split
    · cases I64.same_if_eq _ _ ‹_›
      refine ⟨e # r₁, rfl, ?_⟩
      by_value (e # r₁) using [Val.mull, I64.mul_one]
    · split
      · rename_i l hp
        have hl := I64.is_power2'_range n l hp
        refine ⟨_, rfl, ?_⟩
        simp only [eval_shiftl, mk_amount64_eq l (i64_ltu_wordsize.mp hl)]
        by_value (e # r₁) using [Val.mull, Val.shll, hl, I64.mul_pow2' _ n l hp]
      · refine ⟨_, rfl, ?_⟩
        simp only [h]
        exact .lessdef_refl _

theorem make_divlimm_correct (n : Int64) (r₁ r₂ : reg) (v : Val)
    (hdiv : Val.divls (e # r₁) (e # r₂) = some v) (h : e # r₂ = .Vlong n) :
    Refines ge sp e m v (make_divlimm n r₁ r₂) := by
  unfold make_divlimm
  split
  · split
    · refine ⟨v, ?_, .lessdef_refl _⟩
      exact Val.divls_pow2 (e # r₁) n _ v ‹_› ‹_› (h ▸ hdiv)
    · exact ⟨v, hdiv, .lessdef_refl _⟩
  · exact ⟨v, hdiv, .lessdef_refl _⟩

theorem make_divluimm_correct (n : Int64) (r₁ r₂ : reg) (v : Val)
    (hdiv : Val.divlu (e # r₁) (e # r₂) = some v) (h : e # r₂ = .Vlong n) :
    Refines ge sp e m v (make_divluimm n r₁ r₂) := by
  unfold make_divluimm
  split
  · rename_i l hp
    refine ⟨_, rfl, ?_⟩
    simp only [eval_shiftl,
      mk_amount64_eq l (i64_ltu_wordsize.mp (I64.is_power2'_range n l hp))]
    rw [Val.divlu_pow2 (e # r₁) n l v hp (h ▸ hdiv)]
    exact .lessdef_refl _
  · exact ⟨v, hdiv, .lessdef_refl _⟩

theorem make_andlimm_correct (n : Int64) (r : reg) (x : aval) :
    Refines ge sp e m (Val.andl (e # r) (.Vlong n)) (make_andlimm n r x) := by
  unfold make_andlimm
  split
  · cases I64.same_if_eq _ _ ‹_›
    refine ⟨_, rfl, ?_⟩
    by_value (e # r) using [Val.andl, i64_and_zero]
  · split
    · cases I64.same_if_eq _ _ ‹_›
      refine ⟨e # r, rfl, ?_⟩
      by_value (e # r) using [Val.andl, i64_and_mone]
    · exact ⟨_, rfl, .lessdef_refl _⟩

theorem make_orlimm_correct (n : Int64) (r : reg) :
    Refines ge sp e m (Val.orl (e # r) (.Vlong n)) (make_orlimm n r) := by
  unfold make_orlimm
  split
  · cases I64.same_if_eq _ _ ‹_›
    refine ⟨e # r, rfl, ?_⟩
    by_value (e # r) using [Val.orl, i64_or_zero]
  · split
    · cases I64.same_if_eq _ _ ‹_›
      refine ⟨_, rfl, ?_⟩
      by_value (e # r) using [Val.orl, i64_or_mone]
    · exact ⟨_, rfl, .lessdef_refl _⟩

theorem make_xorlimm_correct (n : Int64) (r : reg) :
    Refines ge sp e m (Val.xorl (e # r) (.Vlong n)) (make_xorlimm n r) := by
  unfold make_xorlimm
  split
  · cases I64.same_if_eq _ _ ‹_›
    refine ⟨e # r, rfl, ?_⟩
    by_value (e # r) using [Val.xorl, i64_xor_zero]
  · exact ⟨_, rfl, .lessdef_refl _⟩

private theorem two_not_nan : (Float.of_int (I32.repr 2)).is_nan = false := by decide +kernel
private theorem two_not_nan32 : (Float32'.of_int (I32.repr 2)).is_nan = false := by
  decide +kernel

theorem make_mulfimm_correct (n : Float) (r₁ r₂ : reg) (h : e # r₂ = .Vfloat n) :
    Refines ge sp e m (FP64.lift FP64.mul (e # r₁) (e # r₂)) (make_mulfimm n r₁ r₁ r₂) := by
  unfold make_mulfimm
  split
  · subst n
    refine ⟨_, rfl, ?_⟩
    simp only [h]
    cases e # r₁ <;> first | exact .lessdef_undef _ | skip
    simp only [FP64.lift]
    rw [FP64.mul2_add]
    exact .lessdef_refl _
  · exact ⟨_, rfl, .lessdef_refl _⟩

theorem make_mulfimm_correct_2 (n : Float) (r₁ r₂ : reg) (h : e # r₁ = .Vfloat n) :
    Refines ge sp e m (FP64.lift FP64.mul (e # r₁) (e # r₂)) (make_mulfimm n r₂ r₁ r₂) := by
  unfold make_mulfimm
  split
  · subst n
    refine ⟨_, rfl, ?_⟩
    simp only [h]
    cases e # r₂ <;> first | exact .lessdef_undef _ | skip
    simp only [FP64.lift]
    rw [FP64.mul2_add, FP64.mul_commut _ _ (.inl two_not_nan)]
    exact .lessdef_refl _
  · exact ⟨_, rfl, .lessdef_refl _⟩

theorem make_mulfsimm_correct (n : Float32') (r₁ r₂ : reg) (h : e # r₂ = .Vsingle n) :
    Refines ge sp e m (FP32.lift FP32.mul (e # r₁) (e # r₂)) (make_mulfsimm n r₁ r₁ r₂) := by
  unfold make_mulfsimm
  split
  · subst n
    refine ⟨_, rfl, ?_⟩
    simp only [h]
    cases e # r₁ <;> first | exact .lessdef_undef _ | skip
    simp only [FP32.lift]
    rw [FP32.mul2_add]
    exact .lessdef_refl _
  · exact ⟨_, rfl, .lessdef_refl _⟩

theorem make_mulfsimm_correct_2 (n : Float32') (r₁ r₂ : reg) (h : e # r₁ = .Vsingle n) :
    Refines ge sp e m (FP32.lift FP32.mul (e # r₁) (e # r₂)) (make_mulfsimm n r₂ r₁ r₂) := by
  unfold make_mulfsimm
  split
  · subst n
    refine ⟨_, rfl, ?_⟩
    simp only [h]
    cases e # r₂ <;> first | exact .lessdef_undef _ | skip
    simp only [FP32.lift]
    rw [FP32.mul2_add, FP32.mul_commut _ _ (.inl two_not_nan32)]
    exact .lessdef_refl _
  · exact ⟨_, rfl, .lessdef_refl _⟩

theorem make_zext_correct (s : Int) (r : reg) (x : aval) (h : vmatch bc (e # r) x) :
    Refines ge sp e m (Val.zero_ext s.toNat (e # r)) (make_zext s r x) := by
  unfold make_zext
  split
  · refine ⟨e # r, rfl, ?_⟩
    replace h := vmatch_ge (vincl_ge ‹_›) h
    generalize e # r = y at h
    cases h with
    | vmatch_Uns _ i _ hi =>
      simp only [Val.zero_ext]
      rw [(is_uns_zero_ext _ i).1 hi]
      exact .lessdef_refl _
    | vmatch_Uns_undef => exact .lessdef_undef _
  · exact ⟨_, rfl, .lessdef_refl _⟩

theorem make_sext_correct (s : Int) (r : reg) (x : aval) (h : vmatch bc (e # r) x) :
    Refines ge sp e m (Val.sign_ext s.toNat (e # r)) (make_sext s r x) := by
  unfold make_sext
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
private theorem op_strength_reduction_long_refines (op : Operation) (args : List reg)
    (vl : List aval) (v : Val) (hvl : vl = args.map (fun r => AE.get r ae))
    (heval : eval_operation ge (.Vptr sp POfs.zero) op (e ## args) m = some v) :
    Refines ge sp e m v (op_strength_reduction_long op args vl) := by
  fun_cases op_strength_reduction_long op args vl with
  | case1 r₁ r₂ n₁ v₂ =>
    obtain ⟨h₁, h₂⟩ := match₂ MATCH hvl
    change some (Val.addl (e # r₁) (e # r₂)) = some v at heval
    replace h₁ := long_of h₁
    cases heval
    rw [h₁, Val.addl_commut]
    exact make_addlimm_correct ge sp e m n₁ r₂
  | case2 r₁ r₂ v₁ n₂ =>
    obtain ⟨h₁, h₂⟩ := match₂ MATCH hvl
    change some (Val.addl (e # r₁) (e # r₂)) = some v at heval
    replace h₂ := long_of h₂
    cases heval
    rw [h₂]
    exact make_addlimm_correct ge sp e m n₂ r₁
  | case3 s a r₁ r₂ v₁ n₂ =>
    obtain ⟨h₁, h₂⟩ := match₂ MATCH hvl
    change some (Val.addl (e # r₁) (eval_shiftl s (e # r₂) a)) = some v at heval
    replace h₂ := long_of h₂
    cases heval
    rw [h₂, static_shiftl_correct]
    exact make_addlimm_correct ge sp e m (static_shiftl s n₂ a) r₁
  | case4 x a r₁ r₂ v₁ n₂ =>
    obtain ⟨h₁, h₂⟩ := match₂ MATCH hvl
    change some (Val.addl (e # r₁) (eval_extend x (e # r₂) a)) = some v at heval
    replace h₂ := int_of h₂
    cases heval
    rw [h₂, static_extend_correct]
    exact make_addlimm_correct ge sp e m (static_extend x n₂ a) r₁
  | case5 r₁ r₂ v₁ n₂ =>
    obtain ⟨h₁, h₂⟩ := match₂ MATCH hvl
    change some (Val.subl (e # r₁) (e # r₂)) = some v at heval
    replace h₂ := long_of h₂
    cases heval
    rw [h₂, Val.subl_addl_opp]
    exact make_addlimm_correct ge sp e m (I64.neg n₂) r₁
  | case6 s a r₁ r₂ v₁ n₂ =>
    obtain ⟨h₁, h₂⟩ := match₂ MATCH hvl
    change some (Val.subl (e # r₁) (eval_shiftl s (e # r₂) a)) = some v at heval
    replace h₂ := long_of h₂
    cases heval
    rw [h₂, static_shiftl_correct, Val.subl_addl_opp]
    exact make_addlimm_correct ge sp e m (I64.neg (static_shiftl s n₂ a)) r₁
  | case7 x a r₁ r₂ v₁ n₂ =>
    obtain ⟨h₁, h₂⟩ := match₂ MATCH hvl
    change some (Val.subl (e # r₁) (eval_extend x (e # r₂) a)) = some v at heval
    replace h₂ := int_of h₂
    cases heval
    rw [h₂, static_extend_correct, Val.subl_addl_opp]
    exact make_addlimm_correct ge sp e m (I64.neg (static_extend x n₂ a)) r₁
  | case8 r₁ r₂ n₁ v₂ =>
    obtain ⟨h₁, h₂⟩ := match₂ MATCH hvl
    change some (Val.mull (e # r₁) (e # r₂)) = some v at heval
    replace h₁ := long_of h₁
    cases heval
    rw [h₁, Val.mull_commut]
    exact make_mullimm_correct ge sp e m n₁ r₂ r₁ h₁
  | case9 r₁ r₂ v₁ n₂ =>
    obtain ⟨h₁, h₂⟩ := match₂ MATCH hvl
    change some (Val.mull (e # r₁) (e # r₂)) = some v at heval
    replace h₂ := long_of h₂
    cases heval
    rw [h₂]
    exact make_mullimm_correct ge sp e m n₂ r₁ r₂ h₂
  | case10 r₁ r₂ v₁ n₂ =>
    obtain ⟨h₁, h₂⟩ := match₂ MATCH hvl
    change Val.divls (e # r₁) (e # r₂) = some v at heval
    replace h₂ := long_of h₂
    exact make_divlimm_correct ge sp e m n₂ r₁ r₂ v heval h₂
  | case11 r₁ r₂ v₁ n₂ =>
    obtain ⟨h₁, h₂⟩ := match₂ MATCH hvl
    change Val.divlu (e # r₁) (e # r₂) = some v at heval
    replace h₂ := long_of h₂
    exact make_divluimm_correct ge sp e m n₂ r₁ r₂ v heval h₂
  | case12 r₁ r₂ n₁ v₂ =>
    obtain ⟨h₁, h₂⟩ := match₂ MATCH hvl
    change some (Val.andl (e # r₁) (e # r₂)) = some v at heval
    replace h₁ := long_of h₁
    cases heval
    rw [h₁, Val.andl_commut]
    exact make_andlimm_correct ge sp e m n₁ r₂ v₂
  | case13 r₁ r₂ v₁ n₂ =>
    obtain ⟨h₁, h₂⟩ := match₂ MATCH hvl
    change some (Val.andl (e # r₁) (e # r₂)) = some v at heval
    replace h₂ := long_of h₂
    cases heval
    rw [h₂]
    exact make_andlimm_correct ge sp e m n₂ r₁ v₁
  | case14 s a r₁ r₂ v₁ n₂ =>
    obtain ⟨h₁, h₂⟩ := match₂ MATCH hvl
    change some (Val.andl (e # r₁) (eval_shiftl s (e # r₂) a)) = some v at heval
    replace h₂ := long_of h₂
    cases heval
    rw [h₂, static_shiftl_correct]
    exact make_andlimm_correct ge sp e m (static_shiftl s n₂ a) r₁ v₁
  | case15 n r₁ v₁ =>
    have h₁ := match₁ MATCH hvl
    change some (Val.andl (e # r₁) (.Vlong n)) = some v at heval
    cases heval
    exact make_andlimm_correct ge sp e m n r₁ v₁
  | case16 r₁ r₂ n₁ v₂ =>
    obtain ⟨h₁, h₂⟩ := match₂ MATCH hvl
    change some (Val.orl (e # r₁) (e # r₂)) = some v at heval
    replace h₁ := long_of h₁
    cases heval
    rw [h₁, Val.orl_commut]
    exact make_orlimm_correct ge sp e m n₁ r₂
  | case17 r₁ r₂ v₁ n₂ =>
    obtain ⟨h₁, h₂⟩ := match₂ MATCH hvl
    change some (Val.orl (e # r₁) (e # r₂)) = some v at heval
    replace h₂ := long_of h₂
    cases heval
    rw [h₂]
    exact make_orlimm_correct ge sp e m n₂ r₁
  | case18 s a r₁ r₂ v₁ n₂ =>
    obtain ⟨h₁, h₂⟩ := match₂ MATCH hvl
    change some (Val.orl (e # r₁) (eval_shiftl s (e # r₂) a)) = some v at heval
    replace h₂ := long_of h₂
    cases heval
    rw [h₂, static_shiftl_correct]
    exact make_orlimm_correct ge sp e m (static_shiftl s n₂ a) r₁
  | case19 r₁ r₂ n₁ v₂ =>
    obtain ⟨h₁, h₂⟩ := match₂ MATCH hvl
    change some (Val.xorl (e # r₁) (e # r₂)) = some v at heval
    replace h₁ := long_of h₁
    cases heval
    rw [h₁, Val.xorl_commut]
    exact make_xorlimm_correct ge sp e m n₁ r₂
  | case20 r₁ r₂ v₁ n₂ =>
    obtain ⟨h₁, h₂⟩ := match₂ MATCH hvl
    change some (Val.xorl (e # r₁) (e # r₂)) = some v at heval
    replace h₂ := long_of h₂
    cases heval
    rw [h₂]
    exact make_xorlimm_correct ge sp e m n₂ r₁
  | case21 s a r₁ r₂ v₁ n₂ =>
    obtain ⟨h₁, h₂⟩ := match₂ MATCH hvl
    change some (Val.xorl (e # r₁) (eval_shiftl s (e # r₂) a)) = some v at heval
    replace h₂ := long_of h₂
    cases heval
    rw [h₂, static_shiftl_correct]
    exact make_xorlimm_correct ge sp e m (static_shiftl s n₂ a) r₁
  | case22 r₁ r₂ v₁ n₂ =>
    obtain ⟨h₁, h₂⟩ := match₂ MATCH hvl
    change some (Val.andl (e # r₁) (Val.notl (e # r₂))) = some v at heval
    replace h₂ := long_of h₂
    cases heval
    rw [h₂]
    exact make_andlimm_correct ge sp e m (I64.not n₂) r₁ v₁
  | case23 s a r₁ r₂ v₁ n₂ =>
    obtain ⟨h₁, h₂⟩ := match₂ MATCH hvl
    change some (Val.andl (e # r₁) (Val.notl (eval_shiftl s (e # r₂) a))) = some v at heval
    replace h₂ := long_of h₂
    cases heval
    rw [h₂, static_shiftl_correct]
    exact make_andlimm_correct ge sp e m (I64.not (static_shiftl s n₂ a)) r₁ v₁
  | case24 r₁ r₂ v₁ n₂ =>
    obtain ⟨h₁, h₂⟩ := match₂ MATCH hvl
    change some (Val.orl (e # r₁) (Val.notl (e # r₂))) = some v at heval
    replace h₂ := long_of h₂
    cases heval
    rw [h₂]
    exact make_orlimm_correct ge sp e m (I64.not n₂) r₁
  | case25 s a r₁ r₂ v₁ n₂ =>
    obtain ⟨h₁, h₂⟩ := match₂ MATCH hvl
    change some (Val.orl (e # r₁) (Val.notl (eval_shiftl s (e # r₂) a))) = some v at heval
    replace h₂ := long_of h₂
    cases heval
    rw [h₂, static_shiftl_correct]
    exact make_orlimm_correct ge sp e m (I64.not (static_shiftl s n₂ a)) r₁
  | case26 r₁ r₂ v₁ n₂ =>
    obtain ⟨h₁, h₂⟩ := match₂ MATCH hvl
    change some (Val.xorl (e # r₁) (Val.notl (e # r₂))) = some v at heval
    replace h₂ := long_of h₂
    cases heval
    rw [h₂]
    exact make_xorlimm_correct ge sp e m (I64.not n₂) r₁
  | case27 s a r₁ r₂ v₁ n₂ =>
    obtain ⟨h₁, h₂⟩ := match₂ MATCH hvl
    change some (Val.xorl (e # r₁) (Val.notl (eval_shiftl s (e # r₂) a))) = some v at heval
    replace h₂ := long_of h₂
    cases heval
    rw [h₂, static_shiftl_correct]
    exact make_xorlimm_correct ge sp e m (I64.not (static_shiftl s n₂ a)) r₁
  | case28 r₁ r₂ v₁ n₂ =>
    obtain ⟨h₁, h₂⟩ := match₂ MATCH hvl
    change some (Val.shll (e # r₁) (e # r₂)) = some v at heval
    replace h₂ := int_of h₂
    cases heval
    rw [h₂]
    exact make_shllimm_correct ge sp e m n₂ r₁ r₂ h₂
  | case29 r₁ r₂ v₁ n₂ =>
    obtain ⟨h₁, h₂⟩ := match₂ MATCH hvl
    change some (Val.shrl (e # r₁) (e # r₂)) = some v at heval
    replace h₂ := int_of h₂
    cases heval
    rw [h₂]
    exact make_shrlimm_correct ge sp e m n₂ r₁ r₂ h₂
  | case30 r₁ r₂ v₁ n₂ =>
    obtain ⟨h₁, h₂⟩ := match₂ MATCH hvl
    change some (Val.shrlu (e # r₁) (e # r₂)) = some v at heval
    replace h₂ := int_of h₂
    cases heval
    rw [h₂]
    exact make_shrluimm_correct ge sp e m n₂ r₁ r₂ h₂
  | case31 =>
    rename_i c
    change some (Val.of_optbool (eval_condition c (e ## args) m)) = some v at heval
    cases heval
    exact make_cmp_correct bc ge sp ae e m MATCH c args vl hvl
  | case32 c ty r₁ r₂ args x₁ x₂ vl =>
    change some (Val.select (eval_condition c (e ## args) m) (e # r₁) (e # r₂) ty) = some v at heval
    cases heval
    cases hvl
    exact make_select_correct bc ge sp ae e m MATCH c ty r₁ r₂ args _ rfl
  | case33 r₁ r₂ v₁ n₂ =>
    obtain ⟨h₁, h₂⟩ := match₂ MATCH hvl
    change some (FP64.lift FP64.mul (e # r₁) (e # r₂)) = some v at heval
    replace h₂ := float_of h₂
    cases heval
    exact make_mulfimm_correct ge sp e m n₂ r₁ r₂ h₂
  | case34 r₁ r₂ n₁ v₂ =>
    obtain ⟨h₁, h₂⟩ := match₂ MATCH hvl
    change some (FP64.lift FP64.mul (e # r₁) (e # r₂)) = some v at heval
    replace h₁ := float_of h₁
    cases heval
    exact make_mulfimm_correct_2 ge sp e m n₁ r₁ r₂ h₁
  | case35 r₁ r₂ v₁ n₂ =>
    obtain ⟨h₁, h₂⟩ := match₂ MATCH hvl
    change some (FP32.lift FP32.mul (e # r₁) (e # r₂)) = some v at heval
    replace h₂ := single_of h₂
    cases heval
    exact make_mulfsimm_correct ge sp e m n₂ r₁ r₂ h₂
  | case36 r₁ r₂ n₁ v₂ =>
    obtain ⟨h₁, h₂⟩ := match₂ MATCH hvl
    change some (FP32.lift FP32.mul (e # r₁) (e # r₂)) = some v at heval
    replace h₁ := single_of h₁
    cases heval
    exact make_mulfsimm_correct_2 ge sp e m n₁ r₁ r₂ h₁
  | case37 => exact ⟨v, heval, .lessdef_refl _⟩

include MATCH in
private theorem op_strength_reduction_refines (op : Operation) (args : List reg)
    (vl : List aval) (v : Val) (hvl : vl = args.map (fun r => AE.get r ae))
    (heval : eval_operation ge (.Vptr sp POfs.zero) op (e ## args) m = some v) :
    Refines ge sp e m v (op_strength_reduction op args vl) := by
  fun_cases op_strength_reduction op args vl with
  | case1 r₁ r₂ n₁ v₂ =>
    obtain ⟨h₁, h₂⟩ := match₂ MATCH hvl
    change some (Val.add (e # r₁) (e # r₂)) = some v at heval
    replace h₁ := int_of h₁
    cases heval
    rw [h₁, Val.add_commut]
    exact make_addimm_correct ge sp e m n₁ r₂
  | case2 r₁ r₂ v₁ n₂ =>
    obtain ⟨h₁, h₂⟩ := match₂ MATCH hvl
    change some (Val.add (e # r₁) (e # r₂)) = some v at heval
    replace h₂ := int_of h₂
    cases heval
    rw [h₂]
    exact make_addimm_correct ge sp e m n₂ r₁
  | case3 s a r₁ r₂ v₁ n₂ =>
    obtain ⟨h₁, h₂⟩ := match₂ MATCH hvl
    change some (Val.add (e # r₁) (eval_shift s (e # r₂) a)) = some v at heval
    replace h₂ := int_of h₂
    cases heval
    rw [h₂, static_shift_correct]
    exact make_addimm_correct ge sp e m (static_shift s n₂ a) r₁
  | case4 r₁ r₂ v₁ n₂ =>
    obtain ⟨h₁, h₂⟩ := match₂ MATCH hvl
    change some (Val.sub (e # r₁) (e # r₂)) = some v at heval
    replace h₂ := int_of h₂
    cases heval
    rw [h₂, Val.sub_add_opp]
    exact make_addimm_correct ge sp e m (I32.neg n₂) r₁
  | case5 s a r₁ r₂ v₁ n₂ =>
    obtain ⟨h₁, h₂⟩ := match₂ MATCH hvl
    change some (Val.sub (e # r₁) (eval_shift s (e # r₂) a)) = some v at heval
    replace h₂ := int_of h₂
    cases heval
    rw [h₂, static_shift_correct, Val.sub_add_opp]
    exact make_addimm_correct ge sp e m (I32.neg (static_shift s n₂ a)) r₁
  | case6 r₁ r₂ n₁ v₂ =>
    obtain ⟨h₁, h₂⟩ := match₂ MATCH hvl
    change some (Val.mul (e # r₁) (e # r₂)) = some v at heval
    replace h₁ := int_of h₁
    cases heval
    rw [h₁, Val.mul_commut]
    exact make_mulimm_correct ge sp e m n₁ r₂ r₁ h₁
  | case7 r₁ r₂ v₁ n₂ =>
    obtain ⟨h₁, h₂⟩ := match₂ MATCH hvl
    change some (Val.mul (e # r₁) (e # r₂)) = some v at heval
    replace h₂ := int_of h₂
    cases heval
    rw [h₂]
    exact make_mulimm_correct ge sp e m n₂ r₁ r₂ h₂
  | case8 r₁ r₂ v₁ n₂ =>
    obtain ⟨h₁, h₂⟩ := match₂ MATCH hvl
    change Val.divs (e # r₁) (e # r₂) = some v at heval
    replace h₂ := int_of h₂
    exact make_divimm_correct ge sp e m n₂ r₁ r₂ v heval h₂
  | case9 r₁ r₂ v₁ n₂ =>
    obtain ⟨h₁, h₂⟩ := match₂ MATCH hvl
    change Val.divu (e # r₁) (e # r₂) = some v at heval
    replace h₂ := int_of h₂
    exact make_divuimm_correct ge sp e m n₂ r₁ r₂ v heval h₂
  | case10 r₁ r₂ n₁ v₂ =>
    obtain ⟨h₁, h₂⟩ := match₂ MATCH hvl
    change some (Val.and (e # r₁) (e # r₂)) = some v at heval
    replace h₁ := int_of h₁
    cases heval
    rw [h₁, Val.and_commut]
    exact make_andimm_correct bc ge sp e m n₁ r₂ v₂ h₂
  | case11 r₁ r₂ v₁ n₂ =>
    obtain ⟨h₁, h₂⟩ := match₂ MATCH hvl
    change some (Val.and (e # r₁) (e # r₂)) = some v at heval
    replace h₂ := int_of h₂
    cases heval
    rw [h₂]
    exact make_andimm_correct bc ge sp e m n₂ r₁ v₁ h₁
  | case12 s a r₁ r₂ v₁ n₂ =>
    obtain ⟨h₁, h₂⟩ := match₂ MATCH hvl
    change some (Val.and (e # r₁) (eval_shift s (e # r₂) a)) = some v at heval
    replace h₂ := int_of h₂
    cases heval
    rw [h₂, static_shift_correct]
    exact make_andimm_correct bc ge sp e m (static_shift s n₂ a) r₁ v₁ h₁
  | case13 n r₁ v₁ =>
    have h₁ := match₁ MATCH hvl
    change some (Val.and (e # r₁) (.Vint n)) = some v at heval
    cases heval
    exact make_andimm_correct bc ge sp e m n r₁ v₁ h₁
  | case14 r₁ r₂ n₁ v₂ =>
    obtain ⟨h₁, h₂⟩ := match₂ MATCH hvl
    change some (Val.or (e # r₁) (e # r₂)) = some v at heval
    replace h₁ := int_of h₁
    cases heval
    rw [h₁, Val.or_commut]
    exact make_orimm_correct ge sp e m n₁ r₂
  | case15 r₁ r₂ v₁ n₂ =>
    obtain ⟨h₁, h₂⟩ := match₂ MATCH hvl
    change some (Val.or (e # r₁) (e # r₂)) = some v at heval
    replace h₂ := int_of h₂
    cases heval
    rw [h₂]
    exact make_orimm_correct ge sp e m n₂ r₁
  | case16 s a r₁ r₂ v₁ n₂ =>
    obtain ⟨h₁, h₂⟩ := match₂ MATCH hvl
    change some (Val.or (e # r₁) (eval_shift s (e # r₂) a)) = some v at heval
    replace h₂ := int_of h₂
    cases heval
    rw [h₂, static_shift_correct]
    exact make_orimm_correct ge sp e m (static_shift s n₂ a) r₁
  | case17 r₁ r₂ n₁ v₂ =>
    obtain ⟨h₁, h₂⟩ := match₂ MATCH hvl
    change some (Val.xor (e # r₁) (e # r₂)) = some v at heval
    replace h₁ := int_of h₁
    cases heval
    rw [h₁, Val.xor_commut]
    exact make_xorimm_correct ge sp e m n₁ r₂
  | case18 r₁ r₂ v₁ n₂ =>
    obtain ⟨h₁, h₂⟩ := match₂ MATCH hvl
    change some (Val.xor (e # r₁) (e # r₂)) = some v at heval
    replace h₂ := int_of h₂
    cases heval
    rw [h₂]
    exact make_xorimm_correct ge sp e m n₂ r₁
  | case19 s a r₁ r₂ v₁ n₂ =>
    obtain ⟨h₁, h₂⟩ := match₂ MATCH hvl
    change some (Val.xor (e # r₁) (eval_shift s (e # r₂) a)) = some v at heval
    replace h₂ := int_of h₂
    cases heval
    rw [h₂, static_shift_correct]
    exact make_xorimm_correct ge sp e m (static_shift s n₂ a) r₁
  | case20 r₁ r₂ v₁ n₂ =>
    obtain ⟨h₁, h₂⟩ := match₂ MATCH hvl
    change some (Val.and (e # r₁) (Val.notint (e # r₂))) = some v at heval
    replace h₂ := int_of h₂
    cases heval
    rw [h₂]
    exact make_andimm_correct bc ge sp e m (I32.not n₂) r₁ v₁ h₁
  | case21 s a r₁ r₂ v₁ n₂ =>
    obtain ⟨h₁, h₂⟩ := match₂ MATCH hvl
    change some (Val.and (e # r₁) (Val.notint (eval_shift s (e # r₂) a))) = some v at heval
    replace h₂ := int_of h₂
    cases heval
    rw [h₂, static_shift_correct]
    exact make_andimm_correct bc ge sp e m (I32.not (static_shift s n₂ a)) r₁ v₁ h₁
  | case22 r₁ r₂ v₁ n₂ =>
    obtain ⟨h₁, h₂⟩ := match₂ MATCH hvl
    change some (Val.or (e # r₁) (Val.notint (e # r₂))) = some v at heval
    replace h₂ := int_of h₂
    cases heval
    rw [h₂]
    exact make_orimm_correct ge sp e m (I32.not n₂) r₁
  | case23 s a r₁ r₂ v₁ n₂ =>
    obtain ⟨h₁, h₂⟩ := match₂ MATCH hvl
    change some (Val.or (e # r₁) (Val.notint (eval_shift s (e # r₂) a))) = some v at heval
    replace h₂ := int_of h₂
    cases heval
    rw [h₂, static_shift_correct]
    exact make_orimm_correct ge sp e m (I32.not (static_shift s n₂ a)) r₁
  | case24 r₁ r₂ v₁ n₂ =>
    obtain ⟨h₁, h₂⟩ := match₂ MATCH hvl
    change some (Val.xor (e # r₁) (Val.notint (e # r₂))) = some v at heval
    replace h₂ := int_of h₂
    cases heval
    rw [h₂]
    exact make_xorimm_correct ge sp e m (I32.not n₂) r₁
  | case25 s a r₁ r₂ v₁ n₂ =>
    obtain ⟨h₁, h₂⟩ := match₂ MATCH hvl
    change some (Val.xor (e # r₁) (Val.notint (eval_shift s (e # r₂) a))) = some v at heval
    replace h₂ := int_of h₂
    cases heval
    rw [h₂, static_shift_correct]
    exact make_xorimm_correct ge sp e m (I32.not (static_shift s n₂ a)) r₁
  | case26 r₁ r₂ v₁ n₂ =>
    obtain ⟨h₁, h₂⟩ := match₂ MATCH hvl
    change some (Val.shl (e # r₁) (e # r₂)) = some v at heval
    replace h₂ := int_of h₂
    cases heval
    rw [h₂]
    exact make_shlimm_correct ge sp e m n₂ r₁ r₂ h₂
  | case27 r₁ r₂ v₁ n₂ =>
    obtain ⟨h₁, h₂⟩ := match₂ MATCH hvl
    change some (Val.shr (e # r₁) (e # r₂)) = some v at heval
    replace h₂ := int_of h₂
    cases heval
    rw [h₂]
    exact make_shrimm_correct ge sp e m n₂ r₁ r₂ h₂
  | case28 r₁ r₂ v₁ n₂ =>
    obtain ⟨h₁, h₂⟩ := match₂ MATCH hvl
    change some (Val.shru (e # r₁) (e # r₂)) = some v at heval
    replace h₂ := int_of h₂
    cases heval
    rw [h₂]
    exact make_shruimm_correct ge sp e m n₂ r₁ r₂ h₂
  | case29 s r₁ v₁ =>
    have h₁ := match₁ MATCH hvl
    change some (Val.zero_ext s.toNat (e # r₁)) = some v at heval
    cases heval
    exact make_zext_correct bc ge sp e m s r₁ v₁ h₁
  | case30 s r₁ v₁ =>
    have h₁ := match₁ MATCH hvl
    change some (Val.sign_ext s.toNat (e # r₁)) = some v at heval
    cases heval
    exact make_sext_correct bc ge sp e m s r₁ v₁ h₁
  | case31 => exact op_strength_reduction_long_refines bc ge sp ae e m MATCH op args vl v hvl heval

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
private theorem addl_long {v : Val} {b : Block} {n₁ : Ptrofs} (h : Val.lessdef v (.Vptr b n₁))
    (n : Int64) :
    Val.lessdef (Val.addl v (.Vlong n)) (.Vptr b (POfs.add n₁ (POfs.of_int64 n))) := by
  cases h
  · exact .lessdef_refl _
  · exact .lessdef_undef _

omit [CompilerOptions] in
private theorem stack_address (ofs : Ptrofs) :
    eval_addressing ge (.Vptr sp POfs.zero) (.Ainstack ofs) [] = some (.Vptr sp ofs) := by
  change some (Val.Vptr sp (POfs.add POfs.zero ofs)) = _
  rw [POfs.add_commut, POfs.add_zero]

variable [SelectOp.SymbolRelocationOracle]

include GENV STACK MATCH in
/-- `ConstpropOpproof.addr_strength_reduction_correct`. -/
theorem addr_strength_reduction_correct
    (addr : Addressing) (args : List reg) (vl : List aval) (res : Val)
    (hvl : vl = args.map (fun r => AE.get r ae))
    (heval : eval_addressing ge (.Vptr sp POfs.zero) addr (e ## args) = some res) :
    let (addr', args') := addr_strength_reduction addr args vl
    ∃ res', eval_addressing ge (.Vptr sp POfs.zero) addr' (e ## args') = some res' ∧
      Val.lessdef res res' := by
  fun_cases addr_strength_reduction addr args vl with
  | case1 n r₁ symb n₁ hrel => exact ⟨res, heval, .lessdef_refl _⟩
  | case2 n r₁ symb n₁ hrel =>
    have h₁ := vmatch_ptr_gl GENV (match₁ MATCH hvl)
    cases heval
    refine ⟨_, rfl, ?_⟩
    simp only [Genv.symbol_address] at h₁ ⊢
    generalize e # r₁ = x at h₁
    split at h₁
    · exact addl_long h₁ n
    · cases h₁ <;> exact .lessdef_undef _
  | case3 n r₁ n₁ =>
    have h₁ := vmatch_ptr_stk (match₁ MATCH hvl) STACK
    cases heval
    exact ⟨_, stack_address ge sp _, addl_long h₁ n⟩
  | case4 r₁ r₂ n₁ n₂ =>
    obtain ⟨h₁, h₂⟩ := match₂ MATCH hvl
    replace h₁ := vmatch_ptr_stk h₁ STACK
    cases heval
    refine ⟨_, stack_address ge sp _, ?_⟩
    simp only [long_of h₂]
    exact addl_long h₁ n₂
  | case5 r₁ r₂ n₁ n₂ =>
    obtain ⟨h₁, h₂⟩ := match₂ MATCH hvl
    replace h₂ := vmatch_ptr_stk h₂ STACK
    cases heval
    refine ⟨_, stack_address ge sp _, ?_⟩
    simp only [long_of h₁]
    rw [Val.addl_commut, POfs.add_commut]
    exact addl_long h₂ n₁
  | case6 r₁ r₂ n₁ v₂ =>
    obtain ⟨h₁, h₂⟩ := match₂ MATCH hvl
    cases heval
    refine ⟨_, rfl, ?_⟩
    simp only [long_of h₁]
    rw [Val.addl_commut]
    exact .lessdef_refl _
  | case7 r₁ r₂ v₁ n₂ =>
    obtain ⟨h₁, h₂⟩ := match₂ MATCH hvl
    cases heval
    refine ⟨_, rfl, ?_⟩
    simp only [long_of h₂]
    exact .lessdef_refl _
  | case8 a r₁ r₂ n₁ n₂ =>
    obtain ⟨h₁, h₂⟩ := match₂ MATCH hvl
    replace h₁ := vmatch_ptr_stk h₁ STACK
    cases heval
    refine ⟨_, stack_address ge sp _, ?_⟩
    simp only [long_of h₂, shll_correct]
    exact addl_long h₁ _
  | case9 a r₁ r₂ v₁ n₂ =>
    obtain ⟨h₁, h₂⟩ := match₂ MATCH hvl
    cases heval
    refine ⟨_, rfl, ?_⟩
    simp only [long_of h₂, shll_correct]
    exact .lessdef_refl _
  | case10 x a r₁ r₂ n₁ n₂ =>
    obtain ⟨h₁, h₂⟩ := match₂ MATCH hvl
    replace h₁ := vmatch_ptr_stk h₁ STACK
    cases heval
    refine ⟨_, stack_address ge sp _, ?_⟩
    simp only [int_of h₂, static_extend_correct]
    exact addl_long h₁ _
  | case11 x a r₁ r₂ v₁ n₂ =>
    obtain ⟨h₁, h₂⟩ := match₂ MATCH hvl
    cases heval
    refine ⟨_, rfl, ?_⟩
    simp only [int_of h₂, static_extend_correct]
    exact .lessdef_refl _
  | case12 => exact ⟨res, heval, .lessdef_refl _⟩

end Dispatcher

end ConstpropOpproof
end LCC.AArch64
