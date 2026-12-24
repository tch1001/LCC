/-
  LCC — Lean C Compiler
  Port of CompCert `arm/CombineOpproof.v`.
-/
import LCC.ARM.Upper.CombineOp

namespace LCC.ARM.Upper

variable [Conf]
set_option linter.unusedSectionVars false

namespace CombineOpproof

open CSEdomain CombineOp

section Combine

variable (ge : RTL.genv) (sp : Val) (m : Mem)
variable (get : valnum → Option rhs) (valu : valnum → Val)
variable (get_sound : ∀ v rhs, get v = some rhs →
  rhs_eval_to valu ge sp m rhs (valu v))

include get_sound

/-- `CombineOpproof.get_op_sound`. -/
theorem get_op_sound (v : valnum) (op : Operation) (vl : List valnum)
    (hget : get v = some (.Op op vl)) :
    eval_operation ge sp op (vl.map valu) m = some (valu v) := by
  have hs := get_sound v (.Op op vl) hget
  cases hs with
  | op_eval_to _ _ _ heval => exact heval

omit get_sound in
/-- The argument of a unary operator. -/
private theorem unary_op {op : Operation} (f : Val → Val)
    (h₀ : eval_operation ge sp op [] m = none) (h₁ : ∀ x, eval_operation ge sp op [x] m = some (f x))
    (h₂ : ∀ x y l, eval_operation ge sp op (x :: y :: l) m = none) {args : List valnum} {v : Val}
    (h : eval_operation ge sp op (args.map valu) m = some v) :
    ∃ y, args = [y] ∧ v = f (valu y) := by
  match args with
  | [y] => exact ⟨y, rfl, (Option.some.inj ((h₁ _).symm.trans h)).symm⟩
  | [] => cases h₀.symm.trans h
  | _ :: _ :: _ => cases (h₂ _ _ _).symm.trans h

omit get_sound in
private theorem of_optbool_cmp_ne_zero
    (valid : Block → Int → Bool) (ob : Option Bool) :
    Val.cmp_bool .Cne (Val.of_optbool ob) (.Vint I32.zero) = ob ∧
      Val.cmpu_bool valid .Cne (Val.of_optbool ob) (.Vint I32.zero) = ob := by
  cases ob with
  | none => exact ⟨rfl, rfl⟩
  | some b =>
      cases b <;> simp [Val.of_optbool, Vtrue, Vfalse,
        Val.cmp_bool, Val.cmpu_bool, I32.cmp, I32.cmpu, I32.eq] <;> decide

omit get_sound in
private theorem of_optbool_cmp_eq_zero
    (valid : Block → Int → Bool) (ob : Option Bool) :
    Val.cmp_bool .Ceq (Val.of_optbool ob) (.Vint I32.zero) =
        ob.map Bool.not ∧
      Val.cmpu_bool valid .Ceq (Val.of_optbool ob) (.Vint I32.zero) =
        ob.map Bool.not := by
  cases ob with
  | none => exact ⟨rfl, rfl⟩
  | some b =>
      cases b <;> simp [Val.of_optbool, Vtrue, Vfalse,
        Val.cmp_bool, Val.cmpu_bool, I32.cmp, I32.cmpu, I32.eq] <;> decide

omit get_sound in
private theorem of_optbool_cmp_eq_one
    (valid : Block → Int → Bool) (ob : Option Bool) :
    Val.cmp_bool .Ceq (Val.of_optbool ob) (.Vint I32.one) = ob ∧
      Val.cmpu_bool valid .Ceq (Val.of_optbool ob) (.Vint I32.one) = ob := by
  cases ob with
  | none => exact ⟨rfl, rfl⟩
  | some b =>
      cases b <;> simp [Val.of_optbool, Vtrue, Vfalse,
        Val.cmp_bool, Val.cmpu_bool, I32.cmp, I32.cmpu, I32.eq] <;> decide

omit get_sound in
private theorem of_optbool_cmp_ne_one
    (valid : Block → Int → Bool) (ob : Option Bool) :
    Val.cmp_bool .Cne (Val.of_optbool ob) (.Vint I32.one) =
        ob.map Bool.not ∧
      Val.cmpu_bool valid .Cne (Val.of_optbool ob) (.Vint I32.one) =
        ob.map Bool.not := by
  cases ob with
  | none => exact ⟨rfl, rfl⟩
  | some b =>
      cases b <;> simp [Val.of_optbool, Vtrue, Vfalse,
        Val.cmp_bool, Val.cmpu_bool, I32.cmp, I32.cmpu, I32.eq] <;> decide

omit get_sound in
private theorem xor_ne_zero_sound (valid : Block → Int → Bool)
    (v : Val) (n : Int32) :
    eval_condition (.Ccompimm .Cne n) [v] m =
        Val.cmp_bool .Cne (Val.xor v (.Vint n)) (.Vint I32.zero) ∧
      eval_condition (.Ccompimm .Cne n) [v] m =
        Val.cmpu_bool valid .Cne (Val.xor v (.Vint n)) (.Vint I32.zero) := by
  cases v <;> simp [eval_condition, ARM.eval_condition, Val.xor, Val.cmp_bool, Val.cmpu_bool,
    I32.cmp, I32.cmpu, I32.xor_is_zero]

omit get_sound in
private theorem xor_eq_zero_sound (valid : Block → Int → Bool)
    (v : Val) (n : Int32) :
    eval_condition (.Ccompimm .Ceq n) [v] m =
        Val.cmp_bool .Ceq (Val.xor v (.Vint n)) (.Vint I32.zero) ∧
      eval_condition (.Ccompimm .Ceq n) [v] m =
        Val.cmpu_bool valid .Ceq (Val.xor v (.Vint n)) (.Vint I32.zero) := by
  cases v <;> simp [eval_condition, ARM.eval_condition, Val.xor, Val.cmp_bool, Val.cmpu_bool,
    I32.cmp, I32.cmpu, I32.xor_is_zero]

/-- `CombineOpproof.combine_compimm_ne_0_sound`. -/
theorem combine_compimm_ne_0_sound (x : valnum) (cond : Condition) (args : List valnum)
    (hcomb : combine_compimm_ne_0 get x = some (cond, args)) :
    eval_condition cond (args.map valu) m = Val.cmp_bool .Cne (valu x) (.Vint I32.zero) ∧
      eval_condition cond (args.map valu) m =
        Val.cmpu_bool (Mem.valid_pointer m) .Cne (valu x) (.Vint I32.zero) := by
  unfold combine_compimm_ne_0 at hcomb
  split at hcomb <;> rename_i hcase
  · cases hcomb
    have hop := Option.some.inj (get_op_sound ge sp m get valu get_sound x _ _ hcase)
    rw [← hop]
    exact ⟨(of_optbool_cmp_ne_zero (Mem.valid_pointer m) _).1.symm,
      (of_optbool_cmp_ne_zero (Mem.valid_pointer m) _).2.symm⟩
  · split at hcomb
    · cases hcomb
      obtain ⟨y, rfl, hop⟩ := unary_op ge sp m valu (fun v => Val.xor v (.Vint _)) rfl (fun _ => rfl) (fun _ _ _ => rfl)
        (get_op_sound ge sp m get valu get_sound x _ _ hcase)
      rw [hop]
      exact xor_ne_zero_sound m (Mem.valid_pointer m) (valu y) _
    · cases hcomb
  · cases hcomb

/-- `CombineOpproof.combine_compimm_eq_0_sound`. -/
theorem combine_compimm_eq_0_sound (x : valnum) (cond : Condition) (args : List valnum)
    (hcomb : combine_compimm_eq_0 get x = some (cond, args)) :
    eval_condition cond (args.map valu) m = Val.cmp_bool .Ceq (valu x) (.Vint I32.zero) ∧
      eval_condition cond (args.map valu) m =
        Val.cmpu_bool (Mem.valid_pointer m) .Ceq (valu x) (.Vint I32.zero) := by
  unfold combine_compimm_eq_0 at hcomb
  split at hcomb <;> rename_i hcase
  · cases hcomb
    have hop := Option.some.inj (get_op_sound ge sp m get valu get_sound x _ _ hcase)
    rw [← hop]
    rw [eval_negate_condition]
    exact ⟨(of_optbool_cmp_eq_zero (Mem.valid_pointer m) _).1.symm,
      (of_optbool_cmp_eq_zero (Mem.valid_pointer m) _).2.symm⟩
  · split at hcomb
    · cases hcomb
      obtain ⟨y, rfl, hop⟩ := unary_op ge sp m valu (fun v => Val.xor v (.Vint _)) rfl (fun _ => rfl) (fun _ _ _ => rfl)
        (get_op_sound ge sp m get valu get_sound x _ _ hcase)
      rw [hop]
      exact xor_eq_zero_sound m (Mem.valid_pointer m) (valu y) _
    · cases hcomb
  · cases hcomb

/-- `CombineOpproof.combine_compimm_eq_1_sound`. -/
theorem combine_compimm_eq_1_sound (x : valnum) (cond : Condition)
    (args : List valnum)
    (hcomb : combine_compimm_eq_1 get x = some (cond, args)) :
    eval_condition cond (args.map valu) m =
        Val.cmp_bool .Ceq (valu x) (.Vint I32.one) ∧
      eval_condition cond (args.map valu) m =
        Val.cmpu_bool (Mem.valid_pointer m) .Ceq (valu x)
          (.Vint I32.one) := by
  unfold combine_compimm_eq_1 at hcomb
  split at hcomb <;> rename_i hcase
  · cases hcomb
    have hop := get_op_sound ge sp m get valu get_sound x _ _ hcase
    change some (Val.of_optbool (eval_condition _ (args.map valu) m)) =
      some (valu x) at hop
    have hv : valu x = Val.of_optbool (eval_condition cond (args.map valu) m) :=
      (Option.some.inj hop).symm
    rw [hv]
    have hs := of_optbool_cmp_eq_one (Mem.valid_pointer m)
      (eval_condition cond (args.map valu) m)
    exact ⟨hs.1.symm, hs.2.symm⟩
  · contradiction

/-- `CombineOpproof.combine_compimm_ne_1_sound`. -/
theorem combine_compimm_ne_1_sound (x : valnum) (cond : Condition)
    (args : List valnum)
    (hcomb : combine_compimm_ne_1 get x = some (cond, args)) :
    eval_condition cond (args.map valu) m =
        Val.cmp_bool .Cne (valu x) (.Vint I32.one) ∧
      eval_condition cond (args.map valu) m =
        Val.cmpu_bool (Mem.valid_pointer m) .Cne (valu x)
          (.Vint I32.one) := by
  unfold combine_compimm_ne_1 at hcomb
  split at hcomb <;> rename_i hcase
  · cases hcomb
    have hop := get_op_sound ge sp m get valu get_sound x _ _ hcase
    change some (Val.of_optbool (eval_condition _ (args.map valu) m)) =
      some (valu x) at hop
    have hv : valu x = Val.of_optbool (eval_condition _ (args.map valu) m) :=
      (Option.some.inj hop).symm
    rw [eval_negate_condition, hv]
    constructor
    · exact (of_optbool_cmp_ne_one (Mem.valid_pointer m) _).1.symm
    · exact (of_optbool_cmp_ne_one (Mem.valid_pointer m) _).2.symm
  · contradiction

/-- `CombineOpproof.combine_cond_sound`. -/
theorem combine_cond_sound (cond : Condition) (args : List valnum)
    (cond' : Condition) (args' : List valnum)
    (hcomb : combine_cond get cond args = some (cond', args')) :
    eval_condition cond' (args'.map valu) m = eval_condition cond (args.map valu) m := by
  unfold combine_cond at hcomb
  split at hcomb
  · split at hcomb
    · subst_vars; exact (combine_compimm_ne_0_sound ge sp m get valu get_sound _ _ _ hcomb).1
    · split at hcomb
      · subst_vars; exact (combine_compimm_ne_1_sound ge sp m get valu get_sound _ _ _ hcomb).1
      · cases hcomb
  · split at hcomb
    · subst_vars; exact (combine_compimm_ne_0_sound ge sp m get valu get_sound _ _ _ hcomb).2
    · split at hcomb
      · subst_vars; exact (combine_compimm_ne_1_sound ge sp m get valu get_sound _ _ _ hcomb).2
      · cases hcomb
  · split at hcomb
    · subst_vars; exact (combine_compimm_eq_0_sound ge sp m get valu get_sound _ _ _ hcomb).1
    · split at hcomb
      · subst_vars; exact (combine_compimm_eq_1_sound ge sp m get valu get_sound _ _ _ hcomb).1
      · cases hcomb
  · split at hcomb
    · subst_vars; exact (combine_compimm_eq_0_sound ge sp m get valu get_sound _ _ _ hcomb).2
    · split at hcomb
      · subst_vars; exact (combine_compimm_eq_1_sound ge sp m get valu get_sound _ _ _ hcomb).2
      · cases hcomb
  · cases hcomb

omit get_sound in
/-- `CombineOpproof.combine_cond'_sound`. -/
theorem combine_cond'_sound (cond : Condition) (args : List valnum)
    (res res' : Bool) (hcomb : combine_cond' cond args = some res')
    (heval : eval_condition cond (args.map valu) m = some res) :
    res = res' := by
  unfold combine_cond' at hcomb
  split at hcomb <;> rename_i hcase
  · exact CSEdomain.combine_comparison_cmp_sound valu _ _ _ res res'
      hcomb heval
  · exact CSEdomain.combine_comparison_cmpu_sound valu m _ _ _ res res'
      hcomb heval
  · contradiction

omit get_sound in
private theorem addimm_fuse (v : Val) (a b : Int32) :
    Val.add v (.Vint (I32.add a b)) = Val.add (Val.add v (.Vint a)) (.Vint b) := by
  simpa only [Val.add] using (Val.add_assoc v (.Vint a) (.Vint b)).symm

omit get_sound in
private theorem andimm_fuse (v : Val) (a b : Int32) :
    Val.and v (.Vint (I32.and a b)) = Val.and (Val.and v (.Vint a)) (.Vint b) := by
  simpa only [Val.and] using (Val.and_assoc v (.Vint a) (.Vint b)).symm

omit get_sound in
private theorem orimm_fuse (v : Val) (a b : Int32) :
    Val.or v (.Vint (I32.or a b)) = Val.or (Val.or v (.Vint a)) (.Vint b) := by
  simpa only [Val.or] using (Val.or_assoc v (.Vint a) (.Vint b)).symm

omit get_sound in
private theorem xorimm_fuse (v : Val) (a b : Int32) :
    Val.xor v (.Vint (I32.xor a b)) = Val.xor (Val.xor v (.Vint a)) (.Vint b) := by
  simpa only [Val.xor] using (Val.xor_assoc v (.Vint a) (.Vint b)).symm

omit get_sound in
private theorem rsubimm_addimm (v : Val) (a b : Int32) :
    Val.sub (.Vint (I32.add a b)) v = Val.add (Val.sub (.Vint a) v) (.Vint b) := by
  cases v <;> simp [Val.sub, Val.add]
  rw [I32.sub_add_opp, I32.sub_add_opp, I32.add_assoc, I32.add_assoc, I32.add_commut b]

omit get_sound in
private theorem addimm_rsubimm (v : Val) (a b : Int32) :
    Val.sub (.Vint (I32.sub b a)) v = Val.sub (.Vint b) (Val.add v (.Vint a)) := by
  cases v <;> simp [Val.sub, Val.add]
  rw [I32.sub_add_opp, I32.sub_add_opp, I32.sub_add_opp, I32.neg_add_distr, I32.add_assoc, I32.add_commut (I32.neg a)]

/-- `CombineOpproof.combine_addr_sound`. -/
theorem combine_addr_sound (addr : Addressing) (args : List valnum)
    (addr' : Addressing) (args' : List valnum)
    (hcomb : combine_addr get addr args = some (addr', args')) :
    eval_addressing ge sp addr' (args'.map valu) = eval_addressing ge sp addr (args.map valu) := by
  unfold combine_addr at hcomb
  split at hcomb
  · rename_i n x
    split at hcomb <;> rename_i hcase
    · cases hcomb
      obtain ⟨y, rfl, hop⟩ := unary_op ge sp m valu (fun v => Val.add v (.Vint _)) rfl (fun _ => rfl) (fun _ _ _ => rfl)
        (get_op_sound ge sp m get valu get_sound x _ _ hcase)
      change some _ = some _
      rw [hop, addimm_fuse]
    · cases hcomb
  · cases hcomb

/-- `CombineOpproof.combine_op_sound`. -/
theorem combine_op_sound (op : Operation) (args : List valnum)
    (op' : Operation) (args' : List valnum) (r : Val)
    (hcomb : combine_op get op args = some (op', args'))
    (heval : eval_operation ge sp op (args.map valu) m = some r) :
    ∃ r', eval_operation ge sp op' (args'.map valu) m = some r' ∧ Val.lessdef r r' := by
  have sound := get_op_sound ge sp m get valu get_sound
  unfold combine_op at hcomb
  split at hcomb
  · -- Oaddimm
    rename_i n x
    split at hcomb <;> rename_i hcase
    · obtain ⟨y, rfl, hop⟩ := unary_op ge sp m valu (fun v => Val.add v (.Vint _)) rfl (fun _ => rfl) (fun _ _ _ => rfl) (sound x _ _ hcase)
      cases Option.some.inj heval
      cases hcomb
      refine ⟨_, rfl, ?_⟩
      simp only [List.map, hop]
      rw [← addimm_fuse]
      exact .lessdef_refl _
    · obtain ⟨y, rfl, hop⟩ := unary_op ge sp m valu (fun v => Val.sub (.Vint _) v) rfl (fun _ => rfl) (fun _ _ _ => rfl) (sound x _ _ hcase)
      cases Option.some.inj heval
      cases hcomb
      refine ⟨_, rfl, ?_⟩
      simp only [List.map, hop]
      rw [← rsubimm_addimm]
      exact .lessdef_refl _
    · cases hcomb
  · -- Orsubimm
    rename_i n x
    split at hcomb <;> rename_i hcase
    · obtain ⟨y, rfl, hop⟩ := unary_op ge sp m valu (fun v => Val.add v (.Vint _)) rfl (fun _ => rfl) (fun _ _ _ => rfl) (sound x _ _ hcase)
      cases Option.some.inj heval
      cases hcomb
      refine ⟨_, rfl, ?_⟩
      simp only [List.map, hop]
      rw [← addimm_rsubimm]
      exact .lessdef_refl _
    · cases hcomb
  · -- Oandimm
    rename_i n x
    split at hcomb <;> rename_i hcase
    · obtain ⟨y, rfl, hop⟩ := unary_op ge sp m valu (fun v => Val.and v (.Vint _)) rfl (fun _ => rfl) (fun _ _ _ => rfl) (sound x _ _ hcase)
      cases Option.some.inj heval
      replace hcomb := Option.some.inj hcomb
      split at hcomb <;> cases hcomb
      · have heq := I32.same_if_eq _ _ ‹_›
        refine ⟨_, rfl, ?_⟩
        simp only [List.map, hop]
        rw [← andimm_fuse, heq]
        exact .lessdef_refl _
      · refine ⟨_, rfl, ?_⟩
        simp only [List.map, hop]
        rw [← andimm_fuse]
        exact .lessdef_refl _
    · cases hcomb
  · -- Oorimm
    rename_i n x
    split at hcomb <;> rename_i hcase
    · obtain ⟨y, rfl, hop⟩ := unary_op ge sp m valu (fun v => Val.or v (.Vint _)) rfl (fun _ => rfl) (fun _ _ _ => rfl) (sound x _ _ hcase)
      cases Option.some.inj heval
      cases hcomb
      refine ⟨_, rfl, ?_⟩
      simp only [List.map, hop]
      rw [← orimm_fuse]
      exact .lessdef_refl _
    · cases hcomb
  · -- Oxorimm
    rename_i n x
    split at hcomb <;> rename_i hcase
    · obtain ⟨y, rfl, hop⟩ := unary_op ge sp m valu (fun v => Val.xor v (.Vint _)) rfl (fun _ => rfl) (fun _ _ _ => rfl) (sound x _ _ hcase)
      cases Option.some.inj heval
      cases hcomb
      refine ⟨_, rfl, ?_⟩
      simp only [List.map, hop]
      rw [← xorimm_fuse]
      exact .lessdef_refl _
    · cases hcomb
  · -- Ocmp
    rename_i cond
    have hr : Val.of_optbool (eval_condition cond (args.map valu) m) = r := Option.some.inj heval
    subst hr
    split at hcomb
    · rename_i b hconst
      cases hcomb
      cases hcond : eval_condition cond (args.map valu) m with
      | none => cases b <;> exact ⟨_, rfl, .lessdef_undef _⟩
      | some actual =>
        cases combine_cond'_sound m valu cond args actual b hconst hcond
        cases b <;> exact ⟨_, rfl, .lessdef_refl _⟩
    · split at hcomb
      · rename_i cond' args' hreduce
        cases hcomb
        refine ⟨Val.of_optbool (eval_condition cond' (args'.map valu) m), rfl, ?_⟩
        rw [combine_cond_sound ge sp m get valu get_sound cond args _ _ hreduce]
        exact .lessdef_refl _
      · cases hcomb
  · -- Osel
    rename_i cond ty x y args
    have hr : Val.select (eval_condition cond (args.map valu) m) (valu x) (valu y) ty = r :=
      Option.some.inj heval
    subst hr
    split at hcomb
    · rename_i b hconst
      cases hcomb
      refine ⟨_, rfl, ?_⟩
      cases hcond : eval_condition cond (args.map valu) m with
      | none => exact .lessdef_undef _
      | some actual =>
        cases combine_cond'_sound m valu cond args actual b hconst hcond
        cases b <;> exact Val.lessdef_normalize _ _
    · split at hcomb
      · subst_vars
        cases hcomb
        refine ⟨_, rfl, ?_⟩
        cases eval_condition cond (args.map valu) m with
        | none => exact .lessdef_undef _
        | some b => cases b <;> exact Val.lessdef_normalize _ _
      · split at hcomb
        · rename_i cond' args' hreduce
          cases hcomb
          refine ⟨Val.select (eval_condition cond' (args'.map valu) m) (valu x) (valu y) ty, rfl, ?_⟩
          rw [combine_cond_sound ge sp m get valu get_sound cond args _ _ hreduce]
          exact .lessdef_refl _
        · cases hcomb
  · cases hcomb

end Combine

end CombineOpproof
end LCC.ARM.Upper
