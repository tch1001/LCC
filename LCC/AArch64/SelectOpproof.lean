/-
  LCC — Lean C Compiler
  Port of CompCert `aarch64/SelectOpproof.v`: the smart constructors of
  `SelectOp` compute values that refine the operations they stand for.
-/
import LCC.AArch64.SelectOp
import LCC.AArch64.EvalProof
import LCC.AArch64.Shifts

namespace LCC.AArch64

/-! ## Building and inverting evaluations of operators -/

namespace EvalOp

open CminorSel

variable [ExternalCalls]
variable {ge : CminorSel.genv} {sp : Val} {e : CminorSel.env} {m : Mem}
variable {le : Letenv} {op : Operation} {a b c : Expr} {x y z v : Val}

theorem op0 (h : eval_operation ge sp op [] m = some v) :
    EvalExpr ge sp e m le (.Eop op .Enil) v :=
  .eval_Eop _ _ _ _ _ (.eval_Enil _) h

theorem op1 (ha : EvalExpr ge sp e m le a x)
    (h : eval_operation ge sp op [x] m = some v) :
    EvalExpr ge sp e m le (.Eop op (a ::: .Enil)) v :=
  .eval_Eop _ _ _ _ _ (.eval_Econs _ _ _ _ _ ha (.eval_Enil _)) h

theorem op2 (ha : EvalExpr ge sp e m le a x) (hb : EvalExpr ge sp e m le b y)
    (h : eval_operation ge sp op [x, y] m = some v) :
    EvalExpr ge sp e m le (.Eop op (a ::: b ::: .Enil)) v :=
  .eval_Eop _ _ _ _ _
    (.eval_Econs _ _ _ _ _ ha (.eval_Econs _ _ _ _ _ hb (.eval_Enil _))) h

theorem op3 (ha : EvalExpr ge sp e m le a x) (hb : EvalExpr ge sp e m le b y)
    (hc : EvalExpr ge sp e m le c z)
    (h : eval_operation ge sp op [x, y, z] m = some v) :
    EvalExpr ge sp e m le (.Eop op (a ::: b ::: c ::: .Enil)) v :=
  .eval_Eop _ _ _ _ _
    (.eval_Econs _ _ _ _ _ ha (.eval_Econs _ _ _ _ _ hb
      (.eval_Econs _ _ _ _ _ hc (.eval_Enil _)))) h

theorem inv0 (h : EvalExpr ge sp e m le (.Eop op .Enil) v) :
    eval_operation ge sp op [] m = some v := by
  cases h with
  | eval_Eop _ _ _ _ _ hargs hop => cases hargs; exact hop

theorem inv1 (h : EvalExpr ge sp e m le (.Eop op (a ::: .Enil)) v) :
    ∃ x, EvalExpr ge sp e m le a x ∧ eval_operation ge sp op [x] m = some v := by
  cases h with
  | eval_Eop _ _ _ _ _ hargs hop =>
      cases hargs with
      | eval_Econs _ _ _ _ _ ha ht => cases ht; exact ⟨_, ha, hop⟩

theorem inv2 (h : EvalExpr ge sp e m le (.Eop op (a ::: b ::: .Enil)) v) :
    ∃ x y, EvalExpr ge sp e m le a x ∧ EvalExpr ge sp e m le b y ∧
      eval_operation ge sp op [x, y] m = some v := by
  cases h with
  | eval_Eop _ _ _ _ _ hargs hop =>
      cases hargs with
      | eval_Econs _ _ _ _ _ ha ht =>
          cases ht with
          | eval_Econs _ _ _ _ _ hb ht => cases ht; exact ⟨_, _, ha, hb, hop⟩

end EvalOp

namespace SelectOpproof

open CminorSel SelectOp EvalOp

theorem arithShift?_some {e t : Expr} {s : Shift} {a : Amount32}
    (h : arithShift? e = some (s, a, t)) : e = .Eop (.Oshift s a) (t ::: .Enil) := by
  unfold arithShift? at h
  split at h
  · split at h
    · cases h; rfl
    · cases h
  · cases h

theorem a32_range (a : Amount32) : I32.ltu a.val I32.iwordsize = true :=
  i32_ltu_wordsize.mpr a.property

theorem mk_a32 {n : Int32} (h : I32.ltu n I32.iwordsize = true) : (mk_amount32 n).val = n :=
  mk_amount32_eq n (i32_ltu_wordsize.mp h)

/-- `Zbits.Z_is_power2m1_sound`. -/
theorem Z_is_power2m1_sound {x i : Int} (h : Z_is_power2m1 x = some i) :
    0 ≤ i ∧ x = 2 ^ i.toNat - 1 := by
  unfold Z_is_power2m1 Z_is_power2 at h
  split at h
  · rename_i hx
    cases h
    refine ⟨by omega, ?_⟩
    have h1 : ((x + 1).toNat : Int) = x + 1 := by omega
    have h2 : ((x + 1).toNat : Int) = 2 ^ (x + 1).toNat.log2 := by exact_mod_cast hx.2
    rw [Int.toNat_natCast, ← h2]
    omega
  · cases h

section SmartConstructors

variable [ExternalCalls]
variable (ge : CminorSel.genv) (sp : Val) (e : CminorSel.env) (m : Mem)

/-- `SelectOpproof.unary_constructor_sound`. -/
def unary_constructor_sound (cstr : Expr → Expr) (sem : Val → Val) : Prop :=
  ∀ le a x, EvalExpr ge sp e m le a x →
    ∃ v, EvalExpr ge sp e m le (cstr a) v ∧ Val.lessdef (sem x) v

/-- `SelectOpproof.binary_constructor_sound`. -/
def binary_constructor_sound (cstr : Expr → Expr → Expr) (sem : Val → Val → Val) : Prop :=
  ∀ le a x b y, EvalExpr ge sp e m le a x → EvalExpr ge sp e m le b y →
    ∃ v, EvalExpr ge sp e m le (cstr a b) v ∧ Val.lessdef (sem x y) v

/-- `SelectOpproof.eval_addrsymbol`. -/
theorem eval_addrsymbol (le : Letenv) (id : Ident) (ofs : Ptrofs) :
    ∃ v, EvalExpr ge sp e m le (SelectOp.addrsymbol id ofs) v ∧
      Val.lessdef (Genv.symbol_address ge id ofs) v :=
  ⟨_, op0 rfl, .lessdef_refl _⟩

/-- `SelectOpproof.eval_addrstack`. -/
theorem eval_addrstack (le : Letenv) (ofs : Ptrofs) :
    ∃ v, EvalExpr ge sp e m le (addrstack ofs) v ∧
      Val.lessdef (Val.offset_ptr sp ofs) v :=
  ⟨_, op0 rfl, .lessdef_refl _⟩

/-! ## Addition, opposite, subtraction -/

/-- `SelectOpproof.eval_addimm`. -/
theorem eval_addimm (n : Int32) :
    unary_constructor_sound ge sp e m (SelectOp.addimm n) (fun x => Val.add x (.Vint n)) := by
  intro le a x ha
  unfold SelectOp.addimm
  split
  · rename_i h
    refine ⟨x, ha, ?_⟩
    have hn : n = I32.zero := by simpa [I32.eq] using h
    subst hn
    cases x with
    | Vint i =>
        show Val.lessdef (.Vint (I32.add i I32.zero)) _
        rw [I32.add_zero]; exact .lessdef_refl _
    | _ => exact .lessdef_undef _
  · split
    · cases inv0 ha
      refine ⟨_, op0 rfl, ?_⟩
      rw [I32.add_commut]
      exact .lessdef_refl _
    · obtain ⟨x, hx, ⟨⟩⟩ := inv1 ha
      refine ⟨_, op1 hx rfl, ?_⟩
      show Val.lessdef (Val.add (Val.add _ _) _) _
      rw [Val.add_assoc, I32.add_commut]
      exact .lessdef_refl _
    · exact ⟨_, op1 ha rfl, .lessdef_refl _⟩

/-- `SelectOpproof.eval_add`. -/
theorem eval_add : binary_constructor_sound ge sp e m SelectOp.add Val.add := by
  intro le a x b y ha hb
  unfold SelectOp.add
  split
  · cases inv0 ha
    rw [Val.add_commut]
    exact eval_addimm ge sp e m _ le _ _ hb
  · cases inv0 hb
    exact eval_addimm ge sp e m _ le _ _ ha
  · obtain ⟨x, hx, ⟨⟩⟩ := inv1 ha
    obtain ⟨y, hy, ⟨⟩⟩ := inv1 hb
    rw [Val.add_assoc, Val.add_permut (.Vint _), ← Val.add_assoc]
    exact eval_addimm ge sp e m _ le _ _ (op2 hx hy rfl)
  · obtain ⟨x, hx, ⟨⟩⟩ := inv1 ha
    rw [Val.add_assoc, Val.add_commut (.Vint _), ← Val.add_assoc]
    exact eval_addimm ge sp e m _ le _ _ (op2 hx hb rfl)
  · obtain ⟨y, hy, ⟨⟩⟩ := inv1 hb
    rw [← Val.add_assoc]
    exact eval_addimm ge sp e m _ le _ _ (op2 ha hy rfl)
  · split
    · rename_i h; cases arithShift?_some h
      obtain ⟨x, hx, ⟨⟩⟩ := inv1 ha
      rw [Val.add_commut]
      exact ⟨_, op2 hb hx rfl, .lessdef_refl _⟩
    · rename_i h; cases arithShift?_some h
      obtain ⟨y, hy, ⟨⟩⟩ := inv1 hb
      exact ⟨_, op2 ha hy rfl, .lessdef_refl _⟩
    · split
      · obtain ⟨x, x', hx, hx', ⟨⟩⟩ := inv2 ha
        rw [Val.add_commut]
        exact ⟨_, op3 hb hx hx' rfl, .lessdef_refl _⟩
      · obtain ⟨y, y', hy, hy', ⟨⟩⟩ := inv2 hb
        exact ⟨_, op3 ha hy hy' rfl, .lessdef_refl _⟩
      · exact ⟨_, op2 ha hb rfl, .lessdef_refl _⟩

/-- `SelectOpproof.eval_negint`. -/
theorem eval_negint :
    unary_constructor_sound ge sp e m SelectOp.negint Val.negint := by
  intro le a x ha
  unfold SelectOp.negint
  split
  · cases inv0 ha
    exact ⟨_, op0 rfl, .lessdef_refl _⟩
  · split
    · rename_i h; cases arithShift?_some h
      obtain ⟨x, hx, ⟨⟩⟩ := inv1 ha
      exact ⟨_, op1 hx rfl, .lessdef_refl _⟩
    · exact ⟨_, op1 ha rfl, .lessdef_refl _⟩

/-- `SelectOpproof.eval_sub`. -/
theorem eval_sub : binary_constructor_sound ge sp e m SelectOp.sub Val.sub := by
  intro le a x b y ha hb
  unfold SelectOp.sub
  split
  · cases inv0 hb
    rw [Val.sub_add_opp]
    exact eval_addimm ge sp e m _ le _ _ ha
  · obtain ⟨x, hx, ⟨⟩⟩ := inv1 ha
    obtain ⟨y, hy, ⟨⟩⟩ := inv1 hb
    rw [Val.sub_add_l, Val.sub_add_r, Val.add_assoc,
      show Val.add (.Vint _) (.Vint _) = Val.Vint (I32.add _ _) from rfl, I32.add_commut,
      ← I32.sub_add_opp]
    exact eval_addimm ge sp e m _ le _ _ (op2 hx hy rfl)
  · obtain ⟨x, hx, ⟨⟩⟩ := inv1 ha
    rw [Val.sub_add_l]
    exact eval_addimm ge sp e m _ le _ _ (op2 hx hb rfl)
  · obtain ⟨y, hy, ⟨⟩⟩ := inv1 hb
    rw [Val.sub_add_r]
    exact eval_addimm ge sp e m _ le _ _ (op2 ha hy rfl)
  · split
    · rename_i h; cases arithShift?_some h
      obtain ⟨y, hy, ⟨⟩⟩ := inv1 hb
      exact ⟨_, op2 ha hy rfl, .lessdef_refl _⟩
    · split
      · obtain ⟨y, y', hy, hy', ⟨⟩⟩ := inv2 hb
        exact ⟨_, op3 ha hy hy' rfl, .lessdef_refl _⟩
      · exact ⟨_, op2 ha hb rfl, .lessdef_refl _⟩

/-! ## Immediate shifts -/

omit [ExternalCalls] in
private theorem eq_zero {n : Int32} (h : I32.eq n I32.zero = true) : n = I32.zero := by
  simpa [I32.eq] using h

omit [ExternalCalls] in
private theorem shl_int {x n : Int32} (h : I32.ltu n I32.iwordsize = true) :
    Val.shl (.Vint x) (.Vint n) = .Vint (I32.shl x n) := by simp [Val.shl, h]
omit [ExternalCalls] in
private theorem shru_int {x n : Int32} (h : I32.ltu n I32.iwordsize = true) :
    Val.shru (.Vint x) (.Vint n) = .Vint (I32.shru x n) := by simp [Val.shru, h]
omit [ExternalCalls] in
private theorem shr_int {x n : Int32} (h : I32.ltu n I32.iwordsize = true) :
    Val.shr (.Vint x) (.Vint n) = .Vint (I32.shr x n) := by simp [Val.shr, h]

omit [ExternalCalls] in
private theorem shl_shl {x : Val} {a n : Int32} (ha : I32.ltu a I32.iwordsize = true)
    (hn : I32.ltu n I32.iwordsize = true) (h : I32.ltu (I32.add a n) I32.iwordsize = true) :
    Val.shl (Val.shl x (.Vint a)) (.Vint n) = Val.shl x (.Vint (I32.add a n)) := by
  cases x <;> try rfl
  rw [shl_int ha, shl_int hn, shl_int h, I32.shl_shl _ _ _ ha hn h]

omit [ExternalCalls] in
private theorem shru_shru {x : Val} {a n : Int32} (ha : I32.ltu a I32.iwordsize = true)
    (hn : I32.ltu n I32.iwordsize = true) (h : I32.ltu (I32.add a n) I32.iwordsize = true) :
    Val.shru (Val.shru x (.Vint a)) (.Vint n) = Val.shru x (.Vint (I32.add a n)) := by
  cases x <;> try rfl
  rw [shru_int ha, shru_int hn, shru_int h, I32.shru_shru _ _ _ ha hn h]

omit [ExternalCalls] in
private theorem shr_shr {x : Val} {a n : Int32} (ha : I32.ltu a I32.iwordsize = true)
    (hn : I32.ltu n I32.iwordsize = true) (h : I32.ltu (I32.add a n) I32.iwordsize = true) :
    Val.shr (Val.shr x (.Vint a)) (.Vint n) = Val.shr x (.Vint (I32.add a n)) := by
  cases x <;> try rfl
  rw [shr_int ha, shr_int hn, shr_int h, I32.shr_shr _ _ _ ha hn h]

omit [ExternalCalls] in
/-- `SelectOpproof.sub_shift_amount`. -/
private theorem sub_range {a n : Int32} (ha : I32.ltu a I32.iwordsize = true)
    (h : n.toNat ≤ a.toNat) : I32.ltu (I32.sub a n) I32.iwordsize = true := by
  rw [i32_ltu_wordsize] at *
  rw [i32_sub_toNat h]
  omega

omit [ExternalCalls] in
private theorem width_sub (n : Int32) :
    ((I32.wordsize : Int) - I32.unsigned n).toNat = I32.wordsize - n.toNat := by
  simp only [I32.unsigned]; omega

theorem eval_shlimm_base (le : Letenv) (a : Expr) (n : Int32) (x : Val)
    (ha : EvalExpr ge sp e m le a x) (h : I32.ltu n I32.iwordsize = true) :
    EvalExpr ge sp e m le (shlimm_base a n) (Val.shl x (.Vint n)) :=
  op1 ha (by show some (Val.shl x (.Vint (mk_amount32 n).val)) = _; rw [mk_a32 h])

theorem eval_shruimm_base (le : Letenv) (a : Expr) (n : Int32) (x : Val)
    (ha : EvalExpr ge sp e m le a x) (h : I32.ltu n I32.iwordsize = true) :
    EvalExpr ge sp e m le (shruimm_base a n) (Val.shru x (.Vint n)) :=
  op1 ha (by show some (Val.shru x (.Vint (mk_amount32 n).val)) = _; rw [mk_a32 h])

theorem eval_shrimm_base (le : Letenv) (a : Expr) (n : Int32) (x : Val)
    (ha : EvalExpr ge sp e m le a x) (h : I32.ltu n I32.iwordsize = true) :
    EvalExpr ge sp e m le (shrimm_base a n) (Val.shr x (.Vint n)) :=
  op1 ha (by show some (Val.shr x (.Vint (mk_amount32 n).val)) = _; rw [mk_a32 h])

/-- `SelectOpproof.eval_shlimm`. -/
theorem eval_shlimm (n : Int32) :
    unary_constructor_sound ge sp e m (fun a => SelectOp.shlimm a n)
      (fun x => Val.shl x (.Vint n)) := by
  intro le a x ha
  show ∃ v, EvalExpr ge sp e m le (SelectOp.shlimm a n) v ∧
    Val.lessdef (Val.shl x (.Vint n)) v
  unfold SelectOp.shlimm
  split
  · rename_i h; cases eq_zero h
    refine ⟨x, ha, ?_⟩
    cases x with
    | Vint i => rw [shl_int (by decide), I32.shl_zero]; exact .lessdef_refl _
    | _ => exact .lessdef_undef _
  · split
    · exact ⟨_, op2 ha (op0 rfl) rfl, .lessdef_refl _⟩
    · rename_i hn; have hn : I32.ltu n I32.iwordsize = true := by simpa using hn
      have dfl := eval_shlimm_base ge sp e m le _ n _ ha hn
      split
      · cases inv0 ha
        exact ⟨_, op0 rfl, by rw [shl_int hn]; exact .lessdef_refl _⟩
      · split
        · rename_i h
          obtain ⟨x, hx, ⟨⟩⟩ := inv1 ha
          exact ⟨_, eval_shlimm_base ge sp e m le _ _ _ hx h,
            by simp only [eval_shift, shl_shl (a32_range _) hn h]; exact .lessdef_refl _⟩
        · exact ⟨_, dfl, .lessdef_refl _⟩
      · obtain ⟨x, hx, ⟨⟩⟩ := inv1 ha
        exact ⟨_, op1 hx rfl, by rw [mk_a32 hn]; exact .lessdef_refl _⟩
      · obtain ⟨x, hx, ⟨⟩⟩ := inv1 ha
        exact ⟨_, op1 hx rfl, by rw [mk_a32 hn]; exact .lessdef_refl _⟩
      · split
        · rename_i h
          obtain ⟨x, hx, ⟨⟩⟩ := inv1 ha
          exact ⟨_, op1 hx rfl,
            by rw [mk_a32 h, shl_shl (a32_range _) hn h]; exact .lessdef_refl _⟩
        · exact ⟨_, dfl, .lessdef_refl _⟩
      · split
        · rename_i h
          obtain ⟨x, hx, ⟨⟩⟩ := inv1 ha
          exact ⟨_, op1 hx rfl,
            by rw [mk_a32 h, shl_shl (a32_range _) hn h]; exact .lessdef_refl _⟩
        · exact ⟨_, dfl, .lessdef_refl _⟩
      · exact ⟨_, dfl, .lessdef_refl _⟩

/-- `SelectOpproof.eval_shruimm`. -/
theorem eval_shruimm (n : Int32) :
    unary_constructor_sound ge sp e m (fun a => SelectOp.shruimm a n)
      (fun x => Val.shru x (.Vint n)) := by
  intro le a x ha
  show ∃ v, EvalExpr ge sp e m le (SelectOp.shruimm a n) v ∧
    Val.lessdef (Val.shru x (.Vint n)) v
  unfold SelectOp.shruimm
  split
  · rename_i h; cases eq_zero h
    refine ⟨x, ha, ?_⟩
    cases x with
    | Vint i => rw [shru_int (by decide), I32.shru_zero]; exact .lessdef_refl _
    | _ => exact .lessdef_undef _
  · split
    · exact ⟨_, op2 ha (op0 rfl) rfl, .lessdef_refl _⟩
    · rename_i hn; have hn : I32.ltu n I32.iwordsize = true := by simpa using hn
      have dfl := eval_shruimm_base ge sp e m le _ n _ ha hn
      split
      · cases inv0 ha
        exact ⟨_, op0 rfl, by rw [shru_int hn]; exact .lessdef_refl _⟩
      · rename_i a t₁
        obtain ⟨x, hx, ⟨⟩⟩ := inv1 ha
        have hr := a32_range a
        split
        · rename_i h
          have hs := sub_range hr (Nat.le_of_lt (i32_ltu.mp h))
          refine ⟨_, op1 hx rfl, ?_⟩
          cases x <;> try exact .lessdef_undef _
          simp only [eval_shift, Val.zero_ext, width_sub]
          rw [mk_a32 hs, shl_int hr, shru_int hn, shl_int hs, I32.shru_shl _ _ _ hr hn, if_pos h]
          exact .lessdef_refl _
        · rename_i h
          have hs := sub_range (n := a.val) hn (by rw [i32_ltu] at h; omega)
          refine ⟨_, op1 hx rfl, ?_⟩
          cases x <;> try exact .lessdef_undef _
          simp only [eval_shift]
          rw [mk_a32 hs, shl_int hr, shru_int hn, shru_int hs, I32.shru_shl _ _ _ hr hn, if_neg h]
          simp only [Val.zero_ext, width_sub]
          exact .lessdef_refl _
      · split
        · rename_i h
          obtain ⟨x, hx, ⟨⟩⟩ := inv1 ha
          exact ⟨_, eval_shruimm_base ge sp e m le _ _ _ hx h,
            by simp only [eval_shift, shru_shru (a32_range _) hn h]; exact .lessdef_refl _⟩
        · exact ⟨_, dfl, .lessdef_refl _⟩
      · obtain ⟨x, hx, ⟨⟩⟩ := inv1 ha
        rename_i s _
        split
        · rename_i h
          refine ⟨_, op1 hx rfl, ?_⟩
          cases x <;> try exact .lessdef_undef _
          simp only [Val.zero_ext]
          rw [mk_a32 hn, shru_int hn, shru_int hn]
          have hs : s.toNat = (s - I32.unsigned n).toNat + n.toNat := by
            simp only [I32.unsigned] at *; omega
          rw [hs, i32_shru_zero_ext]
          exact .lessdef_refl _
        · rename_i h
          refine ⟨_, op0 rfl, ?_⟩
          cases x <;> try exact .lessdef_undef _
          simp only [Val.zero_ext]
          rw [shru_int hn, i32_shru_zero_ext_0 _ _ _ (by simp only [I32.unsigned] at h; omega)]
          exact .lessdef_refl _
      · exact ⟨_, dfl, .lessdef_refl _⟩

/-- `SelectOpproof.eval_shrimm`. -/
theorem eval_shrimm (n : Int32) :
    unary_constructor_sound ge sp e m (fun a => SelectOp.shrimm a n)
      (fun x => Val.shr x (.Vint n)) := by
  intro le a x ha
  show ∃ v, EvalExpr ge sp e m le (SelectOp.shrimm a n) v ∧
    Val.lessdef (Val.shr x (.Vint n)) v
  unfold SelectOp.shrimm
  split
  · rename_i h; cases eq_zero h
    refine ⟨x, ha, ?_⟩
    cases x with
    | Vint i => rw [shr_int (by decide), I32.shr_zero]; exact .lessdef_refl _
    | _ => exact .lessdef_undef _
  · split
    · exact ⟨_, op2 ha (op0 rfl) rfl, .lessdef_refl _⟩
    · rename_i hn; have hn : I32.ltu n I32.iwordsize = true := by simpa using hn
      have dfl := eval_shrimm_base ge sp e m le _ n _ ha hn
      split
      · cases inv0 ha
        exact ⟨_, op0 rfl, by rw [shr_int hn]; exact .lessdef_refl _⟩
      · rename_i a t₁
        obtain ⟨x, hx, ⟨⟩⟩ := inv1 ha
        have hr := a32_range a
        split
        · rename_i h
          have hs := sub_range hr (Nat.le_of_lt (i32_ltu.mp h))
          refine ⟨_, op1 hx rfl, ?_⟩
          cases x <;> try exact .lessdef_undef _
          simp only [eval_shift, Val.sign_ext, width_sub]
          rw [mk_a32 hs, shl_int hr, shr_int hn, shl_int hs, I32.shr_shl _ _ _ hr hn, if_pos h]
          exact .lessdef_refl _
        · rename_i h
          have hs := sub_range (n := a.val) hn (by rw [i32_ltu] at h; omega)
          refine ⟨_, op1 hx rfl, ?_⟩
          cases x <;> try exact .lessdef_undef _
          simp only [eval_shift]
          rw [mk_a32 hs, shl_int hr, shr_int hn, shr_int hs, I32.shr_shl _ _ _ hr hn, if_neg h]
          simp only [Val.sign_ext, width_sub]
          exact .lessdef_refl _
      · split
        · rename_i h
          obtain ⟨x, hx, ⟨⟩⟩ := inv1 ha
          exact ⟨_, eval_shrimm_base ge sp e m le _ _ _ hx h,
            by simp only [eval_shift, shr_shr (a32_range _) hn h]; exact .lessdef_refl _⟩
        · exact ⟨_, dfl, .lessdef_refl _⟩
      · split
        · rename_i s _ h
          obtain ⟨x, hx, ⟨⟩⟩ := inv1 ha
          refine ⟨_, op1 hx rfl, ?_⟩
          cases x <;> try exact .lessdef_undef _
          simp only [Val.sign_ext]
          rw [mk_a32 hn, shr_int hn, shr_int hn]
          have hw : I32.wordsize = 32 := rfl
          have hs : s.toNat = (s - I32.unsigned n).toNat + n.toNat := by
            simp only [I32.unsigned] at *; omega
          rw [hs, i32_shr_sign_ext _ _ _ (by omega)
            (by simp only [I32.unsigned] at *; omega)]
          exact .lessdef_refl _
        · exact ⟨_, dfl, .lessdef_refl _⟩
      · exact ⟨_, dfl, .lessdef_refl _⟩

/-! ## Multiplication -/

/-- `SelectOpproof.eval_mulimm_base`. -/
theorem eval_mulimm_base (n : Int32) :
    unary_constructor_sound ge sp e m (SelectOp.mulimm_base n)
      (fun x => Val.mul x (.Vint n)) := by
  intro le a x ha
  show ∃ v, _ ∧ Val.lessdef (Val.mul x (.Vint n)) v
  have dfl : ∃ v, EvalExpr ge sp e m le
      (.Eop .Omul (.Eop (.Ointconst n) .Enil ::: a ::: .Enil)) v ∧
      Val.lessdef (Val.mul x (.Vint n)) v :=
    ⟨_, op2 (op0 rfl) ha rfl, by rw [Val.mul_commut]; exact .lessdef_refl _⟩
  have hdec := I32.one_bits_decomp n
  have hrange := I32.one_bits_range n
  unfold SelectOp.mulimm_base
  split
  · rename_i i hb
    rw [hb] at hdec hrange
    simp only [List.foldr_cons, List.foldr_nil, I32.add_zero] at hdec
    have hi := hrange i (by simp)
    rw [show Val.mul x (.Vint n) = Val.shl x (.Vint i) by
      rw [← Val.shl_mul, Vone, shl_int hi, hdec]]
    exact eval_shlimm ge sp e m i le a x ha
  · rename_i i j hb
    rw [hb] at hdec hrange
    simp only [List.foldr_cons, List.foldr_nil, I32.add_zero] at hdec
    have hi := hrange i (by simp)
    have hj := hrange j (by simp)
    have hv : EvalExpr ge sp e m (x :: le) (.Eletvar 0) x := .eval_Eletvar _ 0 x (by simp)
    obtain ⟨v₁, e₁, l₁⟩ := eval_shlimm ge sp e m i _ _ _ hv
    obtain ⟨v₂, e₂, l₂⟩ := eval_shlimm ge sp e m j _ _ _ hv
    obtain ⟨v, ev, lv⟩ := eval_add ge sp e m _ _ _ _ _ e₁ e₂
    refine ⟨v, .eval_Elet _ _ _ _ _ ha ev, ?_⟩
    have hsem : Val.mul x (.Vint n) =
        Val.add (Val.shl x (.Vint i)) (Val.shl x (.Vint j)) := by
      rw [← Val.shl_mul x (.Vint i), ← Val.shl_mul x (.Vint j), ← Val.mul_add_distr_r, Vone,
        shl_int hi, shl_int hj, ← hdec]
      rfl
    rw [hsem]
    exact Val.lessdef_trans _ _ _ (Val.add_lessdef _ _ _ _ l₁ l₂) lv
  · exact dfl

/-- `SelectOpproof.eval_mulimm`. -/
theorem eval_mulimm (n : Int32) :
    unary_constructor_sound ge sp e m (SelectOp.mulimm n)
      (fun x => Val.mul x (.Vint n)) := by
  intro le a x ha
  show ∃ v, _ ∧ Val.lessdef (Val.mul x (.Vint n)) v
  unfold SelectOp.mulimm
  split
  · rename_i h; cases eq_zero h
    refine ⟨_, op0 rfl, ?_⟩
    cases x with
    | Vint i =>
        show Val.lessdef (.Vint (I32.mul i I32.zero)) _
        rw [I32.mul_zero]; exact .lessdef_refl _
    | _ => exact .lessdef_undef _
  · split
    · rename_i h
      have hn : n = I32.one := by simpa [I32.eq] using h
      subst hn
      refine ⟨x, ha, ?_⟩
      cases x with
      | Vint i =>
          show Val.lessdef (.Vint (I32.mul i I32.one)) _
          rw [I32.mul_one]; exact .lessdef_refl _
      | _ => exact .lessdef_undef _
    · split
      · cases inv0 ha
        exact ⟨_, op0 rfl, by rw [I32.mul_commut]; exact .lessdef_refl _⟩
      · obtain ⟨x, hx, ⟨⟩⟩ := inv1 ha
        rw [Val.mul_add_distr_l]
        obtain ⟨v, ev, lv⟩ := eval_mulimm_base ge sp e m n _ _ _ hx
        obtain ⟨w, ew, lw⟩ := eval_addimm ge sp e m (I32.mul n _) _ _ _ ev
        refine ⟨w, ew, Val.lessdef_trans _ _ _ (Val.add_lessdef _ _ _ _ lv ?_) lw⟩
        rw [I32.mul_commut]; exact .lessdef_refl _
      · exact eval_mulimm_base ge sp e m n _ _ _ ha

/-- `SelectOpproof.eval_mul`. -/
theorem eval_mul : binary_constructor_sound ge sp e m SelectOp.mul Val.mul := by
  intro le a x b y ha hb
  unfold SelectOp.mul
  split
  · cases inv0 ha
    rw [Val.mul_commut]
    exact eval_mulimm ge sp e m _ le _ _ hb
  · cases inv0 hb
    exact eval_mulimm ge sp e m _ le _ _ ha
  · exact ⟨_, op2 ha hb rfl, .lessdef_refl _⟩

omit [ExternalCalls] in
/-- The high word of the full signed product. -/
private theorem mulhs_loword (x y : Int32) :
    I64.loword (I64.shr' (I64.mul (I64.repr (I32.signed x)) (I64.repr (I32.signed y)))
      (I32.repr 32)) = I32.mulhs x y := by
  have hx := BitVec.toInt_lt (x := x); have hx' := BitVec.le_toInt (x := x)
  have hy := BitVec.toInt_lt (x := y); have hy' := BitVec.le_toInt (x := y)
  have b1 : x.toInt * y.toInt ≤ 2 ^ 62 := by
    have := Int.mul_le_mul_of_natAbs_le (x := x.toInt) (y := y.toInt)
      (s := 2 ^ 31) (t := 2 ^ 31) (by omega) (by omega)
    omega
  have b2 : -(2 ^ 62) ≤ x.toInt * y.toInt := by
    have := Int.neg_mul_le_mul (x := x.toInt) (y := y.toInt) (s := 2 ^ 31) (t := 2 ^ 31)
      (by omega) (by omega) (by omega) (by omega)
    omega
  have hmul : I64.mul (I64.repr (I32.signed x)) (I64.repr (I32.signed y)) =
      BitVec.ofInt 64 (x.toInt * y.toInt) := (BitVec.ofInt_mul ..).symm
  have hs : (BitVec.ofInt 64 (x.toInt * y.toInt)).toInt = x.toInt * y.toInt := by
    rw [BitVec.toInt_ofInt, Int.bmod_def]; omega
  rw [hmul, i64_shr', show (I32.repr 32).toNat = 32 from rfl]
  apply BitVec.eq_of_toInt_eq
  have hsar : (BitVec.sshiftRight (BitVec.ofInt 64 (x.toInt * y.toInt)) 32) =
      BitVec.ofInt 64 (x.toInt * y.toInt / 2 ^ 32) := by
    apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_sshiftRight, hs, Int.shiftRight_eq_div_pow, BitVec.toInt_ofInt,
      Int.bmod_def]
    omega
  rw [hsar]
  show (BitVec.setWidth 32 (BitVec.ofInt 64 _)).toInt =
    (BitVec.ofInt 32 (Int.fdiv (x.toInt * y.toInt) (2 ^ 32))).toInt
  rw [Int.fdiv_eq_ediv_of_nonneg _ (by decide)]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofInt]
  omega

omit [ExternalCalls] in
/-- The high word of the full unsigned product. -/
private theorem mulhu_loword (x y : Int32) :
    I64.loword (I64.shru' (I64.mul (I64.repr (I32.unsigned x)) (I64.repr (I32.unsigned y)))
      (I32.repr 32)) = I32.mulhu x y := by
  have hmul : I64.mul (I64.repr (I32.unsigned x)) (I64.repr (I32.unsigned y)) = I64.mul' x y :=
    (BitVec.ofInt_mul ..).symm
  rw [hmul, i64_shru', I64.mul'_mulhu]
  exact I64.hi_ofwords _ _

omit [ExternalCalls] in
private theorem extend_zero (x : Extension) (n : Int32) :
    eval_extend x (.Vint n) (mk_amount64 I32.zero) =
      match x with
      | .Xsgn32 => .Vlong (I64.repr (I32.signed n))
      | .Xuns32 => .Vlong (I64.repr (I32.unsigned n)) := by
  cases x <;> simp only [eval_extend, Val.longofint, Val.longofintu, Val.shll,
    show (mk_amount64 I32.zero).val = I32.zero from rfl,
    show I32.ltu I32.zero I64.iwordsize' = true from rfl, if_true, I64.shl'_zero]

/-- `SelectOpproof.eval_mulhs`. -/
theorem eval_mulhs : binary_constructor_sound ge sp e m SelectOp.mulhs Val.mulhs := by
  intro le a x b y ha hb
  refine ⟨_, op1 (op1 (op2 (op1 ha rfl) (op1 hb rfl) rfl) rfl) rfl, ?_⟩
  cases x <;> try exact .lessdef_undef _
  cases y <;> try exact .lessdef_undef _
  rw [extend_zero, extend_zero]
  show Val.lessdef _ (.Vint (I64.loword (I64.shr' _ (I32.repr 32))))
  rw [mulhs_loword]
  exact .lessdef_refl _

/-- `SelectOpproof.eval_mulhu`. -/
theorem eval_mulhu : binary_constructor_sound ge sp e m SelectOp.mulhu Val.mulhu := by
  intro le a x b y ha hb
  refine ⟨_, op1 (op1 (op2 (op1 ha rfl) (op1 hb rfl) rfl) rfl) rfl, ?_⟩
  cases x <;> try exact .lessdef_undef _
  cases y <;> try exact .lessdef_undef _
  rw [extend_zero, extend_zero]
  show Val.lessdef _ (.Vint (I64.loword (I64.shru' _ (I32.repr 32))))
  rw [mulhu_loword]
  exact .lessdef_refl _

/-! ## Integer conversions -/

/-- `SelectOpproof.eval_zero_ext`. -/
theorem eval_zero_ext (sz : Int) (_hsz : 0 ≤ sz) :
    unary_constructor_sound ge sp e m (SelectOp.zero_ext sz) (Val.zero_ext sz.toNat) := by
  intro le a x ha
  unfold SelectOp.zero_ext
  split
  · cases inv0 ha
    exact ⟨_, op0 rfl, .lessdef_refl _⟩
  · obtain ⟨x, hx, ⟨⟩⟩ := inv1 ha
    exact ⟨_, op1 hx rfl, .lessdef_refl _⟩
  · rename_i a t₁
    split
    · rename_i h
      obtain ⟨x, hx, ⟨⟩⟩ := inv1 ha
      refine ⟨_, op1 hx rfl, ?_⟩
      cases x <;> try exact .lessdef_undef _
      simp only [eval_shift, Val.zero_ext]
      rw [shl_int (a32_range a), shl_int (a32_range a), i32_shl_zero_ext,
        show (sz - I32.unsigned a.val).toNat + a.val.toNat = sz.toNat by
          simp only [I32.unsigned] at *; omega]
      exact .lessdef_refl _
    · exact ⟨_, op1 ha rfl, .lessdef_refl _⟩
  · exact ⟨_, op1 ha rfl, .lessdef_refl _⟩

/-- `SelectOpproof.eval_sign_ext`. -/
theorem eval_sign_ext (sz : Int) (_hsz : 0 < sz) :
    unary_constructor_sound ge sp e m (SelectOp.sign_ext sz) (Val.sign_ext sz.toNat) := by
  intro le a x ha
  unfold SelectOp.sign_ext
  split
  · cases inv0 ha
    exact ⟨_, op0 rfl, .lessdef_refl _⟩
  · obtain ⟨x, hx, ⟨⟩⟩ := inv1 ha
    exact ⟨_, op1 hx rfl, .lessdef_refl _⟩
  · rename_i a t₁
    split
    · rename_i h
      obtain ⟨x, hx, ⟨⟩⟩ := inv1 ha
      refine ⟨_, op1 hx rfl, ?_⟩
      cases x <;> try exact .lessdef_undef _
      simp only [eval_shift, Val.sign_ext]
      rw [shl_int (a32_range a), shl_int (a32_range a), i32_shl_sign_ext _ _ _ (by omega),
        show (sz - I32.unsigned a.val).toNat + a.val.toNat = sz.toNat by
          simp only [I32.unsigned] at *; omega]
      exact .lessdef_refl _
    · exact ⟨_, op1 ha rfl, .lessdef_refl _⟩
  · exact ⟨_, op1 ha rfl, .lessdef_refl _⟩

/-- `SelectOpproof.eval_cast8signed`. -/
theorem eval_cast8signed :
    unary_constructor_sound ge sp e m SelectOp.cast8signed (Val.sign_ext 8) :=
  eval_sign_ext ge sp e m 8 (by decide)

/-- `SelectOpproof.eval_cast8unsigned`. -/
theorem eval_cast8unsigned :
    unary_constructor_sound ge sp e m SelectOp.cast8unsigned (Val.zero_ext 8) :=
  eval_zero_ext ge sp e m 8 (by decide)

/-- `SelectOpproof.eval_cast16signed`. -/
theorem eval_cast16signed :
    unary_constructor_sound ge sp e m SelectOp.cast16signed (Val.sign_ext 16) :=
  eval_sign_ext ge sp e m 16 (by decide)

/-- `SelectOpproof.eval_cast16unsigned`. -/
theorem eval_cast16unsigned :
    unary_constructor_sound ge sp e m SelectOp.cast16unsigned (Val.zero_ext 16) :=
  eval_zero_ext ge sp e m 16 (by decide)

/-! ## Bitwise not, and, or, xor -/

/-- `SelectOpproof.eval_notint`. -/
theorem eval_notint : unary_constructor_sound ge sp e m SelectOp.notint Val.notint := by
  have inv : ∀ v, Val.lessdef (Val.notint (Val.notint v)) v := by
    intro v
    cases v <;> try exact .lessdef_undef _
    simp only [Val.notint, I32.not_involutive]
    exact .lessdef_refl _
  intro le a x ha
  unfold SelectOp.notint
  split
  · cases inv0 ha
    exact ⟨_, op0 rfl, .lessdef_refl _⟩
  · obtain ⟨x, hx, ⟨⟩⟩ := inv1 ha
    exact ⟨_, op1 hx rfl, .lessdef_refl _⟩
  · obtain ⟨x, hx, ⟨⟩⟩ := inv1 ha
    exact ⟨_, hx, inv x⟩
  · obtain ⟨x, hx, ⟨⟩⟩ := inv1 ha
    exact ⟨_, op1 hx rfl, inv _⟩
  · obtain ⟨x, y, hx, hy, ⟨⟩⟩ := inv2 ha
    refine ⟨_, op2 hy hx rfl, ?_⟩
    cases x <;> cases y <;> try exact .lessdef_undef _
    simp only [Val.notint, Val.and, Val.or, I32.not_and_or_not, I32.not_involutive]
    rw [I32.or_commut]; exact .lessdef_refl _
  · obtain ⟨x, y, hx, hy, ⟨⟩⟩ := inv2 ha
    refine ⟨_, op2 hy hx rfl, ?_⟩
    cases x <;> cases y <;> try exact .lessdef_undef _
    simp only [Val.notint, Val.and, Val.or, I32.not_or_and_not, I32.not_involutive]
    rw [I32.and_commut]; exact .lessdef_refl _
  · obtain ⟨x, y, hx, hy, ⟨⟩⟩ := inv2 ha
    refine ⟨_, op2 hx hy rfl, ?_⟩
    rw [Val.not_xor, Val.not_xor, Val.xor_assoc]; exact .lessdef_refl _
  · obtain ⟨x, y, hx, hy, ⟨⟩⟩ := inv2 ha
    refine ⟨_, op2 hx hy rfl, ?_⟩
    cases x <;> cases y <;> try exact .lessdef_undef _
    simp only [Val.notint, Val.xor, I32.not, I32.xor_assoc, I32.xor_idem, I32.xor_zero]
    exact .lessdef_refl _
  · exact ⟨_, op1 ha rfl, .lessdef_refl _⟩

/-- `SelectOpproof.eval_andimm_base`. -/
theorem eval_andimm_base (n : Int32) :
    unary_constructor_sound ge sp e m (SelectOp.andimm_base n)
      (fun x => Val.and x (.Vint n)) := by
  intro le a x ha
  show ∃ v, _ ∧ Val.lessdef (Val.and x (.Vint n)) v
  unfold SelectOp.andimm_base
  split
  · rename_i h; cases eq_zero h
    refine ⟨_, op0 rfl, ?_⟩
    cases x <;> try exact .lessdef_undef _
    simp only [Val.and, I32.and_zero]; exact .lessdef_refl _
  · split
    · rename_i h
      have hn : n = I32.mone := by simpa [I32.eq] using h
      subst hn
      refine ⟨x, ha, ?_⟩
      cases x <;> try exact .lessdef_undef _
      simp only [Val.and, I32.and_mone]; exact .lessdef_refl _
    · split
      · rename_i s hs
        obtain ⟨h0, hn⟩ := Z_is_power2m1_sound hs
        have hn : n = I32.repr ((2 ^ s.toNat - 1 : Nat) : Int) := by
          rw [← I32.repr_unsigned n, hn]
          congr 1
          have := Nat.one_le_two_pow (n := s.toNat)
          rw [Int.natCast_sub this]; simp
        rw [hn, ← Val.zero_ext_and]
        exact eval_zero_ext ge sp e m s h0 le a x ha
      · exact ⟨_, op1 ha rfl, .lessdef_refl _⟩

/-- `SelectOpproof.eval_andimm`. -/
theorem eval_andimm (n : Int32) :
    unary_constructor_sound ge sp e m (SelectOp.andimm n)
      (fun x => Val.and x (.Vint n)) := by
  intro le a x ha
  show ∃ v, _ ∧ Val.lessdef (Val.and x (.Vint n)) v
  unfold SelectOp.andimm
  split
  · cases inv0 ha
    exact ⟨_, op0 rfl, by rw [I32.and_commut]; exact .lessdef_refl _⟩
  · obtain ⟨x, hx, ⟨⟩⟩ := inv1 ha
    rw [Val.and_assoc, I32.and_commut n]
    exact eval_andimm_base ge sp e m _ le _ _ hx
  · split
    · obtain ⟨x, hx, ⟨⟩⟩ := inv1 ha
      rw [Val.zero_ext_and, Val.and_assoc, I32.and_commut n]
      exact eval_andimm_base ge sp e m _ le _ _ hx
    · exact eval_andimm_base ge sp e m _ le _ _ ha
  · exact eval_andimm_base ge sp e m _ le _ _ ha

/-- `SelectOpproof.eval_and`. -/
theorem eval_and : binary_constructor_sound ge sp e m SelectOp.and Val.and := by
  intro le a x b y ha hb
  unfold SelectOp.and
  split
  · cases inv0 ha
    rw [Val.and_commut]; exact eval_andimm ge sp e m _ le _ _ hb
  · cases inv0 hb
    exact eval_andimm ge sp e m _ le _ _ ha
  · obtain ⟨x, hx, ⟨⟩⟩ := inv1 ha
    rw [Val.and_commut]; exact ⟨_, op2 hb hx rfl, .lessdef_refl _⟩
  · obtain ⟨y, hy, ⟨⟩⟩ := inv1 hb
    exact ⟨_, op2 ha hy rfl, .lessdef_refl _⟩
  · obtain ⟨x, hx, ⟨⟩⟩ := inv1 ha
    rw [Val.and_commut]; exact ⟨_, op2 hb hx rfl, .lessdef_refl _⟩
  · obtain ⟨y, hy, ⟨⟩⟩ := inv1 hb
    exact ⟨_, op2 ha hy rfl, .lessdef_refl _⟩
  · obtain ⟨x, hx, ⟨⟩⟩ := inv1 ha
    rw [Val.and_commut]; exact ⟨_, op2 hb hx rfl, .lessdef_refl _⟩
  · obtain ⟨y, hy, ⟨⟩⟩ := inv1 hb
    exact ⟨_, op2 ha hy rfl, .lessdef_refl _⟩
  · exact ⟨_, op2 ha hb rfl, .lessdef_refl _⟩

/-- `SelectOpproof.eval_orimm`. -/
theorem eval_orimm (n : Int32) :
    unary_constructor_sound ge sp e m (SelectOp.orimm n)
      (fun x => Val.or x (.Vint n)) := by
  intro le a x ha
  show ∃ v, _ ∧ Val.lessdef (Val.or x (.Vint n)) v
  unfold SelectOp.orimm
  split
  · rename_i h; cases eq_zero h
    refine ⟨x, ha, ?_⟩
    cases x <;> try exact .lessdef_undef _
    simp only [Val.or, I32.or_zero]; exact .lessdef_refl _
  · split
    · rename_i h
      have hn : n = I32.mone := by simpa [I32.eq] using h
      subst hn
      refine ⟨_, op0 rfl, ?_⟩
      cases x <;> try exact .lessdef_undef _
      simp only [Val.or, I32.or_mone]; exact .lessdef_refl _
    · split
      · cases inv0 ha
        exact ⟨_, op0 rfl, by rw [I32.or_commut]; exact .lessdef_refl _⟩
      · obtain ⟨x, hx, ⟨⟩⟩ := inv1 ha
        rw [Val.or_assoc, show Val.or (.Vint _) (.Vint n) = Val.Vint (I32.or _ n) from rfl,
          I32.or_commut _ n]
        exact ⟨_, op1 hx rfl, .lessdef_refl _⟩
      · exact ⟨_, op1 ha rfl, .lessdef_refl _⟩

/-- `SelectOpproof.eval_same_expr`. -/
theorem eval_same_expr (a₁ a₂ : Expr) (le : Letenv) (v₁ v₂ : Val)
    (hsame : SelectOp.same_expr_pure a₁ a₂ = true)
    (ha₁ : EvalExpr ge sp e m le a₁ v₁) (ha₂ : EvalExpr ge sp e m le a₂ v₂) :
    a₁ = a₂ ∧ v₁ = v₂ := by
  unfold SelectOp.same_expr_pure at hsame
  split at hsame
  · cases of_decide_eq_true hsame
    refine ⟨rfl, ?_⟩
    cases ha₁ with
    | eval_Evar _ _ _ h₁ => cases ha₂ with
      | eval_Evar _ _ _ h₂ => exact Option.some.inj (h₁.symm.trans h₂)
  · cases hsame

omit [ExternalCalls] in
private theorem or_ror_lessdef (x : Val) (a₁ a₂ : Amount32)
    (h : I32.add a₁.val a₂.val = I32.iwordsize) :
    Val.lessdef (Val.or (Val.shl x (.Vint a₁.val)) (Val.shru x (.Vint a₂.val)))
      (Val.ror x (.Vint a₂.val)) := by
  cases x <;> try exact .lessdef_undef _
  rw [shl_int (a32_range a₁), shru_int (a32_range a₂)]
  simp only [Val.or, Val.ror]
  rw [← I32.or_ror _ _ _ (a32_range a₁) (a32_range a₂) h]
  exact .lessdef_refl _

/-- `SelectOpproof.eval_or`. -/
theorem eval_or : binary_constructor_sound ge sp e m SelectOp.or Val.or := by
  intro le a x b y ha hb
  unfold SelectOp.or
  split
  · cases inv0 ha
    rw [Val.or_commut]; exact eval_orimm ge sp e m _ le _ _ hb
  · cases inv0 hb
    exact eval_orimm ge sp e m _ le _ _ ha
  · obtain ⟨x, hx, ⟨⟩⟩ := inv1 ha
    rw [Val.or_commut]; exact ⟨_, op2 hb hx rfl, .lessdef_refl _⟩
  · obtain ⟨y, hy, ⟨⟩⟩ := inv1 hb
    exact ⟨_, op2 ha hy rfl, .lessdef_refl _⟩
  · obtain ⟨x, hx, ⟨⟩⟩ := inv1 ha
    rw [Val.or_commut]; exact ⟨_, op2 hb hx rfl, .lessdef_refl _⟩
  · obtain ⟨y, hy, ⟨⟩⟩ := inv1 hb
    exact ⟨_, op2 ha hy rfl, .lessdef_refl _⟩
  · split
    · rename_i h
      simp only [Bool.and_eq_true, I32.eq, beq_iff_eq] at h
      obtain ⟨x, hx, ⟨⟩⟩ := inv1 ha
      obtain ⟨y, hy, ⟨⟩⟩ := inv1 hb
      obtain ⟨-, rfl⟩ := eval_same_expr ge sp e m _ _ _ _ _ h.2 hx hy
      exact ⟨_, op1 hy rfl, or_ror_lessdef _ _ _ h.1⟩
    · obtain ⟨y, hy, ⟨⟩⟩ := inv1 hb
      exact ⟨_, op2 ha hy rfl, .lessdef_refl _⟩
  · split
    · rename_i h
      simp only [Bool.and_eq_true, I32.eq, beq_iff_eq] at h
      obtain ⟨x, hx, ⟨⟩⟩ := inv1 ha
      obtain ⟨y, hy, ⟨⟩⟩ := inv1 hb
      obtain ⟨-, rfl⟩ := eval_same_expr ge sp e m _ _ _ _ _ h.2 hx hy
      exact ⟨_, op1 hx rfl, by rw [Val.or_commut]; exact or_ror_lessdef _ _ _ h.1⟩
    · obtain ⟨y, hy, ⟨⟩⟩ := inv1 hb
      exact ⟨_, op2 ha hy rfl, .lessdef_refl _⟩
  · obtain ⟨x, hx, ⟨⟩⟩ := inv1 ha
    rw [Val.or_commut]; exact ⟨_, op2 hb hx rfl, .lessdef_refl _⟩
  · obtain ⟨y, hy, ⟨⟩⟩ := inv1 hb
    exact ⟨_, op2 ha hy rfl, .lessdef_refl _⟩
  · exact ⟨_, op2 ha hb rfl, .lessdef_refl _⟩

/-- `SelectOpproof.eval_xorimm_base`. -/
theorem eval_xorimm_base (n : Int32) :
    unary_constructor_sound ge sp e m (SelectOp.xorimm_base n)
      (fun x => Val.xor x (.Vint n)) := by
  intro le a x ha
  show ∃ v, _ ∧ Val.lessdef (Val.xor x (.Vint n)) v
  unfold SelectOp.xorimm_base
  split
  · rename_i h; cases eq_zero h
    refine ⟨x, ha, ?_⟩
    cases x <;> try exact .lessdef_undef _
    simp only [Val.xor, I32.xor_zero]; exact .lessdef_refl _
  · split
    · rename_i h
      have hn : n = I32.mone := by simpa [I32.eq] using h
      subst hn
      rw [← Val.not_xor]
      exact eval_notint ge sp e m le a x ha
    · exact ⟨_, op1 ha rfl, .lessdef_refl _⟩

/-- `SelectOpproof.eval_xorimm`. -/
theorem eval_xorimm (n : Int32) :
    unary_constructor_sound ge sp e m (SelectOp.xorimm n)
      (fun x => Val.xor x (.Vint n)) := by
  intro le a x ha
  show ∃ v, _ ∧ Val.lessdef (Val.xor x (.Vint n)) v
  unfold SelectOp.xorimm
  split
  · cases inv0 ha
    exact ⟨_, op0 rfl, by rw [I32.xor_commut]; exact .lessdef_refl _⟩
  · obtain ⟨x, hx, ⟨⟩⟩ := inv1 ha
    rw [Val.xor_assoc, I32.xor_commut n]
    exact eval_xorimm_base ge sp e m _ le _ _ hx
  · exact eval_xorimm_base ge sp e m _ le _ _ ha

/-- `SelectOpproof.eval_xor`. -/
theorem eval_xor : binary_constructor_sound ge sp e m SelectOp.xor Val.xor := by
  intro le a x b y ha hb
  unfold SelectOp.xor
  split
  · cases inv0 ha
    rw [Val.xor_commut]; exact eval_xorimm ge sp e m _ le _ _ hb
  · cases inv0 hb
    exact eval_xorimm ge sp e m _ le _ _ ha
  · obtain ⟨x, hx, ⟨⟩⟩ := inv1 ha
    rw [Val.xor_commut]; exact ⟨_, op2 hb hx rfl, .lessdef_refl _⟩
  · obtain ⟨y, hy, ⟨⟩⟩ := inv1 hb
    exact ⟨_, op2 ha hy rfl, .lessdef_refl _⟩
  · obtain ⟨x, hx, ⟨⟩⟩ := inv1 ha
    rw [Val.xor_commut]; exact ⟨_, op2 hb hx rfl, .lessdef_refl _⟩
  · obtain ⟨y, hy, ⟨⟩⟩ := inv1 hb
    exact ⟨_, op2 ha hy rfl, .lessdef_refl _⟩
  · obtain ⟨x, hx, ⟨⟩⟩ := inv1 ha
    rw [Val.xor_commut]; exact ⟨_, op2 hb hx rfl, .lessdef_refl _⟩
  · obtain ⟨y, hy, ⟨⟩⟩ := inv1 hb
    exact ⟨_, op2 ha hy rfl, .lessdef_refl _⟩
  · exact ⟨_, op2 ha hb rfl, .lessdef_refl _⟩

/-! ## Integer division and modulus -/

/-- `SelectOpproof.eval_divs_base`. -/
theorem eval_divs_base (le : Letenv) (a b : Expr) (x y z : Val)
    (ha : EvalExpr ge sp e m le a x) (hb : EvalExpr ge sp e m le b y)
    (h : Val.divs x y = some z) :
    ∃ v, EvalExpr ge sp e m le (SelectOp.divs_base a b) v ∧ Val.lessdef z v :=
  ⟨z, op2 ha hb h, .lessdef_refl _⟩

/-- `SelectOpproof.eval_divu_base`. -/
theorem eval_divu_base (le : Letenv) (a b : Expr) (x y z : Val)
    (ha : EvalExpr ge sp e m le a x) (hb : EvalExpr ge sp e m le b y)
    (h : Val.divu x y = some z) :
    ∃ v, EvalExpr ge sp e m le (SelectOp.divu_base a b) v ∧ Val.lessdef z v :=
  ⟨z, op2 ha hb h, .lessdef_refl _⟩

private theorem eval_mod_aux (le : Letenv) (divop : Operation) (a b : Expr) (x y q : Val)
    (ha : EvalExpr ge sp e m le a x) (hb : EvalExpr ge sp e m le b y)
    (h : eval_operation ge sp divop [x, y] m = some q) :
    EvalExpr ge sp e m le (SelectOp.mod_aux divop a b) (Val.sub x (Val.mul q y)) := by
  have h0 : EvalExpr ge sp e m (y :: x :: le) (.Eletvar 0) y := .eval_Eletvar _ 0 y (by simp)
  have h1 : EvalExpr ge sp e m (y :: x :: le) (.Eletvar 1) x := .eval_Eletvar _ 1 x (by simp)
  exact .eval_Elet _ _ _ _ _ ha (.eval_Elet _ _ _ _ _ (eval_lift hb)
    (op3 h1 (op2 h1 h0 h) h0 rfl))

/-- `SelectOpproof.eval_mods_base`. -/
theorem eval_mods_base (le : Letenv) (a b : Expr) (x y z : Val)
    (ha : EvalExpr ge sp e m le a x) (hb : EvalExpr ge sp e m le b y)
    (h : Val.mods x y = some z) :
    ∃ v, EvalExpr ge sp e m le (SelectOp.mods_base a b) v ∧ Val.lessdef z v := by
  obtain ⟨q, hq, rfl⟩ := Val.mods_divs x y z h
  exact ⟨_, eval_mod_aux ge sp e m le .Odiv a b x y q ha hb hq, .lessdef_refl _⟩

/-- `SelectOpproof.eval_modu_base`. -/
theorem eval_modu_base (le : Letenv) (a b : Expr) (x y z : Val)
    (ha : EvalExpr ge sp e m le a x) (hb : EvalExpr ge sp e m le b y)
    (h : Val.modu x y = some z) :
    ∃ v, EvalExpr ge sp e m le (SelectOp.modu_base a b) v ∧ Val.lessdef z v := by
  obtain ⟨q, hq, rfl⟩ := Val.modu_divu x y z h
  exact ⟨_, eval_mod_aux ge sp e m le .Odivu a b x y q ha hb hq, .lessdef_refl _⟩

/-- `SelectOpproof.eval_shrximm`. -/
theorem eval_shrximm (le : Letenv) (a : Expr) (n : Int32) (x z : Val)
    (ha : EvalExpr ge sp e m le a x) (h : Val.shrx x (.Vint n) = some z) :
    ∃ v, EvalExpr ge sp e m le (SelectOp.shrximm a n) v ∧ Val.lessdef z v := by
  unfold SelectOp.shrximm
  split
  · rename_i h0; cases eq_zero h0
    refine ⟨x, ha, ?_⟩
    cases x with
    | Vint i =>
        have h : some (Val.Vint (I32.shrx i I32.zero)) = some z := h
        rw [I32.shrx_zero] at h
        cases h
        exact .lessdef_refl _
    | _ => cases h
  · exact ⟨z, op1 ha h, .lessdef_refl _⟩

/-! ## General shifts -/

/-- `SelectOpproof.eval_shl`. -/
theorem eval_shl : binary_constructor_sound ge sp e m SelectOp.shl Val.shl := by
  intro le a x b y ha hb
  unfold SelectOp.shl
  split
  · cases inv0 hb
    exact eval_shlimm ge sp e m _ le _ _ ha
  · exact ⟨_, op2 ha hb rfl, .lessdef_refl _⟩

/-- `SelectOpproof.eval_shr`. -/
theorem eval_shr : binary_constructor_sound ge sp e m SelectOp.shr Val.shr := by
  intro le a x b y ha hb
  unfold SelectOp.shr
  split
  · cases inv0 hb
    exact eval_shrimm ge sp e m _ le _ _ ha
  · exact ⟨_, op2 ha hb rfl, .lessdef_refl _⟩

/-- `SelectOpproof.eval_shru`. -/
theorem eval_shru : binary_constructor_sound ge sp e m SelectOp.shru Val.shru := by
  intro le a x b y ha hb
  unfold SelectOp.shru
  split
  · cases inv0 hb
    exact eval_shruimm ge sp e m _ le _ _ ha
  · exact ⟨_, op2 ha hb rfl, .lessdef_refl _⟩

/-! ## Floating-point arithmetic -/

/-- `SelectOpproof.eval_negf`. -/
theorem eval_negf : unary_constructor_sound ge sp e m SelectOp.negf Val.negf :=
  fun _ _ _ ha => ⟨_, op1 ha rfl, .lessdef_refl _⟩

/-- `SelectOpproof.eval_absf`. -/
theorem eval_absf : unary_constructor_sound ge sp e m SelectOp.absf Val.absf :=
  fun _ _ _ ha => ⟨_, op1 ha rfl, .lessdef_refl _⟩

/-- `SelectOpproof.eval_addf`. -/
theorem eval_addf : binary_constructor_sound ge sp e m SelectOp.addf (FP64.lift FP64.add) :=
  fun _ _ _ _ _ ha hb => ⟨_, op2 ha hb rfl, .lessdef_refl _⟩

/-- `SelectOpproof.eval_subf`. -/
theorem eval_subf : binary_constructor_sound ge sp e m SelectOp.subf (FP64.lift FP64.sub) :=
  fun _ _ _ _ _ ha hb => ⟨_, op2 ha hb rfl, .lessdef_refl _⟩

/-- `SelectOpproof.eval_mulf`. -/
theorem eval_mulf : binary_constructor_sound ge sp e m SelectOp.mulf (FP64.lift FP64.mul) :=
  fun _ _ _ _ _ ha hb => ⟨_, op2 ha hb rfl, .lessdef_refl _⟩

/-- `SelectOpproof.eval_negfs`. -/
theorem eval_negfs : unary_constructor_sound ge sp e m SelectOp.negfs Val.negfs :=
  fun _ _ _ ha => ⟨_, op1 ha rfl, .lessdef_refl _⟩

/-- `SelectOpproof.eval_absfs`. -/
theorem eval_absfs : unary_constructor_sound ge sp e m SelectOp.absfs Val.absfs :=
  fun _ _ _ ha => ⟨_, op1 ha rfl, .lessdef_refl _⟩

/-- `SelectOpproof.eval_addfs`. -/
theorem eval_addfs : binary_constructor_sound ge sp e m SelectOp.addfs (FP32.lift FP32.add) :=
  fun _ _ _ _ _ ha hb => ⟨_, op2 ha hb rfl, .lessdef_refl _⟩

/-- `SelectOpproof.eval_subfs`. -/
theorem eval_subfs : binary_constructor_sound ge sp e m SelectOp.subfs (FP32.lift FP32.sub) :=
  fun _ _ _ _ _ ha hb => ⟨_, op2 ha hb rfl, .lessdef_refl _⟩

/-- `SelectOpproof.eval_mulfs`. -/
theorem eval_mulfs : binary_constructor_sound ge sp e m SelectOp.mulfs (FP32.lift FP32.mul) :=
  fun _ _ _ _ _ ha hb => ⟨_, op2 ha hb rfl, .lessdef_refl _⟩

/-! ## Comparisons -/

section CompImm

variable (default : Comparison → Int32 → Condition)
variable (intsem : Comparison → Int32 → Int32 → Bool)
variable (sem : Comparison → Val → Val → Val)

/-- `SelectOpproof.eval_compimm`. -/
theorem eval_compimm
    (sem_int : ∀ c x y, sem c (.Vint x) (.Vint y) = Val.of_bool (intsem c x y))
    (sem_undef : ∀ c v, sem c .Vundef v = .Vundef)
    (sem_eq : ∀ x y, sem .Ceq (.Vint x) (.Vint y) = Val.of_bool (I32.eq x y))
    (sem_ne : ∀ x y, sem .Cne (.Vint x) (.Vint y) = Val.of_bool (!I32.eq x y))
    (sem_default : ∀ c v n, sem c v (.Vint n) =
      Val.of_optbool (eval_condition (default c n) [v] m))
    (le : Letenv) (c : Comparison) (a : Expr) (n₂ : Int32) (x : Val)
    (ha : EvalExpr ge sp e m le a x) :
    ∃ v, EvalExpr ge sp e m le (SelectOp.compimm default intsem c a n₂) v ∧
      Val.lessdef (sem c x (.Vint n₂)) v := by
  have dfl : ∀ (c : Comparison), ∃ v,
      EvalExpr ge sp e m le (.Eop (.Ocmp (default c n₂)) (a ::: .Enil)) v ∧
      Val.lessdef (sem c x (.Vint n₂)) v :=
    fun c => ⟨_, op1 ha rfl, Val.lessdef_same _ _ (sem_default c x n₂)⟩
  unfold SelectOp.compimm
  split
  · -- constant
    cases inv0 ha
    refine ⟨_, op0 rfl, Val.lessdef_same _ _ ?_⟩
    rw [sem_int]
    cases intsem c _ n₂ <;> rfl
  · -- eq cmp
    rename_i c el
    cases ha with
    | eval_Eop _ _ _ vl _ hargs hop =>
      cases hop
      split
      · rename_i h; subst h
        refine ⟨_, .eval_Eop _ _ _ vl _ hargs rfl, Val.lessdef_same _ _ ?_⟩
        rw [eval_negate_condition]
        rcases eval_condition c vl m with _ | _ | _
        · exact sem_undef _ _
        · exact sem_eq I32.zero I32.zero
        · exact sem_eq I32.one I32.zero
      · split
        · rename_i h; subst h
          refine ⟨_, .eval_Eop _ _ _ vl _ hargs rfl, Val.lessdef_same _ _ ?_⟩
          rcases eval_condition c vl m with _ | _ | _
          · exact sem_undef _ _
          · exact sem_eq I32.zero I32.one
          · exact sem_eq I32.one I32.one
        · rename_i h0 h1
          refine ⟨_, op0 rfl, ?_⟩
          rcases eval_condition c vl m with _ | _ | _
          · exact (sem_undef _ _).symm ▸ Val.lessdef.lessdef_undef _
          · refine Val.lessdef_same _ _ ((sem_eq I32.zero n₂).trans ?_)
            rw [show I32.eq I32.zero n₂ = false by simpa [I32.eq] using fun h => h0 h.symm]; rfl
          · refine Val.lessdef_same _ _ ((sem_eq I32.one n₂).trans ?_)
            rw [show I32.eq I32.one n₂ = false by simpa [I32.eq] using fun h => h1 h.symm]; rfl
  · -- ne cmp
    rename_i c el
    cases ha with
    | eval_Eop _ _ _ vl _ hargs hop =>
      cases hop
      split
      · rename_i h; subst h
        refine ⟨_, .eval_Eop _ _ _ vl _ hargs rfl, Val.lessdef_same _ _ ?_⟩
        rcases eval_condition c vl m with _ | _ | _
        · exact sem_undef _ _
        · exact sem_ne I32.zero I32.zero
        · exact sem_ne I32.one I32.zero
      · split
        · rename_i h; subst h
          refine ⟨_, .eval_Eop _ _ _ vl _ hargs rfl, Val.lessdef_same _ _ ?_⟩
          rw [eval_negate_condition]
          rcases eval_condition c vl m with _ | _ | _
          · exact sem_undef _ _
          · exact sem_ne I32.zero I32.one
          · exact sem_ne I32.one I32.one
        · rename_i h0 h1
          refine ⟨_, op0 rfl, ?_⟩
          rcases eval_condition c vl m with _ | _ | _
          · exact (sem_undef _ _).symm ▸ Val.lessdef.lessdef_undef _
          · refine Val.lessdef_same _ _ ((sem_ne I32.zero n₂).trans ?_)
            rw [show I32.eq I32.zero n₂ = false by simpa [I32.eq] using fun h => h0 h.symm]; rfl
          · refine Val.lessdef_same _ _ ((sem_ne I32.one n₂).trans ?_)
            rw [show I32.eq I32.one n₂ = false by simpa [I32.eq] using fun h => h1 h.symm]; rfl
  · -- mask zero
    split
    · rename_i h; cases eq_zero h
      obtain ⟨x, hx, ⟨⟩⟩ := inv1 ha
      refine ⟨_, op1 hx rfl, ?_⟩
      cases x <;> try (rw [show Val.and _ _ = Val.Vundef from rfl, sem_undef]; exact .lessdef_undef _)
      refine Val.lessdef_same _ _ ((sem_eq _ _).trans ?_)
      show _ = Val.of_optbool (some (I32.eq _ I32.zero))
      cases I32.eq _ I32.zero <;> rfl
    · exact dfl .Ceq
  · -- mask not zero
    split
    · rename_i h; cases eq_zero h
      obtain ⟨x, hx, ⟨⟩⟩ := inv1 ha
      refine ⟨_, op1 hx rfl, ?_⟩
      cases x <;> try (rw [show Val.and _ _ = Val.Vundef from rfl, sem_undef]; exact .lessdef_undef _)
      refine Val.lessdef_same _ _ ((sem_ne _ _).trans ?_)
      show _ = Val.of_optbool (some (!I32.eq _ I32.zero))
      cases I32.eq _ I32.zero <;> rfl
    · exact dfl .Cne
  · exact dfl c

/-- `SelectOpproof.eval_compimm_swap`. -/
theorem eval_compimm_swap
    (sem_int : ∀ c x y, sem c (.Vint x) (.Vint y) = Val.of_bool (intsem c x y))
    (sem_undef : ∀ c v, sem c .Vundef v = .Vundef)
    (sem_eq : ∀ x y, sem .Ceq (.Vint x) (.Vint y) = Val.of_bool (I32.eq x y))
    (sem_ne : ∀ x y, sem .Cne (.Vint x) (.Vint y) = Val.of_bool (!I32.eq x y))
    (sem_default : ∀ c v n, sem c v (.Vint n) =
      Val.of_optbool (eval_condition (default c n) [v] m))
    (sem_swap : ∀ c x y, sem (swapComparison c) x y = sem c y x)
    (le : Letenv) (c : Comparison) (a : Expr) (n₂ : Int32) (x : Val)
    (ha : EvalExpr ge sp e m le a x) :
    ∃ v, EvalExpr ge sp e m le (SelectOp.compimm default intsem (swapComparison c) a n₂) v ∧
      Val.lessdef (sem c (.Vint n₂) x) v := by
  rw [← sem_swap]
  exact eval_compimm ge sp e m default intsem sem sem_int sem_undef sem_eq sem_ne sem_default
    le _ a n₂ x ha

end CompImm

/-- `SelectOpproof.eval_comp`. -/
theorem eval_comp (c : Comparison) :
    binary_constructor_sound ge sp e m (SelectOp.comp c) (Val.cmp c) := by
  have hint : ∀ c x y, Val.cmp c (.Vint x) (.Vint y) = Val.of_bool (I32.cmp c x y) := by
    intro c x y
    show Val.of_optbool (some (I32.cmp c x y)) = _
    cases I32.cmp c x y <;> rfl
  intro le a x b y ha hb
  unfold SelectOp.comp
  split
  · cases inv0 ha
    exact eval_compimm_swap ge sp e m _ _ (Val.cmp) hint (fun _ _ => rfl) (hint .Ceq) (hint .Cne)
      (fun _ _ _ => rfl) (fun c x y => congrArg Val.of_optbool (Val.swap_cmp_bool c x y)) le c b _ y hb
  · cases inv0 hb
    exact eval_compimm ge sp e m _ _ (Val.cmp) hint (fun _ _ => rfl) (hint .Ceq) (hint .Cne)
      (fun _ _ _ => rfl) le c a _ x ha
  · split
    · rename_i h; cases arithShift?_some h
      obtain ⟨x, hx, ⟨⟩⟩ := inv1 ha
      exact ⟨_, op2 hb hx rfl, Val.lessdef_same _ _ (congrArg Val.of_optbool (Val.swap_cmp_bool c _ _)).symm⟩
    · rename_i h; cases arithShift?_some h
      obtain ⟨y, hy, ⟨⟩⟩ := inv1 hb
      exact ⟨_, op2 ha hy rfl, .lessdef_refl _⟩
    · exact ⟨_, op2 ha hb rfl, .lessdef_refl _⟩

/-- `SelectOpproof.eval_compu`. -/
theorem eval_compu (c : Comparison) :
    binary_constructor_sound ge sp e m (SelectOp.compu c) (Val.cmpu (Mem.valid_pointer m) c) := by
  have hint : ∀ c x y, Val.cmpu (Mem.valid_pointer m) c (.Vint x) (.Vint y) = Val.of_bool (I32.cmpu c x y) := by
    intro c x y
    show Val.of_optbool (some (I32.cmpu c x y)) = _
    cases I32.cmpu c x y <;> rfl
  intro le a x b y ha hb
  unfold SelectOp.compu
  split
  · cases inv0 ha
    exact eval_compimm_swap ge sp e m _ _ (Val.cmpu (Mem.valid_pointer m)) hint (fun _ _ => rfl) (hint .Ceq) (hint .Cne)
      (fun _ _ _ => rfl) (fun c x y => congrArg Val.of_optbool (Val.swap_cmpu_bool _ c x y)) le c b _ y hb
  · cases inv0 hb
    exact eval_compimm ge sp e m _ _ (Val.cmpu (Mem.valid_pointer m)) hint (fun _ _ => rfl) (hint .Ceq) (hint .Cne)
      (fun _ _ _ => rfl) le c a _ x ha
  · split
    · rename_i h; cases arithShift?_some h
      obtain ⟨x, hx, ⟨⟩⟩ := inv1 ha
      exact ⟨_, op2 hb hx rfl, Val.lessdef_same _ _ (congrArg Val.of_optbool (Val.swap_cmpu_bool _ c _ _)).symm⟩
    · rename_i h; cases arithShift?_some h
      obtain ⟨y, hy, ⟨⟩⟩ := inv1 hb
      exact ⟨_, op2 ha hy rfl, .lessdef_refl _⟩
    · exact ⟨_, op2 ha hb rfl, .lessdef_refl _⟩

/-- `SelectOpproof.eval_compf`. -/
theorem eval_compf (c : Comparison) :
    binary_constructor_sound ge sp e m (SelectOp.compf c) (Val.cmpf c) :=
  fun _ _ _ _ _ ha hb => ⟨_, op2 ha hb rfl, .lessdef_refl _⟩

/-- `SelectOpproof.eval_compfs`. -/
theorem eval_compfs (c : Comparison) :
    binary_constructor_sound ge sp e m (SelectOp.compfs c) (Val.cmpfs c) :=
  fun _ _ _ _ _ ha hb => ⟨_, op2 ha hb rfl, .lessdef_refl _⟩

/-! ## Floating-point conversions -/

/-- `SelectOpproof.eval_singleoffloat`. -/
theorem eval_singleoffloat :
    unary_constructor_sound ge sp e m SelectOp.singleoffloat AArch64.singleoffloat :=
  fun _ _ _ ha => ⟨_, op1 ha rfl, .lessdef_refl _⟩

/-- `SelectOpproof.eval_floatofsingle`. -/
theorem eval_floatofsingle :
    unary_constructor_sound ge sp e m SelectOp.floatofsingle AArch64.floatofsingle :=
  fun _ _ _ ha => ⟨_, op1 ha rfl, .lessdef_refl _⟩

/-- `SelectOpproof.eval_intoffloat`. -/
theorem eval_intoffloat (le : Letenv) (a : Expr) (x y : Val)
    (ha : EvalExpr ge sp e m le a x) (h : Val.intoffloat x = some y) :
    ∃ v, EvalExpr ge sp e m le (SelectOp.intoffloat a) v ∧ Val.lessdef y v :=
  ⟨y, op1 ha h, .lessdef_refl _⟩

/-- `SelectOpproof.eval_intuoffloat`. -/
theorem eval_intuoffloat (le : Letenv) (a : Expr) (x y : Val)
    (ha : EvalExpr ge sp e m le a x) (h : Val.intuoffloat x = some y) :
    ∃ v, EvalExpr ge sp e m le (SelectOp.intuoffloat a) v ∧ Val.lessdef y v :=
  ⟨y, op1 ha h, .lessdef_refl _⟩

/-- `SelectOpproof.eval_intofsingle`. -/
theorem eval_intofsingle (le : Letenv) (a : Expr) (x y : Val)
    (ha : EvalExpr ge sp e m le a x) (h : Val.intofsingle x = some y) :
    ∃ v, EvalExpr ge sp e m le (SelectOp.intofsingle a) v ∧ Val.lessdef y v :=
  ⟨y, op1 ha h, .lessdef_refl _⟩

/-- `SelectOpproof.eval_intuofsingle`. -/
theorem eval_intuofsingle (le : Letenv) (a : Expr) (x y : Val)
    (ha : EvalExpr ge sp e m le a x) (h : Val.intuofsingle x = some y) :
    ∃ v, EvalExpr ge sp e m le (SelectOp.intuofsingle a) v ∧ Val.lessdef y v :=
  ⟨y, op1 ha h, .lessdef_refl _⟩

/-- `SelectOpproof.eval_floatofint`. -/
theorem eval_floatofint (le : Letenv) (a : Expr) (x y : Val)
    (ha : EvalExpr ge sp e m le a x) (h : Val.floatofint x = some y) :
    ∃ v, EvalExpr ge sp e m le (SelectOp.floatofint a) v ∧ Val.lessdef y v := by
  unfold SelectOp.floatofint
  split
  · cases inv0 ha
    cases h
    exact ⟨_, op0 rfl, .lessdef_refl _⟩
  · exact ⟨y, op1 ha h, .lessdef_refl _⟩

/-- `SelectOpproof.eval_floatofintu`. -/
theorem eval_floatofintu (le : Letenv) (a : Expr) (x y : Val)
    (ha : EvalExpr ge sp e m le a x) (h : Val.floatofintu x = some y) :
    ∃ v, EvalExpr ge sp e m le (SelectOp.floatofintu a) v ∧ Val.lessdef y v := by
  unfold SelectOp.floatofintu
  split
  · cases inv0 ha
    cases h
    exact ⟨_, op0 rfl, .lessdef_refl _⟩
  · exact ⟨y, op1 ha h, .lessdef_refl _⟩

/-- `SelectOpproof.eval_singleofint`. -/
theorem eval_singleofint (le : Letenv) (a : Expr) (x y : Val)
    (ha : EvalExpr ge sp e m le a x) (h : Val.singleofint x = some y) :
    ∃ v, EvalExpr ge sp e m le (SelectOp.singleofint a) v ∧ Val.lessdef y v := by
  unfold SelectOp.singleofint
  split
  · cases inv0 ha
    cases h
    exact ⟨_, op0 rfl, .lessdef_refl _⟩
  · exact ⟨y, op1 ha h, .lessdef_refl _⟩

/-- `SelectOpproof.eval_singleofintu`. -/
theorem eval_singleofintu (le : Letenv) (a : Expr) (x y : Val)
    (ha : EvalExpr ge sp e m le a x) (h : Val.singleofintu x = some y) :
    ∃ v, EvalExpr ge sp e m le (SelectOp.singleofintu a) v ∧ Val.lessdef y v := by
  unfold SelectOp.singleofintu
  split
  · cases inv0 ha
    cases h
    exact ⟨_, op0 rfl, .lessdef_refl _⟩
  · exact ⟨y, op1 ha h, .lessdef_refl _⟩

/-! ## Conditional selection, addressing modes, builtin arguments -/

/-- `SelectOpproof.eval_select`. -/
theorem eval_select (le : Letenv) (ty : Typ) (cond : Condition)
    (args : ExprList) (values : List Val) (ifso : Expr) (v₁ : Val)
    (ifnot : Expr) (v₂ : Val)
    (_hsupported : SelectOp.select_supported ty = true)
    (hargs : EvalExprList ge sp e m le args values)
    (hifso : EvalExpr ge sp e m le ifso v₁) (hifnot : EvalExpr ge sp e m le ifnot v₂) :
    ∃ v, EvalExpr ge sp e m le (SelectOp.select ty cond args ifso ifnot) v ∧
      Val.lessdef (Val.select (eval_condition cond values m) v₁ v₂ ty) v :=
  ⟨_, .eval_Eop _ _ _ _ _ (.eval_Econs _ _ _ _ _ hifso (.eval_Econs _ _ _ _ _ hifnot hargs)) rfl,
    .lessdef_refl _⟩

omit [ExternalCalls] in
/-- A symbol address split into the symbol and an offset. -/
private theorem symbol_plus_offset (id : Ident) (ofs : Ptrofs) :
    Val.addl (Genv.symbol_address ge id POfs.zero) (.Vlong (POfs.to_int64 ofs)) =
      Genv.symbol_address ge id ofs := by
  have h := (Genv.shift_symbol_address_64 ge id POfs.zero (POfs.to_int64 ofs) rfl).symm
  rw [POfs.to_int64_eq] at h ⊢
  rwa [POfs.add_commut, POfs.add_zero, POfs.of_int64_eq] at h

/-- `SelectOpproof.eval_addressing`. -/
theorem eval_addressing [SymbolRelocationOracle] (le : Letenv) (chunk : MemoryChunk)
    (a : Expr) (v : Val) (b : Block) (ofs : Ptrofs)
    (ha : EvalExpr ge sp e m le a v) (hv : v = .Vptr b ofs) :
    match SelectOp.addressing chunk a with
    | (mode, args) => ∃ values, EvalExprList ge sp e m le args values ∧
        LCC.AArch64.eval_addressing ge sp mode values = some v := by
  show ∃ values, EvalExprList ge sp e m le (SelectOp.addressing chunk a).2 values ∧
    LCC.AArch64.eval_addressing ge sp (SelectOp.addressing chunk a).1 values = some v
  have l0 := EvalExprList.eval_Enil (ge := ge) (sp := sp) (e := e) (m := m) le
  unfold SelectOp.addressing
  split
  · cases inv0 ha
    exact ⟨_, l0, rfl⟩
  · cases inv0 ha
    split
    · exact ⟨_, .eval_Econs _ _ _ _ _ (op0 rfl) l0,
        congrArg some (symbol_plus_offset ge _ _)⟩
    · exact ⟨_, l0, rfl⟩
  · obtain ⟨x, hx, ⟨⟩⟩ := inv1 ha
    exact ⟨_, .eval_Econs _ _ _ _ _ hx l0, rfl⟩
  · obtain ⟨x, y, hx, hy, ⟨⟩⟩ := inv2 ha
    exact ⟨_, .eval_Econs _ _ _ _ _ hx (.eval_Econs _ _ _ _ _ hy l0), rfl⟩
  · obtain ⟨x, y, hx, hy, ⟨⟩⟩ := inv2 ha
    exact ⟨_, .eval_Econs _ _ _ _ _ hx (.eval_Econs _ _ _ _ _ hy l0), rfl⟩
  · obtain ⟨x, y, hx, hy, ⟨⟩⟩ := inv2 ha
    exact ⟨_, .eval_Econs _ _ _ _ _ hx (.eval_Econs _ _ _ _ _ hy l0), rfl⟩
  · refine ⟨_, .eval_Econs _ _ _ _ _ ha l0, ?_⟩
    subst hv
    show some (Val.Vptr b (POfs.add ofs (POfs.of_int64 I64.zero))) = _
    rw [show POfs.of_int64 I64.zero = POfs.zero by decide, POfs.add_zero]

/-- `SelectOpproof.eval_builtin_arg`. -/
theorem eval_builtin_arg (a : Expr) (v : Val) (ha : EvalExpr ge sp e m [] a v) :
    CminorSel.EvalBuiltinArg ge sp e m (SelectOp.builtin_arg a) v := by
  unfold SelectOp.builtin_arg
  split
  · cases inv0 ha; exact .eval_BA_int _
  · cases inv0 ha; exact .eval_BA_long _
  · cases inv0 ha; exact .eval_BA_addrglobal _ _
  · cases inv0 ha; exact .eval_BA_addrstack _
  · cases ha with
    | eval_Eload _ _ _ _ _ _ _ hargs haddr hload =>
        cases hargs; cases haddr
        exact .eval_BA_loadstack _ _ _ hload
  · obtain ⟨x, hx, ⟨⟩⟩ := inv1 ha
    exact .eval_BA_addptr _ _ _ _ (.eval_BA _ _ hx) (.eval_BA_long _)
  · exact .eval_BA _ _ ha

end SmartConstructors
end SelectOpproof
end LCC.AArch64
