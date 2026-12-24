/-
  LCC — Lean C Compiler
  Port of CompCert `arm/SelectOpproof.v`: the smart constructors of `SelectOp`
  compute values that refine the operations they stand for.
-/
import LCC.ARM.Upper.SelectOp

namespace LCC.ARM.Upper

variable [Conf]
set_option linter.unusedSectionVars false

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

omit [Conf] in
theorem amount_range (a : ShiftAmount) : I32.ltu a.s_amount I32.iwordsize = true := a.s_range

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

/-! ## Logical negation -/

/-- `SelectOpproof.eval_notint`. -/
theorem eval_notint : unary_constructor_sound ge sp e m SelectOp.notint Val.notint := by
  intro le a x ha
  have inv : ∀ x : Val, Val.lessdef (Val.notint (Val.notint x)) x := by
    intro x
    cases x <;> try exact .lessdef_undef _
    simp only [Val.notint, I32.not_involutive]; exact .lessdef_refl _
  unfold SelectOp.notint
  split
  · cases inv0 ha; exact ⟨_, op0 rfl, .lessdef_refl _⟩
  · obtain ⟨x, hx, ⟨⟩⟩ := inv1 ha
    exact ⟨_, op1 hx rfl, .lessdef_refl _⟩
  · obtain ⟨x, hx, ⟨⟩⟩ := inv1 ha
    exact ⟨_, hx, inv x⟩
  · obtain ⟨x, hx, ⟨⟩⟩ := inv1 ha
    exact ⟨_, op1 hx rfl, inv _⟩
  · obtain ⟨x, hx, ⟨⟩⟩ := inv1 ha
    refine ⟨_, op1 hx rfl, ?_⟩
    cases x <;> try exact .lessdef_undef _
    simp only [Val.notint, Val.xor, I32.not, I32.xor_assoc]; exact .lessdef_refl _
  · exact ⟨_, op1 ha rfl, .lessdef_refl _⟩

/-! ## Addition, subtraction, opposite -/

private theorem symbol_offset (id : Ident) (n : Int32) (ofs : Ptrofs) :
    Val.add (Genv.symbol_address ge id ofs) (.Vint n) =
      Genv.symbol_address ge id (POfs.add (POfs.of_int n) ofs) := by
  rw [POfs.add_commut, Genv.shift_symbol_address_32 _ _ _ _ rfl]

omit [Conf] [ExternalCalls] in
private theorem stack_offset (sp : Val) (n : Int32) (ofs : Ptrofs) :
    Val.add (Val.offset_ptr sp ofs) (.Vint n) =
      Val.offset_ptr sp (POfs.add (POfs.of_int n) ofs) := by
  cases sp <;> try rfl
  simp only [Val.offset_ptr, Val.add, POfs.add_assoc, POfs.of_int_eq]
  rw [POfs.add_commut n]

/-- `SelectOpproof.eval_addimm`. -/
theorem eval_addimm (n : Int32) :
    unary_constructor_sound ge sp e m (SelectOp.addimm n) (fun x => Val.add x (.Vint n)) := by
  intro le a x ha
  show ∃ v, _ ∧ Val.lessdef (Val.add x (.Vint n)) v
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
    | Vptr b i =>
        show Val.lessdef (.Vptr b (I32.add i I32.zero)) _
        rw [I32.add_zero]; exact .lessdef_refl _
    | _ => exact .lessdef_undef _
  · split
    · cases inv0 ha
      refine ⟨_, op0 rfl, ?_⟩
      rw [I32.add_commut]
      exact .lessdef_refl _
    · cases inv0 ha
      exact ⟨_, op0 rfl, Val.lessdef_same _ _ (symbol_offset ge _ _ _)⟩
    · cases inv0 ha
      exact ⟨_, op0 rfl, Val.lessdef_same _ _ (stack_offset _ _ _)⟩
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
  · obtain ⟨x, hx, ⟨⟩⟩ := inv1 ha
    rw [Val.add_commut]
    exact ⟨_, op2 hb hx rfl, .lessdef_refl _⟩
  · obtain ⟨y, hy, ⟨⟩⟩ := inv1 hb
    exact ⟨_, op2 ha hy rfl, .lessdef_refl _⟩
  · obtain ⟨x, x', hx, hx', ⟨⟩⟩ := inv2 ha
    exact ⟨_, op3 hx hx' hb rfl, .lessdef_refl _⟩
  · obtain ⟨y, y', hy, hy', ⟨⟩⟩ := inv2 hb
    rw [Val.add_commut]
    exact ⟨_, op3 hy hy' ha rfl, .lessdef_refl _⟩
  · exact ⟨_, op2 ha hb rfl, .lessdef_refl _⟩

/-- `SelectOpproof.eval_rsubimm`. -/
theorem eval_rsubimm (n : Int32) :
    unary_constructor_sound ge sp e m (SelectOp.rsubimm n) (fun x => Val.sub (.Vint n) x) := by
  intro le a x ha
  show ∃ v, _ ∧ Val.lessdef (Val.sub (.Vint n) x) v
  unfold SelectOp.rsubimm
  split
  · cases inv0 ha; exact ⟨_, op0 rfl, .lessdef_refl _⟩
  · obtain ⟨x, hx, ⟨⟩⟩ := inv1 ha
    refine ⟨_, op1 hx rfl, ?_⟩
    cases x <;> try exact .lessdef_undef _
    simp only [Val.sub, Val.add, I32.sub_add_opp, I32.neg_add_distr, I32.add_assoc]
    rw [I32.add_commut (I32.neg _)]
    exact .lessdef_refl _
  · obtain ⟨x, hx, ⟨⟩⟩ := inv1 ha
    refine ⟨_, op1 hx rfl, ?_⟩
    cases x <;> try exact .lessdef_undef _
    simp only [Val.sub, Val.add]
    refine Val.lessdef_same _ _ (congrArg Val.Vint ?_)
    simp only [I32.sub, I32.add]; bv_omega
  · exact ⟨_, op1 ha rfl, .lessdef_refl _⟩

/-- `SelectOpproof.eval_negint`. -/
theorem eval_negint :
    unary_constructor_sound ge sp e m SelectOp.negint Val.neg := by
  intro le a x ha
  have h : Val.neg x = Val.sub (.Vint I32.zero) x := by
    cases x <;> try rfl
  rw [h]
  exact eval_rsubimm ge sp e m _ le a x ha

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
  · cases inv0 ha
    exact eval_rsubimm ge sp e m _ le _ _ hb
  · obtain ⟨x, hx, ⟨⟩⟩ := inv1 ha
    exact ⟨_, op2 hb hx rfl, .lessdef_refl _⟩
  · obtain ⟨y, hy, ⟨⟩⟩ := inv1 hb
    exact ⟨_, op2 ha hy rfl, .lessdef_refl _⟩
  · exact ⟨_, op2 ha hb rfl, .lessdef_refl _⟩

/-! ## Immediate shifts -/

omit [Conf] [ExternalCalls] in
private theorem eq_zero {n : Int32} (h : I32.eq n I32.zero = true) : n = I32.zero := by
  simpa [I32.eq] using h

omit [Conf] [ExternalCalls] in
private theorem shl_int {x n : Int32} (h : I32.ltu n I32.iwordsize = true) :
    Val.shl (.Vint x) (.Vint n) = .Vint (I32.shl x n) := by simp [Val.shl, h]
omit [Conf] [ExternalCalls] in
private theorem shru_int {x n : Int32} (h : I32.ltu n I32.iwordsize = true) :
    Val.shru (.Vint x) (.Vint n) = .Vint (I32.shru x n) := by simp [Val.shru, h]
omit [Conf] [ExternalCalls] in
private theorem shr_int {x n : Int32} (h : I32.ltu n I32.iwordsize = true) :
    Val.shr (.Vint x) (.Vint n) = .Vint (I32.shr x n) := by simp [Val.shr, h]



omit [Conf] [ExternalCalls] in
private theorem shl_shl {x : Val} {a n : Int32} (ha : I32.ltu a I32.iwordsize = true)
    (hn : I32.ltu n I32.iwordsize = true) (h : I32.ltu (I32.add a n) I32.iwordsize = true) :
    Val.shl (Val.shl x (.Vint a)) (.Vint n) = Val.shl x (.Vint (I32.add a n)) := by
  cases x <;> try rfl
  rw [shl_int ha, shl_int hn, shl_int h, I32.shl_shl _ _ _ ha hn h]

omit [Conf] [ExternalCalls] in
private theorem shru_shru {x : Val} {a n : Int32} (ha : I32.ltu a I32.iwordsize = true)
    (hn : I32.ltu n I32.iwordsize = true) (h : I32.ltu (I32.add a n) I32.iwordsize = true) :
    Val.shru (Val.shru x (.Vint a)) (.Vint n) = Val.shru x (.Vint (I32.add a n)) := by
  cases x <;> try rfl
  rw [shru_int ha, shru_int hn, shru_int h, I32.shru_shru _ _ _ ha hn h]

omit [Conf] [ExternalCalls] in
private theorem shr_shr {x : Val} {a n : Int32} (ha : I32.ltu a I32.iwordsize = true)
    (hn : I32.ltu n I32.iwordsize = true) (h : I32.ltu (I32.add a n) I32.iwordsize = true) :
    Val.shr (Val.shr x (.Vint a)) (.Vint n) = Val.shr x (.Vint (I32.add a n)) := by
  cases x <;> try rfl
  rw [shr_int ha, shr_int hn, shr_int h, I32.shr_shr _ _ _ ha hn h]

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
      have dfl : ∃ v, EvalExpr ge sp e m le
          (.Eop (.Oshift (.Slsl (mk_shift_amount n))) (a ::: .Enil)) v ∧
          Val.lessdef (Val.shl x (.Vint n)) v :=
        ⟨_, op1 ha rfl, by
          show Val.lessdef _ (Val.shl x (.Vint (mk_shift_amount n).s_amount))
          rw [mk_shift_amount_eq n hn]; exact .lessdef_refl _⟩
      split
      · cases inv0 ha
        exact ⟨_, op0 rfl, by rw [shl_int hn]; exact .lessdef_refl _⟩
      · split
        · rename_i h
          obtain ⟨x, hx, ⟨⟩⟩ := inv1 ha
          refine ⟨_, op1 hx rfl, ?_⟩
          show Val.lessdef (Val.shl (Val.shl x _) _)
            (Val.shl x (.Vint (mk_shift_amount _).s_amount))
          rw [mk_shift_amount_eq _ h, I32.add_commut] 
          rw [I32.add_commut] at h
          rw [shl_shl (amount_range _) hn h]; exact .lessdef_refl _
        · exact dfl
      · exact dfl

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
      have dfl : ∃ v, EvalExpr ge sp e m le
          (.Eop (.Oshift (.Slsr (mk_shift_amount n))) (a ::: .Enil)) v ∧
          Val.lessdef (Val.shru x (.Vint n)) v :=
        ⟨_, op1 ha rfl, by
          show Val.lessdef _ (Val.shru x (.Vint (mk_shift_amount n).s_amount))
          rw [mk_shift_amount_eq n hn]; exact .lessdef_refl _⟩
      split
      · cases inv0 ha
        exact ⟨_, op0 rfl, by rw [shru_int hn]; exact .lessdef_refl _⟩
      · split
        · rename_i h
          obtain ⟨x, hx, ⟨⟩⟩ := inv1 ha
          refine ⟨_, op1 hx rfl, ?_⟩
          show Val.lessdef (Val.shru (Val.shru x _) _)
            (Val.shru x (.Vint (mk_shift_amount _).s_amount))
          rw [mk_shift_amount_eq _ h, I32.add_commut] 
          rw [I32.add_commut] at h
          rw [shru_shru (amount_range _) hn h]; exact .lessdef_refl _
        · exact dfl
      · exact dfl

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
      have dfl : ∃ v, EvalExpr ge sp e m le
          (.Eop (.Oshift (.Sasr (mk_shift_amount n))) (a ::: .Enil)) v ∧
          Val.lessdef (Val.shr x (.Vint n)) v :=
        ⟨_, op1 ha rfl, by
          show Val.lessdef _ (Val.shr x (.Vint (mk_shift_amount n).s_amount))
          rw [mk_shift_amount_eq n hn]; exact .lessdef_refl _⟩
      split
      · cases inv0 ha
        exact ⟨_, op0 rfl, by rw [shr_int hn]; exact .lessdef_refl _⟩
      · split
        · rename_i h
          obtain ⟨x, hx, ⟨⟩⟩ := inv1 ha
          refine ⟨_, op1 hx rfl, ?_⟩
          show Val.lessdef (Val.shr (Val.shr x _) _)
            (Val.shr x (.Vint (mk_shift_amount _).s_amount))
          rw [mk_shift_amount_eq _ h, I32.add_commut] 
          rw [I32.add_commut] at h
          rw [shr_shr (amount_range _) hn h]; exact .lessdef_refl _
        · exact dfl
      · exact dfl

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
  have hdecomp := I32.one_bits_decomp n
  have hrange := I32.one_bits_range n
  unfold SelectOp.mulimm_base
  split
  · rename_i i hbits
    rw [hbits] at hdecomp hrange
    simp only [List.foldr_cons, List.foldr_nil, I32.add_zero] at hdecomp
    have hi := hrange i (by simp)
    have hsem : Val.mul x (.Vint n) = Val.shl x (.Vint i) := by
      rw [← hdecomp, show Val.Vint (I32.shl I32.one i) = Val.shl Vone (.Vint i) from
        (shl_int hi).symm, Val.shl_mul]
    rw [hsem]
    exact eval_shlimm ge sp e m i le a x ha
  · rename_i i j hbits
    rw [hbits] at hdecomp hrange
    simp only [List.foldr_cons, List.foldr_nil, I32.add_zero] at hdecomp
    have hi := hrange i (by simp)
    have hj := hrange j (by simp)
    have hvar : EvalExpr ge sp e m (x :: le) (.Eletvar 0) x :=
      .eval_Eletvar (x :: le) 0 x (by simp)
    obtain ⟨v₁, hev₁, hless₁⟩ := eval_shlimm ge sp e m i (x :: le) (.Eletvar 0) x hvar
    obtain ⟨v₂, hev₂, hless₂⟩ := eval_shlimm ge sp e m j (x :: le) (.Eletvar 0) x hvar
    obtain ⟨v₃, hev₃, hless₃⟩ := eval_add ge sp e m (x :: le) _ v₁ _ v₂ hev₁ hev₂
    refine ⟨v₃, .eval_Elet le a _ x v₃ ha hev₃, ?_⟩
    have hsem : Val.mul x (.Vint n) =
        Val.add (Val.shl x (.Vint i)) (Val.shl x (.Vint j)) := by
      rw [← hdecomp, show Val.Vint (I32.add (I32.shl I32.one i) (I32.shl I32.one j)) =
          Val.add (Val.shl Vone (.Vint i)) (Val.shl Vone (.Vint j)) by
            simp only [Vone, shl_int hi, shl_int hj, Val.add],
        Val.mul_add_distr_r, Val.shl_mul, Val.shl_mul]
    rw [hsem]
    exact Val.lessdef_trans _ _ _ (Val.add_lessdef _ _ _ _ hless₁ hless₂) hless₃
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
    cases x <;> try exact .lessdef_undef _
    simp only [Val.mul, I32.mul_zero]; exact .lessdef_refl _
  · split
    · rename_i h
      have hn : n = I32.one := by simpa [I32.eq] using h
      subst hn
      refine ⟨x, ha, ?_⟩
      cases x <;> try exact .lessdef_undef _
      simp only [Val.mul, I32.mul_one]; exact .lessdef_refl _
    · split
      · cases inv0 ha
        exact ⟨_, op0 rfl, by rw [I32.mul_commut]; exact .lessdef_refl _⟩
      · obtain ⟨x, hx, ⟨⟩⟩ := inv1 ha
        obtain ⟨v₁, hev₁, hless₁⟩ := eval_mulimm_base ge sp e m n le _ _ hx
        obtain ⟨v₂, hev₂, hless₂⟩ := eval_addimm ge sp e m _ le _ _ hev₁
        refine ⟨v₂, hev₂, ?_⟩
        rw [Val.mul_add_distr_l,
          show Val.mul (.Vint _) (.Vint n) = Val.Vint (I32.mul _ n) from rfl,
          I32.mul_commut _ n]
        exact Val.lessdef_trans _ _ _
          (Val.add_lessdef _ _ _ _ hless₁ (.lessdef_refl _)) hless₂
      · exact eval_mulimm_base ge sp e m n le _ _ ha

/-- `SelectOpproof.eval_mul`. -/
theorem eval_mul : binary_constructor_sound ge sp e m SelectOp.mul Val.mul := by
  intro le a x b y ha hb
  unfold SelectOp.mul
  split
  · cases inv0 ha
    rw [Val.mul_commut]; exact eval_mulimm ge sp e m _ le _ _ hb
  · cases inv0 hb
    exact eval_mulimm ge sp e m _ le _ _ ha
  · exact ⟨_, op2 ha hb rfl, .lessdef_refl _⟩

/-- `SelectOpproof.eval_mulhs`. -/
theorem eval_mulhs : binary_constructor_sound ge sp e m SelectOp.mulhs Val.mulhs :=
  fun _ _ _ _ _ ha hb => ⟨_, op2 ha hb rfl, .lessdef_refl _⟩

/-- `SelectOpproof.eval_mulhu`. -/
theorem eval_mulhu : binary_constructor_sound ge sp e m SelectOp.mulhu Val.mulhu :=
  fun _ _ _ _ _ ha hb => ⟨_, op2 ha hb rfl, .lessdef_refl _⟩

/-! ## Bitwise operations -/

/-- `SelectOpproof.eval_andimm`. -/
theorem eval_andimm (n : Int32) :
    unary_constructor_sound ge sp e m (SelectOp.andimm n)
      (fun x => Val.and x (.Vint n)) := by
  intro le a x ha
  show ∃ v, _ ∧ Val.lessdef (Val.and x (.Vint n)) v
  unfold SelectOp.andimm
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
      · cases inv0 ha
        exact ⟨_, op0 rfl, by rw [I32.and_commut]; exact .lessdef_refl _⟩
      · obtain ⟨x, hx, ⟨⟩⟩ := inv1 ha
        rw [Val.and_assoc, show Val.and (.Vint _) (.Vint n) = Val.Vint (I32.and _ n) from rfl,
          I32.and_commut _ n]
        exact ⟨_, op1 hx rfl, .lessdef_refl _⟩
      · exact ⟨_, op1 ha rfl, .lessdef_refl _⟩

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

omit [Conf] [ExternalCalls] in
private theorem or_ror_lessdef (x : Val) (a₁ a₂ : ShiftAmount)
    (h : I32.add a₁.s_amount a₂.s_amount = I32.iwordsize) :
    Val.lessdef (Val.or (Val.shl x (.Vint a₁.s_amount)) (Val.shru x (.Vint a₂.s_amount)))
      (Val.ror x (.Vint a₂.s_amount)) := by
  cases x <;> try exact .lessdef_undef _
  rw [shl_int (amount_range a₁), shru_int (amount_range a₂)]
  simp only [Val.or, Val.ror]
  rw [← I32.or_ror _ _ _ (amount_range a₁) (amount_range a₂) h]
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
  · split
    · rename_i h
      simp only [Bool.and_eq_true, I32.eq, beq_iff_eq] at h
      obtain ⟨x, hx, ⟨⟩⟩ := inv1 ha
      obtain ⟨y, hy, ⟨⟩⟩ := inv1 hb
      obtain ⟨-, rfl⟩ := eval_same_expr ge sp e m _ _ _ _ _ h.2 hx hy
      exact ⟨_, op1 hx rfl, or_ror_lessdef _ _ _ h.1⟩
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

/-- `SelectOpproof.eval_xorimm`. -/
theorem eval_xorimm (n : Int32) :
    unary_constructor_sound ge sp e m (SelectOp.xorimm n)
      (fun x => Val.xor x (.Vint n)) := by
  intro le a x ha
  show ∃ v, _ ∧ Val.lessdef (Val.xor x (.Vint n)) v
  unfold SelectOp.xorimm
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
    · split
      · cases inv0 ha
        exact ⟨_, op0 rfl, by rw [I32.xor_commut]; exact .lessdef_refl _⟩
      · obtain ⟨x, hx, ⟨⟩⟩ := inv1 ha
        rw [Val.xor_assoc, show Val.xor (.Vint _) (.Vint n) = Val.Vint (I32.xor _ n) from rfl,
          I32.xor_commut _ n]
        exact ⟨_, op1 hx rfl, .lessdef_refl _⟩
      · obtain ⟨x, hx, ⟨⟩⟩ := inv1 ha
        refine ⟨_, op1 hx rfl, ?_⟩
        rw [Val.not_xor, Val.xor_assoc,
          show Val.xor (.Vint _) (.Vint n) = Val.Vint (I32.xor _ n) from rfl, I32.xor_commut _ n]
        exact .lessdef_refl _
      · exact ⟨_, op1 ha rfl, .lessdef_refl _⟩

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
    (op2 h1 (op2 (op2 h1 h0 h) h0 rfl) rfl))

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
theorem eval_addf : binary_constructor_sound ge sp e m SelectOp.addf Val.addf :=
  fun _ _ _ _ _ ha hb => ⟨_, op2 ha hb rfl, .lessdef_refl _⟩

/-- `SelectOpproof.eval_subf`. -/
theorem eval_subf : binary_constructor_sound ge sp e m SelectOp.subf Val.subf :=
  fun _ _ _ _ _ ha hb => ⟨_, op2 ha hb rfl, .lessdef_refl _⟩

/-- `SelectOpproof.eval_mulf`. -/
theorem eval_mulf : binary_constructor_sound ge sp e m SelectOp.mulf Val.mulf :=
  fun _ _ _ _ _ ha hb => ⟨_, op2 ha hb rfl, .lessdef_refl _⟩

/-- `SelectOpproof.eval_negfs`. -/
theorem eval_negfs : unary_constructor_sound ge sp e m SelectOp.negfs Val.negfs :=
  fun _ _ _ ha => ⟨_, op1 ha rfl, .lessdef_refl _⟩

/-- `SelectOpproof.eval_absfs`. -/
theorem eval_absfs : unary_constructor_sound ge sp e m SelectOp.absfs Val.absfs :=
  fun _ _ _ ha => ⟨_, op1 ha rfl, .lessdef_refl _⟩

/-- `SelectOpproof.eval_addfs`. -/
theorem eval_addfs : binary_constructor_sound ge sp e m SelectOp.addfs Val.addfs :=
  fun _ _ _ _ _ ha hb => ⟨_, op2 ha hb rfl, .lessdef_refl _⟩

/-- `SelectOpproof.eval_subfs`. -/
theorem eval_subfs : binary_constructor_sound ge sp e m SelectOp.subfs Val.subfs :=
  fun _ _ _ _ _ ha hb => ⟨_, op2 ha hb rfl, .lessdef_refl _⟩

/-- `SelectOpproof.eval_mulfs`. -/
theorem eval_mulfs : binary_constructor_sound ge sp e m SelectOp.mulfs Val.mulfs :=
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
      have hop : some (Val.of_optbool (eval_condition c vl m)) = some x := hop
      cases hop
      split
      · rename_i h; subst h
        refine ⟨Val.of_optbool (eval_condition (negate_condition c) vl m),
          .eval_Eop _ _ _ vl _ hargs rfl, Val.lessdef_same _ _ ?_⟩
        rw [eval_negate_condition]
        rcases eval_condition c vl m with _ | _ | _
        · exact sem_undef _ _
        · exact sem_eq I32.zero I32.zero
        · exact sem_eq I32.one I32.zero
      · split
        · rename_i h; subst h
          refine ⟨Val.of_optbool (eval_condition c vl m), .eval_Eop _ _ _ vl _ hargs rfl, Val.lessdef_same _ _ ?_⟩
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
      have hop : some (Val.of_optbool (eval_condition c vl m)) = some x := hop
      cases hop
      split
      · rename_i h; subst h
        refine ⟨Val.of_optbool (eval_condition c vl m), .eval_Eop _ _ _ vl _ hargs rfl, Val.lessdef_same _ _ ?_⟩
        rcases eval_condition c vl m with _ | _ | _
        · exact sem_undef _ _
        · exact sem_ne I32.zero I32.zero
        · exact sem_ne I32.one I32.zero
      · split
        · rename_i h; subst h
          refine ⟨Val.of_optbool (eval_condition (negate_condition c) vl m),
            .eval_Eop _ _ _ vl _ hargs rfl, Val.lessdef_same _ _ ?_⟩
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
  · exact ⟨_, op2 ha hb rfl, .lessdef_refl _⟩

/-- `SelectOpproof.eval_compf`. -/
theorem eval_compf (c : Comparison) :
    binary_constructor_sound ge sp e m (SelectOp.compf c) (Val.cmpf c) :=
  fun _ _ _ _ _ ha hb => ⟨_, op2 ha hb rfl, .lessdef_refl _⟩

/-- `SelectOpproof.eval_compfs`. -/
theorem eval_compfs (c : Comparison) :
    binary_constructor_sound ge sp e m (SelectOp.compfs c) (Val.cmpfs c) :=
  fun _ _ _ _ _ ha hb => ⟨_, op2 ha hb rfl, .lessdef_refl _⟩

/-! ## Integer conversions -/

/-- `SelectOpproof.eval_cast8signed`. -/
theorem eval_cast8signed :
    unary_constructor_sound ge sp e m SelectOp.cast8signed (Val.sign_ext 8) := by
  intro le a x ha
  unfold SelectOp.cast8signed
  split
  · cases inv0 ha; exact ⟨_, op0 rfl, .lessdef_refl _⟩
  · exact ⟨_, op1 ha rfl, .lessdef_refl _⟩

/-- `SelectOpproof.eval_cast8unsigned`. -/
theorem eval_cast8unsigned :
    unary_constructor_sound ge sp e m SelectOp.cast8unsigned (Val.zero_ext 8) := by
  intro le a x ha
  rw [Val.zero_ext_and 8 x]
  exact eval_andimm ge sp e m _ le a x ha

/-- `SelectOpproof.eval_cast16signed`. -/
theorem eval_cast16signed :
    unary_constructor_sound ge sp e m SelectOp.cast16signed (Val.sign_ext 16) := by
  intro le a x ha
  unfold SelectOp.cast16signed
  split
  · cases inv0 ha; exact ⟨_, op0 rfl, .lessdef_refl _⟩
  · exact ⟨_, op1 ha rfl, .lessdef_refl _⟩

/-- `SelectOpproof.eval_cast16unsigned`. -/
theorem eval_cast16unsigned :
    unary_constructor_sound ge sp e m SelectOp.cast16unsigned (Val.zero_ext 16) := by
  intro le a x ha
  rw [Val.zero_ext_and 16 x]
  exact eval_andimm ge sp e m _ le a x ha

/-! ## Floating-point conversions -/

/-- `SelectOpproof.eval_singleoffloat`. -/
theorem eval_singleoffloat :
    unary_constructor_sound ge sp e m SelectOp.singleoffloat Val.singleoffloat :=
  fun _ _ _ ha => ⟨_, op1 ha rfl, .lessdef_refl _⟩

/-- `SelectOpproof.eval_floatofsingle`. -/
theorem eval_floatofsingle :
    unary_constructor_sound ge sp e m SelectOp.floatofsingle Val.floatofsingle :=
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

/-- `SelectOpproof.eval_addressing`. -/
theorem eval_addressing (le : Letenv) (chunk : MemoryChunk)
    (a : Expr) (v : Val) (b : Block) (ofs : Ptrofs)
    (ha : EvalExpr ge sp e m le a v) (hv : v = .Vptr b ofs) :
    match SelectOp.addressing chunk a with
    | (mode, args) => ∃ values, EvalExprList ge sp e m le args values ∧
        Upper.eval_addressing ge sp mode values = some v := by
  show ∃ values, EvalExprList ge sp e m le (SelectOp.addressing chunk a).2 values ∧
    Upper.eval_addressing ge sp (SelectOp.addressing chunk a).1 values = some v
  have l0 := EvalExprList.eval_Enil (ge := ge) (sp := sp) (e := e) (m := m) le
  have dfl : ∃ values, EvalExprList ge sp e m le (a ::: .Enil) values ∧
      Upper.eval_addressing ge sp (.Aindexed I32.zero) values = some v := by
    refine ⟨_, .eval_Econs _ _ _ _ _ ha l0, ?_⟩
    subst hv
    show some (Val.Vptr b (I32.add ofs I32.zero)) = _
    rw [I32.add_zero]
  unfold SelectOp.addressing
  split
  · cases inv0 ha
    exact ⟨_, l0, rfl⟩
  · obtain ⟨x, hx, ⟨⟩⟩ := inv1 ha
    exact ⟨_, .eval_Econs _ _ _ _ _ hx l0, rfl⟩
  · split
    · obtain ⟨x, y, hx, hy, ⟨⟩⟩ := inv2 ha
      exact ⟨_, .eval_Econs _ _ _ _ _ hx (.eval_Econs _ _ _ _ _ hy l0), rfl⟩
    · exact dfl
  · split
    · obtain ⟨x, y, hx, hy, ⟨⟩⟩ := inv2 ha
      exact ⟨_, .eval_Econs _ _ _ _ _ hx (.eval_Econs _ _ _ _ _ hy l0), rfl⟩
    · exact dfl
  · exact dfl

/-- `SelectOpproof.eval_builtin_arg`. -/
theorem eval_builtin_arg (a : Expr) (v : Val) (ha : EvalExpr ge sp e m [] a v) :
    CminorSel.EvalBuiltinArg ge sp e m (SelectOp.builtin_arg a) v := by
  unfold SelectOp.builtin_arg
  split
  · cases inv0 ha; exact .eval_BA_int _
  · cases inv0 ha; exact .eval_BA_addrglobal _ _
  · cases inv0 ha; exact .eval_BA_addrstack _
  · obtain ⟨x, y, hx, hy, ⟨⟩⟩ := inv2 ha
    cases inv0 hx; cases inv0 hy
    exact .eval_BA_long _
  · obtain ⟨x, y, hx, hy, ⟨⟩⟩ := inv2 ha
    exact .eval_BA_splitlong _ _ _ _ hx hy
  · cases ha with
    | eval_Eload _ _ _ _ _ _ _ hargs haddr hload =>
        cases hargs; cases haddr
        exact .eval_BA_loadstack _ _ _ hload
  · cases ha with
    | eval_Eload _ _ _ _ _ _ _ hargs haddr hload =>
        cases hargs with
        | eval_Econs _ _ _ _ _ hx hnil =>
            cases hnil; cases inv0 hx; cases haddr
            refine .eval_BA_loadglobal _ _ _ _ ?_
            rw [Genv.shift_symbol_address_32 _ _ _ _ rfl]
            exact hload
  · obtain ⟨x, hx, ⟨⟩⟩ := inv1 ha
    exact .eval_BA_addptr _ _ _ _ (.eval_BA _ _ hx) (.eval_BA_int _)
  · exact .eval_BA _ _ ha

/-- `SelectOpproof.eval_platform_builtin`: ARM has none. -/
theorem eval_platform_builtin (bf : platform_builtin) (args : ExprList)
    (a : Expr) (values : List Val) (v : Val) (le : Letenv)
    (h : SelectOp.platform_builtin bf args = some a)
    (_hargs : EvalExprList ge sp e m le args values)
    (_hsem : platform_builtin_sem bf values = some v) :
    ∃ v', EvalExpr ge sp e m le a v' ∧ Val.lessdef v v' := nomatch h

end SmartConstructors

end SelectOpproof

end LCC.ARM.Upper
