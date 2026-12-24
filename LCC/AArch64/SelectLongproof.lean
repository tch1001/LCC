/-
  LCC — Lean C Compiler
  Port of CompCert `aarch64/SelectLongproof.v`: the smart constructors of
  `SelectLong` compute values that refine the operations they stand for.
-/
import LCC.AArch64.SelectLong
import LCC.AArch64.SelectOpproof

namespace LCC.AArch64
namespace SelectLongproof

open CminorSel SelectLong EvalOp SelectOpproof

theorem arithShiftl?_some {e t : Expr} {s : Shift} {a : Amount64}
    (h : arithShiftl? e = some (s, a, t)) : e = .Eop (.Oshiftl s a) (t ::: .Enil) := by
  unfold arithShiftl? at h
  split at h
  · split at h
    · cases h; rfl
    · cases h
  · cases h

theorem extend?_some {e t : Expr} {x : Extension} {a : Amount64}
    (h : extend? e = some (x, a, t)) : e = .Eop (.Oextend x a) (t ::: .Enil) := by
  unfold extend? at h
  split at h
  · cases h; rfl
  · cases h

theorem a64_range (a : Amount64) : I32.ltu a.val I64.iwordsize' = true :=
  i64_ltu_wordsize.mpr a.property

theorem mk_a64 {n : Int32} (h : I32.ltu n I64.iwordsize' = true) : (mk_amount64 n).val = n :=
  mk_amount64_eq n (i64_ltu_wordsize.mp h)

section SmartConstructors

variable [ExternalCalls]
variable (ge : CminorSel.genv) (sp : Val) (e : CminorSel.env) (m : Mem)

omit [ExternalCalls] in
theorem extend_zero (x : Extension) (n : Int32) :
    eval_extend x (.Vint n) (mk_amount64 I32.zero) =
      match x with
      | .Xsgn32 => .Vlong (I64.repr (I32.signed n))
      | .Xuns32 => .Vlong (I64.repr (I32.unsigned n)) := by
  cases x <;> simp only [eval_extend, Val.longofint, Val.longofintu, Val.shll,
    show (mk_amount64 I32.zero).val = I32.zero from rfl,
    show I32.ltu I32.zero I64.iwordsize' = true from rfl, if_true, I64.shl'_zero]

/-! ## Constants and conversions -/

/-- `SelectLongproof.eval_longconst`. -/
theorem eval_longconst (le : Letenv) (n : Int64) :
    EvalExpr ge sp e m le (longconst n) (.Vlong n) := op0 rfl

/-- `SelectLongproof.eval_intoflong`. -/
theorem eval_intoflong :
    unary_constructor_sound ge sp e m SelectLong.intoflong Val.loword := by
  intro le a x ha
  unfold SelectLong.intoflong
  split
  · cases inv0 ha
    refine ⟨_, op0 rfl, Val.lessdef_same _ _ (congrArg Val.Vint ?_)⟩
    apply BitVec.eq_of_toNat_eq
    simp only [I64.loword, I32.repr, I64.unsigned, BitVec.toNat_setWidth, BitVec.toNat_ofInt]
    omega
  · exact ⟨_, op1 ha rfl, .lessdef_refl _⟩

/-- `SelectLongproof.eval_longofint`. -/
theorem eval_longofint :
    unary_constructor_sound ge sp e m SelectLong.longofint Val.longofint := by
  intro le a x ha
  unfold SelectLong.longofint
  split
  · cases inv0 ha
    exact ⟨_, op0 rfl, .lessdef_refl _⟩
  · refine ⟨_, op1 ha rfl, ?_⟩
    cases x <;> try exact .lessdef_undef _
    rw [extend_zero]; exact .lessdef_refl _

/-- `SelectLongproof.eval_longofintu`. -/
theorem eval_longofintu :
    unary_constructor_sound ge sp e m SelectLong.longofintu Val.longofintu := by
  intro le a x ha
  unfold SelectLong.longofintu
  split
  · cases inv0 ha
    exact ⟨_, op0 rfl, .lessdef_refl _⟩
  · refine ⟨_, op1 ha rfl, ?_⟩
    cases x <;> try exact .lessdef_undef _
    rw [extend_zero]; exact .lessdef_refl _

/-! ## Addition, opposite, subtraction -/

omit [ExternalCalls] in
private theorem offset_ptr_addl (v : Val) (o : Ptrofs) (n : Int64) :
    Val.offset_ptr v (POfs.add o (POfs.of_int64 n)) =
      Val.addl (Val.offset_ptr v o) (.Vlong n) := by
  cases v <;> try rfl
  show Val.Vptr _ (POfs.add _ _) = Val.Vptr _ (POfs.add (POfs.add _ _) _)
  rw [POfs.add_assoc]

/-- `SelectLongproof.eval_addlimm`. -/
theorem eval_addlimm (n : Int64) :
    unary_constructor_sound ge sp e m (SelectLong.addlimm n) (fun x => Val.addl x (.Vlong n)) := by
  intro le a x ha
  unfold SelectLong.addlimm
  split
  · rename_i h
    refine ⟨x, ha, ?_⟩
    have hn : n = I64.zero := by simpa [I64.eq] using h
    subst hn
    cases x with
    | Vlong i =>
        show Val.lessdef (.Vlong (I64.add i I64.zero)) _
        rw [I64.add_zero]; exact .lessdef_refl _
    | Vptr b o =>
        show Val.lessdef (.Vptr b (POfs.add o (POfs.of_int64 I64.zero))) _
        rw [show POfs.of_int64 I64.zero = POfs.zero by decide, POfs.add_zero]
        exact .lessdef_refl _
    | _ => exact .lessdef_undef _
  · split
    · cases inv0 ha
      refine ⟨_, op0 rfl, ?_⟩
      rw [I64.add_commut]
      exact .lessdef_refl _
    · cases inv0 ha
      refine ⟨_, op0 rfl, ?_⟩
      show Val.lessdef (Val.addl _ _) _
      rw [← Genv.shift_symbol_address_64 ge _ _ _ rfl, POfs.add_commut]
      exact .lessdef_refl _
    · cases inv0 ha
      refine ⟨_, op0 rfl, ?_⟩
      cases sp <;> try exact .lessdef_undef _
      show Val.lessdef (Val.Vptr _ (POfs.add (POfs.add _ _) _)) (Val.Vptr _ (POfs.add _ _))
      rw [POfs.add_assoc, POfs.add_commut (POfs.of_int64 n)]
      exact .lessdef_refl _
    · obtain ⟨x, hx, ⟨⟩⟩ := inv1 ha
      refine ⟨_, op1 hx rfl, ?_⟩
      show Val.lessdef (Val.addl (Val.addl _ _) _) _
      rw [Val.addl_assoc, I64.add_commut]
      exact .lessdef_refl _
    · exact ⟨_, op1 ha rfl, .lessdef_refl _⟩

/-- `SelectLongproof.eval_addl`. -/
theorem eval_addl : binary_constructor_sound ge sp e m SelectLong.addl Val.addl := by
  intro le a x b y ha hb
  unfold SelectLong.addl
  split
  · cases inv0 ha
    rw [Val.addl_commut]
    exact eval_addlimm ge sp e m _ le _ _ hb
  · cases inv0 hb
    exact eval_addlimm ge sp e m _ le _ _ ha
  · obtain ⟨x, hx, ⟨⟩⟩ := inv1 ha
    obtain ⟨y, hy, ⟨⟩⟩ := inv1 hb
    rw [Val.addl_assoc, Val.addl_permut (.Vlong _), ← Val.addl_assoc]
    exact eval_addlimm ge sp e m _ le _ _ (op2 hx hy rfl)
  · obtain ⟨x, hx, ⟨⟩⟩ := inv1 ha
    cases inv0 hb
    refine ⟨_, op2 (op0 rfl) hx rfl, ?_⟩
    rw [POfs.add_commut, offset_ptr_addl, Val.addl_assoc x, Val.addl_commut x,
      Val.addl_commut (.Vlong _)]
    exact .lessdef_refl _
  · cases inv0 ha
    obtain ⟨y, hy, ⟨⟩⟩ := inv1 hb
    refine ⟨_, op2 (op0 rfl) hy rfl, ?_⟩
    rw [offset_ptr_addl, Val.addl_assoc, Val.addl_commut y]
    exact .lessdef_refl _
  · obtain ⟨x, hx, ⟨⟩⟩ := inv1 ha
    rw [Val.addl_assoc, Val.addl_commut (.Vlong _), ← Val.addl_assoc]
    exact eval_addlimm ge sp e m _ le _ _ (op2 hx hb rfl)
  · obtain ⟨y, hy, ⟨⟩⟩ := inv1 hb
    rw [← Val.addl_assoc]
    exact eval_addlimm ge sp e m _ le _ _ (op2 ha hy rfl)
  · split
    · rename_i h; cases arithShiftl?_some h
      obtain ⟨x, hx, ⟨⟩⟩ := inv1 ha
      rw [Val.addl_commut]
      exact ⟨_, op2 hb hx rfl, .lessdef_refl _⟩
    · rename_i h; cases arithShiftl?_some h
      obtain ⟨y, hy, ⟨⟩⟩ := inv1 hb
      exact ⟨_, op2 ha hy rfl, .lessdef_refl _⟩
    · split
      · rename_i h; cases extend?_some h
        obtain ⟨x, hx, ⟨⟩⟩ := inv1 ha
        rw [Val.addl_commut]
        exact ⟨_, op2 hb hx rfl, .lessdef_refl _⟩
      · rename_i h; cases extend?_some h
        obtain ⟨y, hy, ⟨⟩⟩ := inv1 hb
        exact ⟨_, op2 ha hy rfl, .lessdef_refl _⟩
      · split
        · obtain ⟨x, x', hx, hx', ⟨⟩⟩ := inv2 ha
          rw [Val.addl_commut]
          exact ⟨_, op3 hb hx hx' rfl, .lessdef_refl _⟩
        · obtain ⟨y, y', hy, hy', ⟨⟩⟩ := inv2 hb
          exact ⟨_, op3 ha hy hy' rfl, .lessdef_refl _⟩
        · exact ⟨_, op2 ha hb rfl, .lessdef_refl _⟩

/-- `SelectLongproof.eval_negl`. -/
theorem eval_negl :
    unary_constructor_sound ge sp e m SelectLong.negl Val.negl := by
  intro le a x ha
  unfold SelectLong.negl
  split
  · cases inv0 ha
    exact ⟨_, op0 rfl, .lessdef_refl _⟩
  · split
    · rename_i h; cases arithShiftl?_some h
      obtain ⟨x, hx, ⟨⟩⟩ := inv1 ha
      exact ⟨_, op1 hx rfl, .lessdef_refl _⟩
    · exact ⟨_, op1 ha rfl, .lessdef_refl _⟩

/-- `SelectLongproof.eval_subl`. -/
theorem eval_subl : binary_constructor_sound ge sp e m SelectLong.subl Val.subl := by
  intro le a x b y ha hb
  unfold SelectLong.subl
  split
  · cases inv0 hb
    rw [Val.subl_addl_opp]
    exact eval_addlimm ge sp e m _ le _ _ ha
  · obtain ⟨x, hx, ⟨⟩⟩ := inv1 ha
    obtain ⟨y, hy, ⟨⟩⟩ := inv1 hb
    rw [Val.subl_addl_l, Val.subl_addl_r, Val.addl_assoc,
      show Val.addl (.Vlong _) (.Vlong _) = Val.Vlong (I64.add _ _) from rfl, I64.add_commut,
      ← I64.sub_add_opp]
    exact eval_addlimm ge sp e m _ le _ _ (op2 hx hy rfl)
  · obtain ⟨x, hx, ⟨⟩⟩ := inv1 ha
    rw [Val.subl_addl_l]
    exact eval_addlimm ge sp e m _ le _ _ (op2 hx hb rfl)
  · obtain ⟨y, hy, ⟨⟩⟩ := inv1 hb
    rw [Val.subl_addl_r]
    exact eval_addlimm ge sp e m _ le _ _ (op2 ha hy rfl)
  · split
    · rename_i h; cases arithShiftl?_some h
      obtain ⟨y, hy, ⟨⟩⟩ := inv1 hb
      exact ⟨_, op2 ha hy rfl, .lessdef_refl _⟩
    · split
      · obtain ⟨y, hy, ⟨⟩⟩ := inv1 hb
        exact ⟨_, op2 ha hy rfl, .lessdef_refl _⟩
      · obtain ⟨y, y', hy, hy', ⟨⟩⟩ := inv2 hb
        exact ⟨_, op3 ha hy hy' rfl, .lessdef_refl _⟩
      · exact ⟨_, op2 ha hb rfl, .lessdef_refl _⟩

/-! ## Immediate shifts -/

omit [ExternalCalls] in
private theorem eq_zero {n : Int32} (h : I32.eq n I32.zero = true) : n = I32.zero := by
  simpa [I32.eq] using h

omit [ExternalCalls] in
private theorem eq_zero_l {n : Int64} (h : I64.eq n I64.zero = true) : n = I64.zero := by
  simpa [I64.eq] using h

omit [ExternalCalls] in
private theorem shl_int {x : Int64} {n : Int32} (h : I32.ltu n I64.iwordsize' = true) :
    Val.shll (.Vlong x) (.Vint n) = .Vlong (I64.shl' x n) := by simp [Val.shll, h]
omit [ExternalCalls] in
private theorem shru_int {x : Int64} {n : Int32} (h : I32.ltu n I64.iwordsize' = true) :
    Val.shrlu (.Vlong x) (.Vint n) = .Vlong (I64.shru' x n) := by simp [Val.shrlu, h]
omit [ExternalCalls] in
private theorem shr_int {x : Int64} {n : Int32} (h : I32.ltu n I64.iwordsize' = true) :
    Val.shrl (.Vlong x) (.Vint n) = .Vlong (I64.shr' x n) := by simp [Val.shrl, h]

omit [ExternalCalls] in
private theorem shl_shl {x : Val} {a n : Int32} (ha : I32.ltu a I64.iwordsize' = true)
    (hn : I32.ltu n I64.iwordsize' = true) (h : I32.ltu (I32.add a n) I64.iwordsize' = true) :
    Val.shll (Val.shll x (.Vint a)) (.Vint n) = Val.shll x (.Vint (I32.add a n)) := by
  cases x <;> try rfl
  rw [shl_int ha, shl_int hn, shl_int h, I64.shl'_shl' _ _ _ ha hn h]

omit [ExternalCalls] in
private theorem shru_shru {x : Val} {a n : Int32} (ha : I32.ltu a I64.iwordsize' = true)
    (hn : I32.ltu n I64.iwordsize' = true) (h : I32.ltu (I32.add a n) I64.iwordsize' = true) :
    Val.shrlu (Val.shrlu x (.Vint a)) (.Vint n) = Val.shrlu x (.Vint (I32.add a n)) := by
  cases x <;> try rfl
  rw [shru_int ha, shru_int hn, shru_int h, I64.shru'_shru' _ _ _ ha hn h]

omit [ExternalCalls] in
private theorem shr_shr {x : Val} {a n : Int32} (ha : I32.ltu a I64.iwordsize' = true)
    (hn : I32.ltu n I64.iwordsize' = true) (h : I32.ltu (I32.add a n) I64.iwordsize' = true) :
    Val.shrl (Val.shrl x (.Vint a)) (.Vint n) = Val.shrl x (.Vint (I32.add a n)) := by
  cases x <;> try rfl
  rw [shr_int ha, shr_int hn, shr_int h, I64.shr'_shr' _ _ _ ha hn h]

omit [ExternalCalls] in
/-- `SelectLongproof.sub_shift_amount`. -/
private theorem sub_range {a n : Int32} (ha : I32.ltu a I64.iwordsize' = true)
    (h : n.toNat ≤ a.toNat) : I32.ltu (I32.sub a n) I64.iwordsize' = true := by
  rw [i64_ltu_wordsize] at *
  rw [i32_sub_toNat h]
  omega

omit [ExternalCalls] in
private theorem width_sub (n : Int32) :
    ((I64.wordsize : Int) - I32.unsigned n).toNat = I64.wordsize - n.toNat := by
  simp only [I32.unsigned]; omega

theorem eval_shllimm_base (le : Letenv) (a : Expr) (n : Int32) (x : Val)
    (ha : EvalExpr ge sp e m le a x) (h : I32.ltu n I64.iwordsize' = true) :
    EvalExpr ge sp e m le (shllimm_base a n) (Val.shll x (.Vint n)) :=
  op1 ha (by show some (Val.shll x (.Vint (mk_amount64 n).val)) = _; rw [mk_a64 h])

theorem eval_shrluimm_base (le : Letenv) (a : Expr) (n : Int32) (x : Val)
    (ha : EvalExpr ge sp e m le a x) (h : I32.ltu n I64.iwordsize' = true) :
    EvalExpr ge sp e m le (shrluimm_base a n) (Val.shrlu x (.Vint n)) :=
  op1 ha (by show some (Val.shrlu x (.Vint (mk_amount64 n).val)) = _; rw [mk_a64 h])

theorem eval_shrlimm_base (le : Letenv) (a : Expr) (n : Int32) (x : Val)
    (ha : EvalExpr ge sp e m le a x) (h : I32.ltu n I64.iwordsize' = true) :
    EvalExpr ge sp e m le (shrlimm_base a n) (Val.shrl x (.Vint n)) :=
  op1 ha (by show some (Val.shrl x (.Vint (mk_amount64 n).val)) = _; rw [mk_a64 h])

/-- `SelectLongproof.eval_shllimm`. -/
theorem eval_shllimm (n : Int32) :
    unary_constructor_sound ge sp e m (fun a => SelectLong.shllimm a n)
      (fun x => Val.shll x (.Vint n)) := by
  intro le a x ha
  show ∃ v, EvalExpr ge sp e m le (SelectLong.shllimm a n) v ∧
    Val.lessdef (Val.shll x (.Vint n)) v
  unfold SelectLong.shllimm
  split
  · rename_i h; cases eq_zero h
    refine ⟨x, ha, ?_⟩
    cases x with
    | Vlong i => rw [shl_int (by decide), I64.shl'_zero]; exact .lessdef_refl _
    | _ => exact .lessdef_undef _
  · split
    · exact ⟨_, op2 ha (op0 rfl) rfl, .lessdef_refl _⟩
    · rename_i hn; have hn : I32.ltu n I64.iwordsize' = true := by simpa using hn
      have dfl := eval_shllimm_base ge sp e m le _ n _ ha hn
      split
      · cases inv0 ha
        exact ⟨_, op0 rfl, by rw [shl_int hn]; exact .lessdef_refl _⟩
      · split
        · rename_i h
          obtain ⟨x, hx, ⟨⟩⟩ := inv1 ha
          exact ⟨_, eval_shllimm_base ge sp e m le _ _ _ hx h,
            by simp only [eval_shiftl, shl_shl (a64_range _) hn h]; exact .lessdef_refl _⟩
        · exact ⟨_, dfl, .lessdef_refl _⟩
      · obtain ⟨x, hx, ⟨⟩⟩ := inv1 ha
        exact ⟨_, op1 hx rfl, by rw [mk_a64 hn]; exact .lessdef_refl _⟩
      · obtain ⟨x, hx, ⟨⟩⟩ := inv1 ha
        exact ⟨_, op1 hx rfl, by rw [mk_a64 hn]; exact .lessdef_refl _⟩
      · split
        · rename_i h
          obtain ⟨x, hx, ⟨⟩⟩ := inv1 ha
          exact ⟨_, op1 hx rfl,
            by rw [mk_a64 h, shl_shl (a64_range _) hn h]; exact .lessdef_refl _⟩
        · exact ⟨_, dfl, .lessdef_refl _⟩
      · split
        · rename_i h
          obtain ⟨x, hx, ⟨⟩⟩ := inv1 ha
          exact ⟨_, op1 hx rfl,
            by rw [mk_a64 h, shl_shl (a64_range _) hn h]; exact .lessdef_refl _⟩
        · exact ⟨_, dfl, .lessdef_refl _⟩
      · split
        · rename_i h
          obtain ⟨x, hx, ⟨⟩⟩ := inv1 ha
          exact ⟨_, op1 hx rfl,
            by simp only [eval_extend]; rw [mk_a64 h, shl_shl (a64_range _) hn h]
               exact .lessdef_refl _⟩
        · exact ⟨_, dfl, .lessdef_refl _⟩
      · exact ⟨_, dfl, .lessdef_refl _⟩

/-- `SelectLongproof.eval_shrluimm`. -/
theorem eval_shrluimm (n : Int32) :
    unary_constructor_sound ge sp e m (fun a => SelectLong.shrluimm a n)
      (fun x => Val.shrlu x (.Vint n)) := by
  intro le a x ha
  show ∃ v, EvalExpr ge sp e m le (SelectLong.shrluimm a n) v ∧
    Val.lessdef (Val.shrlu x (.Vint n)) v
  unfold SelectLong.shrluimm
  split
  · rename_i h; cases eq_zero h
    refine ⟨x, ha, ?_⟩
    cases x with
    | Vlong i => rw [shru_int (by decide), I64.shru'_zero]; exact .lessdef_refl _
    | _ => exact .lessdef_undef _
  · split
    · exact ⟨_, op2 ha (op0 rfl) rfl, .lessdef_refl _⟩
    · rename_i hn; have hn : I32.ltu n I64.iwordsize' = true := by simpa using hn
      have dfl := eval_shrluimm_base ge sp e m le _ n _ ha hn
      split
      · cases inv0 ha
        exact ⟨_, op0 rfl, by rw [shru_int hn]; exact .lessdef_refl _⟩
      · rename_i a t₁
        obtain ⟨x, hx, ⟨⟩⟩ := inv1 ha
        have hr := a64_range a
        split
        · rename_i h
          have hs := sub_range hr (Nat.le_of_lt (i32_ltu.mp h))
          refine ⟨_, op1 hx rfl, ?_⟩
          cases x <;> try exact .lessdef_undef _
          simp only [eval_shiftl, Val.zero_ext_l, width_sub]
          rw [mk_a64 hs, shl_int hr, shru_int hn, shl_int hs,
            i64_shru'_shl' _ _ _ (i64_ltu_wordsize.mp hr), if_pos (i32_ltu.mp h)]
          exact .lessdef_refl _
        · rename_i h
          have hs := sub_range (n := a.val) hn (by rw [i32_ltu] at h; omega)
          refine ⟨_, op1 hx rfl, ?_⟩
          cases x <;> try exact .lessdef_undef _
          simp only [eval_shiftl]
          rw [mk_a64 hs, shl_int hr, shru_int hn, shru_int hs,
            i64_shru'_shl' _ _ _ (i64_ltu_wordsize.mp hr), if_neg (fun h' => h (i32_ltu.mpr h'))]
          simp only [Val.zero_ext_l, width_sub]
          exact .lessdef_refl _
      · split
        · rename_i h
          obtain ⟨x, hx, ⟨⟩⟩ := inv1 ha
          exact ⟨_, eval_shrluimm_base ge sp e m le _ _ _ hx h,
            by simp only [eval_shiftl, shru_shru (a64_range _) hn h]; exact .lessdef_refl _⟩
        · exact ⟨_, dfl, .lessdef_refl _⟩
      · obtain ⟨x, hx, ⟨⟩⟩ := inv1 ha
        rename_i s _
        split
        · rename_i h
          refine ⟨_, op1 hx rfl, ?_⟩
          cases x <;> try exact .lessdef_undef _
          simp only [Val.zero_ext_l]
          rw [mk_a64 hn, shru_int hn, shru_int hn]
          have hs : s.toNat = (s - I32.unsigned n).toNat + n.toNat := by
            simp only [I32.unsigned] at *; omega
          rw [hs, i64_shru'_zero_ext]
          exact .lessdef_refl _
        · rename_i h
          refine ⟨_, op0 rfl, ?_⟩
          cases x <;> try exact .lessdef_undef _
          simp only [Val.zero_ext_l]
          rw [shru_int hn, i64_shru'_zero_ext_0 _ _ _ (by simp only [I32.unsigned] at h; omega)]
          exact .lessdef_refl _
      · exact ⟨_, dfl, .lessdef_refl _⟩

/-- `SelectLongproof.eval_shrlimm`. -/
theorem eval_shrlimm (n : Int32) :
    unary_constructor_sound ge sp e m (fun a => SelectLong.shrlimm a n)
      (fun x => Val.shrl x (.Vint n)) := by
  intro le a x ha
  show ∃ v, EvalExpr ge sp e m le (SelectLong.shrlimm a n) v ∧
    Val.lessdef (Val.shrl x (.Vint n)) v
  unfold SelectLong.shrlimm
  split
  · rename_i h; cases eq_zero h
    refine ⟨x, ha, ?_⟩
    cases x with
    | Vlong i => rw [shr_int (by decide), I64.shr'_zero]; exact .lessdef_refl _
    | _ => exact .lessdef_undef _
  · split
    · exact ⟨_, op2 ha (op0 rfl) rfl, .lessdef_refl _⟩
    · rename_i hn; have hn : I32.ltu n I64.iwordsize' = true := by simpa using hn
      have dfl := eval_shrlimm_base ge sp e m le _ n _ ha hn
      split
      · cases inv0 ha
        exact ⟨_, op0 rfl, by rw [shr_int hn]; exact .lessdef_refl _⟩
      · rename_i a t₁
        obtain ⟨x, hx, ⟨⟩⟩ := inv1 ha
        have hr := a64_range a
        split
        · rename_i h
          have hs := sub_range hr (Nat.le_of_lt (i32_ltu.mp h))
          refine ⟨_, op1 hx rfl, ?_⟩
          cases x <;> try exact .lessdef_undef _
          simp only [eval_shiftl, Val.sign_ext_l, width_sub]
          rw [mk_a64 hs, shl_int hr, shr_int hn, shl_int hs,
            i64_shr'_shl' _ _ _ (i64_ltu_wordsize.mp hr) (i64_ltu_wordsize.mp hn),
            if_pos (i32_ltu.mp h)]
          exact .lessdef_refl _
        · rename_i h
          have hs := sub_range (n := a.val) hn (by rw [i32_ltu] at h; omega)
          refine ⟨_, op1 hx rfl, ?_⟩
          cases x <;> try exact .lessdef_undef _
          simp only [eval_shiftl]
          rw [mk_a64 hs, shl_int hr, shr_int hn, shr_int hs,
            i64_shr'_shl' _ _ _ (i64_ltu_wordsize.mp hr) (i64_ltu_wordsize.mp hn),
            if_neg (fun h' => h (i32_ltu.mpr h'))]
          simp only [Val.sign_ext_l, width_sub]
          exact .lessdef_refl _
      · split
        · rename_i h
          obtain ⟨x, hx, ⟨⟩⟩ := inv1 ha
          exact ⟨_, eval_shrlimm_base ge sp e m le _ _ _ hx h,
            by simp only [eval_shiftl, shr_shr (a64_range _) hn h]; exact .lessdef_refl _⟩
        · exact ⟨_, dfl, .lessdef_refl _⟩
      · split
        · rename_i s _ h
          obtain ⟨x, hx, ⟨⟩⟩ := inv1 ha
          refine ⟨_, op1 hx rfl, ?_⟩
          cases x <;> try exact .lessdef_undef _
          simp only [Val.sign_ext_l]
          rw [mk_a64 hn, shr_int hn, shr_int hn]
          have hw : I64.wordsize = 64 := rfl
          have hs : s.toNat = (s - I32.unsigned n).toNat + n.toNat := by
            simp only [I32.unsigned] at *; omega
          rw [hs, i64_shr'_sign_ext _ _ _ (by omega)
            (by simp only [I32.unsigned] at *; omega)]
          exact .lessdef_refl _
        · exact ⟨_, dfl, .lessdef_refl _⟩
      · exact ⟨_, dfl, .lessdef_refl _⟩

/-! ## Multiplication -/

omit [ExternalCalls] in
/-- `Val.shll_mul`. -/
private theorem shll_mull (x : Val) (n : Int32) :
    Val.mull x (Val.shll (.Vlong I64.one) (.Vint n)) = Val.shll x (.Vint n) := by
  cases x <;> try (simp only [Val.shll]; split <;> rfl)
  simp only [Val.shll]
  split
  · exact congrArg Val.Vlong (I64.shl'_mul _ _).symm
  · rfl

/-- `SelectLongproof.eval_mullimm_base`. -/
theorem eval_mullimm_base (n : Int64) :
    unary_constructor_sound ge sp e m (SelectLong.mullimm_base n)
      (fun x => Val.mull x (.Vlong n)) := by
  intro le a x ha
  show ∃ v, _ ∧ Val.lessdef (Val.mull x (.Vlong n)) v
  have dfl : ∃ v, EvalExpr ge sp e m le
      (.Eop .Omull (.Eop (.Olongconst n) .Enil ::: a ::: .Enil)) v ∧
      Val.lessdef (Val.mull x (.Vlong n)) v :=
    ⟨_, op2 (op0 rfl) ha rfl, by rw [Val.mull_commut]; exact .lessdef_refl _⟩
  have hdec := I64.one_bits'_decomp n
  have hrange := I64.one_bits'_range n
  unfold SelectLong.mullimm_base
  split
  · rename_i i hb
    rw [hb] at hdec hrange
    simp only [List.foldr_cons, List.foldr_nil, I64.add_zero] at hdec
    have hi := hrange i (by simp)
    rw [show Val.mull x (.Vlong n) = Val.shll x (.Vint i) by
      rw [← shll_mull, shl_int hi, hdec]]
    exact eval_shllimm ge sp e m i le a x ha
  · rename_i i j hb
    rw [hb] at hdec hrange
    simp only [List.foldr_cons, List.foldr_nil, I64.add_zero] at hdec
    have hi := hrange i (by simp)
    have hj := hrange j (by simp)
    have hv : EvalExpr ge sp e m (x :: le) (.Eletvar 0) x := .eval_Eletvar _ 0 x (by simp)
    obtain ⟨v₁, e₁, l₁⟩ := eval_shllimm ge sp e m i _ _ _ hv
    obtain ⟨v₂, e₂, l₂⟩ := eval_shllimm ge sp e m j _ _ _ hv
    obtain ⟨v, ev, lv⟩ := eval_addl ge sp e m _ _ _ _ _ e₁ e₂
    refine ⟨v, .eval_Elet _ _ _ _ _ ha ev, ?_⟩
    have hsem : Val.mull x (.Vlong n) =
        Val.addl (Val.shll x (.Vint i)) (Val.shll x (.Vint j)) := by
      rw [← shll_mull x i, ← shll_mull x j, ← Val.mull_addl_distr_r,
        shl_int hi, shl_int hj, ← hdec]
      rfl
    rw [hsem]
    exact Val.lessdef_trans _ _ _ (Val.addl_lessdef _ _ _ _ l₁ l₂) lv
  · exact dfl

/-- `SelectLongproof.eval_mullimm`. -/
theorem eval_mullimm (n : Int64) :
    unary_constructor_sound ge sp e m (SelectLong.mullimm n)
      (fun x => Val.mull x (.Vlong n)) := by
  intro le a x ha
  show ∃ v, _ ∧ Val.lessdef (Val.mull x (.Vlong n)) v
  unfold SelectLong.mullimm
  split
  · rename_i h; cases eq_zero_l h
    refine ⟨_, op0 rfl, ?_⟩
    cases x with
    | Vlong i =>
        show Val.lessdef (.Vlong (I64.mul i I64.zero)) _
        rw [I64.mul_zero]; exact .lessdef_refl _
    | _ => exact .lessdef_undef _
  · split
    · rename_i h
      have hn : n = I64.one := by simpa [I64.eq] using h
      subst hn
      refine ⟨x, ha, ?_⟩
      cases x with
      | Vlong i =>
          show Val.lessdef (.Vlong (I64.mul i I64.one)) _
          rw [I64.mul_one]; exact .lessdef_refl _
      | _ => exact .lessdef_undef _
    · split
      · cases inv0 ha
        exact ⟨_, op0 rfl, by rw [I64.mul_commut]; exact .lessdef_refl _⟩
      · obtain ⟨x, hx, ⟨⟩⟩ := inv1 ha
        rw [Val.mull_addl_distr_l]
        obtain ⟨v, ev, lv⟩ := eval_mullimm_base ge sp e m n _ _ _ hx
        obtain ⟨w, ew, lw⟩ := eval_addlimm ge sp e m (I64.mul n _) _ _ _ ev
        refine ⟨w, ew, Val.lessdef_trans _ _ _ (Val.addl_lessdef _ _ _ _ lv ?_) lw⟩
        rw [I64.mul_commut]; exact .lessdef_refl _
      · exact eval_mullimm_base ge sp e m n _ _ _ ha

/-- `SelectLongproof.eval_mull`. -/
theorem eval_mull : binary_constructor_sound ge sp e m SelectLong.mull Val.mull := by
  intro le a x b y ha hb
  unfold SelectLong.mull
  split
  · cases inv0 ha
    rw [Val.mull_commut]
    exact eval_mullimm ge sp e m _ le _ _ hb
  · cases inv0 hb
    exact eval_mullimm ge sp e m _ le _ _ ha
  · exact ⟨_, op2 ha hb rfl, .lessdef_refl _⟩

/-- `SelectLongproof.eval_mullhs`. -/
theorem eval_mullhs (n : Int64) :
    unary_constructor_sound ge sp e m (fun a => mullhs a n)
      (fun x => Val.mullhs x (.Vlong n)) :=
  fun _ _ _ ha => ⟨_, op2 ha (op0 rfl) rfl, .lessdef_refl _⟩

/-- `SelectLongproof.eval_mullhu`. -/
theorem eval_mullhu (n : Int64) :
    unary_constructor_sound ge sp e m (fun a => mullhu a n)
      (fun x => Val.mullhu x (.Vlong n)) :=
  fun _ _ _ ha => ⟨_, op2 ha (op0 rfl) rfl, .lessdef_refl _⟩

/-! ## Integer conversions -/

/-- `SelectLongproof.eval_zero_ext_l`. -/
theorem eval_zero_ext_l (sz : Int) (_hsz : 0 ≤ sz) :
    unary_constructor_sound ge sp e m (SelectLong.zero_ext_l sz) (Val.zero_ext_l sz.toNat) := by
  intro le a x ha
  unfold SelectLong.zero_ext_l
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
      simp only [eval_shiftl, Val.zero_ext_l]
      rw [shl_int (a64_range a), shl_int (a64_range a), i64_shl'_zero_ext,
        show (sz - I32.unsigned a.val).toNat + a.val.toNat = sz.toNat by
          simp only [I32.unsigned] at *; omega]
      exact .lessdef_refl _
    · exact ⟨_, op1 ha rfl, .lessdef_refl _⟩
  · exact ⟨_, op1 ha rfl, .lessdef_refl _⟩

/-! ## Bitwise not, and, or, xor -/

/-- `SelectLongproof.eval_notl`. -/
theorem eval_notl : unary_constructor_sound ge sp e m SelectLong.notl Val.notl := by
  have inv : ∀ v, Val.lessdef (Val.notl (Val.notl v)) v := by
    intro v
    cases v <;> try exact .lessdef_undef _
    simp only [Val.notl, I64.not_involutive]
    exact .lessdef_refl _
  intro le a x ha
  unfold SelectLong.notl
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
    simp only [Val.notl, Val.andl, Val.orl, i64_not_and_or_not, I64.not_involutive]
    rw [i64_or_commut]; exact .lessdef_refl _
  · obtain ⟨x, y, hx, hy, ⟨⟩⟩ := inv2 ha
    refine ⟨_, op2 hy hx rfl, ?_⟩
    cases x <;> cases y <;> try exact .lessdef_undef _
    simp only [Val.notl, Val.andl, Val.orl, i64_not_or_and_not, I64.not_involutive]
    rw [i64_and_commut]; exact .lessdef_refl _
  · obtain ⟨x, y, hx, hy, ⟨⟩⟩ := inv2 ha
    refine ⟨_, op2 hx hy rfl, ?_⟩
    rw [Val.notl_xorl, Val.notl_xorl, Val.xorl_assoc]; exact .lessdef_refl _
  · obtain ⟨x, y, hx, hy, ⟨⟩⟩ := inv2 ha
    refine ⟨_, op2 hx hy rfl, ?_⟩
    cases x <;> cases y <;> try exact .lessdef_undef _
    simp only [Val.notl, Val.xorl, I64.not, i64_xor_assoc, i64_xor_idem, i64_xor_zero]
    exact .lessdef_refl _
  · exact ⟨_, op1 ha rfl, .lessdef_refl _⟩

/-- `SelectLongproof.eval_andlimm_base`. -/
theorem eval_andlimm_base (n : Int64) :
    unary_constructor_sound ge sp e m (SelectLong.andlimm_base n)
      (fun x => Val.andl x (.Vlong n)) := by
  intro le a x ha
  show ∃ v, _ ∧ Val.lessdef (Val.andl x (.Vlong n)) v
  unfold SelectLong.andlimm_base
  split
  · rename_i h; cases eq_zero_l h
    refine ⟨_, op0 rfl, ?_⟩
    cases x <;> try exact .lessdef_undef _
    simp only [Val.andl, i64_and_zero]; exact .lessdef_refl _
  · split
    · rename_i h
      have hn : n = I64.mone := by simpa [I64.eq] using h
      subst hn
      refine ⟨x, ha, ?_⟩
      cases x <;> try exact .lessdef_undef _
      simp only [Val.andl, i64_and_mone]; exact .lessdef_refl _
    · split
      · rename_i s hs
        obtain ⟨h0, hn⟩ := Z_is_power2m1_sound hs
        have hn : n = I64.repr ((2 ^ s.toNat - 1 : Nat) : Int) := by
          rw [← I64.repr_unsigned n, hn]
          congr 1
          have := Nat.one_le_two_pow (n := s.toNat)
          rw [Int.natCast_sub this]; simp
        rw [hn, ← Val.zero_ext_andl]
        exact eval_zero_ext_l ge sp e m s h0 le a x ha
      · exact ⟨_, op1 ha rfl, .lessdef_refl _⟩

/-- `SelectLongproof.eval_andlimm`. -/
theorem eval_andlimm (n : Int64) :
    unary_constructor_sound ge sp e m (SelectLong.andlimm n)
      (fun x => Val.andl x (.Vlong n)) := by
  intro le a x ha
  show ∃ v, _ ∧ Val.lessdef (Val.andl x (.Vlong n)) v
  unfold SelectLong.andlimm
  split
  · cases inv0 ha
    exact ⟨_, op0 rfl, by rw [i64_and_commut]; exact .lessdef_refl _⟩
  · obtain ⟨x, hx, ⟨⟩⟩ := inv1 ha
    rw [Val.andl_assoc, i64_and_commut n]
    exact eval_andlimm_base ge sp e m _ le _ _ hx
  · split
    · obtain ⟨x, hx, ⟨⟩⟩ := inv1 ha
      rw [Val.zero_ext_andl, Val.andl_assoc, i64_and_commut n]
      exact eval_andlimm_base ge sp e m _ le _ _ hx
    · exact eval_andlimm_base ge sp e m _ le _ _ ha
  · exact eval_andlimm_base ge sp e m _ le _ _ ha

/-- `SelectLongproof.eval_andl`. -/
theorem eval_andl : binary_constructor_sound ge sp e m SelectLong.andl Val.andl := by
  intro le a x b y ha hb
  unfold SelectLong.andl
  split
  · cases inv0 ha
    rw [Val.andl_commut]; exact eval_andlimm ge sp e m _ le _ _ hb
  · cases inv0 hb
    exact eval_andlimm ge sp e m _ le _ _ ha
  · obtain ⟨x, hx, ⟨⟩⟩ := inv1 ha
    rw [Val.andl_commut]; exact ⟨_, op2 hb hx rfl, .lessdef_refl _⟩
  · obtain ⟨y, hy, ⟨⟩⟩ := inv1 hb
    exact ⟨_, op2 ha hy rfl, .lessdef_refl _⟩
  · obtain ⟨x, hx, ⟨⟩⟩ := inv1 ha
    rw [Val.andl_commut]; exact ⟨_, op2 hb hx rfl, .lessdef_refl _⟩
  · obtain ⟨y, hy, ⟨⟩⟩ := inv1 hb
    exact ⟨_, op2 ha hy rfl, .lessdef_refl _⟩
  · obtain ⟨x, hx, ⟨⟩⟩ := inv1 ha
    rw [Val.andl_commut]; exact ⟨_, op2 hb hx rfl, .lessdef_refl _⟩
  · obtain ⟨y, hy, ⟨⟩⟩ := inv1 hb
    exact ⟨_, op2 ha hy rfl, .lessdef_refl _⟩
  · exact ⟨_, op2 ha hb rfl, .lessdef_refl _⟩

/-- `SelectLongproof.eval_orlimm`. -/
theorem eval_orlimm (n : Int64) :
    unary_constructor_sound ge sp e m (SelectLong.orlimm n)
      (fun x => Val.orl x (.Vlong n)) := by
  intro le a x ha
  show ∃ v, _ ∧ Val.lessdef (Val.orl x (.Vlong n)) v
  unfold SelectLong.orlimm
  split
  · rename_i h; cases eq_zero_l h
    refine ⟨x, ha, ?_⟩
    cases x <;> try exact .lessdef_undef _
    simp only [Val.orl, i64_or_zero]; exact .lessdef_refl _
  · split
    · rename_i h
      have hn : n = I64.mone := by simpa [I64.eq] using h
      subst hn
      refine ⟨_, op0 rfl, ?_⟩
      cases x <;> try exact .lessdef_undef _
      simp only [Val.orl, i64_or_mone]; exact .lessdef_refl _
    · split
      · cases inv0 ha
        exact ⟨_, op0 rfl, by rw [i64_or_commut]; exact .lessdef_refl _⟩
      · obtain ⟨x, hx, ⟨⟩⟩ := inv1 ha
        rw [Val.orl_assoc, show Val.orl (.Vlong _) (.Vlong n) = Val.Vlong (I64.or _ n) from rfl,
          i64_or_commut _ n]
        exact ⟨_, op1 hx rfl, .lessdef_refl _⟩
      · exact ⟨_, op1 ha rfl, .lessdef_refl _⟩

omit [ExternalCalls] in
private theorem or_ror_lessdef (x : Val) (a₁ a₂ : Amount64)
    (h : I32.add a₁.val a₂.val = I64.iwordsize') :
    Val.lessdef (Val.orl (Val.shll x (.Vint a₁.val)) (Val.shrlu x (.Vint a₂.val)))
      (Val.rorl x (.Vint a₂.val)) := by
  cases x <;> try exact .lessdef_undef _
  rw [shl_int (a64_range a₁), shru_int (a64_range a₂)]
  simp only [Val.orl, Val.rorl]
  rw [← i64_or_ror' _ _ _ a₁.property a₂.property h]
  exact .lessdef_refl _

/-- `SelectLongproof.eval_orl`. -/
theorem eval_orl : binary_constructor_sound ge sp e m SelectLong.orl Val.orl := by
  intro le a x b y ha hb
  unfold SelectLong.orl
  split
  · cases inv0 ha
    rw [Val.orl_commut]; exact eval_orlimm ge sp e m _ le _ _ hb
  · cases inv0 hb
    exact eval_orlimm ge sp e m _ le _ _ ha
  · obtain ⟨x, hx, ⟨⟩⟩ := inv1 ha
    rw [Val.orl_commut]; exact ⟨_, op2 hb hx rfl, .lessdef_refl _⟩
  · obtain ⟨y, hy, ⟨⟩⟩ := inv1 hb
    exact ⟨_, op2 ha hy rfl, .lessdef_refl _⟩
  · obtain ⟨x, hx, ⟨⟩⟩ := inv1 ha
    rw [Val.orl_commut]; exact ⟨_, op2 hb hx rfl, .lessdef_refl _⟩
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
      exact ⟨_, op1 hx rfl, by rw [Val.orl_commut]; exact or_ror_lessdef _ _ _ h.1⟩
    · obtain ⟨y, hy, ⟨⟩⟩ := inv1 hb
      exact ⟨_, op2 ha hy rfl, .lessdef_refl _⟩
  · obtain ⟨x, hx, ⟨⟩⟩ := inv1 ha
    rw [Val.orl_commut]; exact ⟨_, op2 hb hx rfl, .lessdef_refl _⟩
  · obtain ⟨y, hy, ⟨⟩⟩ := inv1 hb
    exact ⟨_, op2 ha hy rfl, .lessdef_refl _⟩
  · exact ⟨_, op2 ha hb rfl, .lessdef_refl _⟩

/-- `SelectLongproof.eval_xorlimm_base`. -/
theorem eval_xorlimm_base (n : Int64) :
    unary_constructor_sound ge sp e m (SelectLong.xorlimm_base n)
      (fun x => Val.xorl x (.Vlong n)) := by
  intro le a x ha
  show ∃ v, _ ∧ Val.lessdef (Val.xorl x (.Vlong n)) v
  unfold SelectLong.xorlimm_base
  split
  · rename_i h; cases eq_zero_l h
    refine ⟨x, ha, ?_⟩
    cases x <;> try exact .lessdef_undef _
    simp only [Val.xorl, i64_xor_zero]; exact .lessdef_refl _
  · split
    · rename_i h
      have hn : n = I64.mone := by simpa [I64.eq] using h
      subst hn
      rw [← Val.notl_xorl]
      exact eval_notl ge sp e m le a x ha
    · exact ⟨_, op1 ha rfl, .lessdef_refl _⟩

/-- `SelectLongproof.eval_xorlimm`. -/
theorem eval_xorlimm (n : Int64) :
    unary_constructor_sound ge sp e m (SelectLong.xorlimm n)
      (fun x => Val.xorl x (.Vlong n)) := by
  intro le a x ha
  show ∃ v, _ ∧ Val.lessdef (Val.xorl x (.Vlong n)) v
  unfold SelectLong.xorlimm
  split
  · cases inv0 ha
    exact ⟨_, op0 rfl, by rw [i64_xor_commut]; exact .lessdef_refl _⟩
  · obtain ⟨x, hx, ⟨⟩⟩ := inv1 ha
    rw [Val.xorl_assoc, i64_xor_commut n]
    exact eval_xorlimm_base ge sp e m _ le _ _ hx
  · exact eval_xorlimm_base ge sp e m _ le _ _ ha

/-- `SelectLongproof.eval_xorl`. -/
theorem eval_xorl : binary_constructor_sound ge sp e m SelectLong.xorl Val.xorl := by
  intro le a x b y ha hb
  unfold SelectLong.xorl
  split
  · cases inv0 ha
    rw [Val.xorl_commut]; exact eval_xorlimm ge sp e m _ le _ _ hb
  · cases inv0 hb
    exact eval_xorlimm ge sp e m _ le _ _ ha
  · obtain ⟨x, hx, ⟨⟩⟩ := inv1 ha
    rw [Val.xorl_commut]; exact ⟨_, op2 hb hx rfl, .lessdef_refl _⟩
  · obtain ⟨y, hy, ⟨⟩⟩ := inv1 hb
    exact ⟨_, op2 ha hy rfl, .lessdef_refl _⟩
  · obtain ⟨x, hx, ⟨⟩⟩ := inv1 ha
    rw [Val.xorl_commut]; exact ⟨_, op2 hb hx rfl, .lessdef_refl _⟩
  · obtain ⟨y, hy, ⟨⟩⟩ := inv1 hb
    exact ⟨_, op2 ha hy rfl, .lessdef_refl _⟩
  · obtain ⟨x, hx, ⟨⟩⟩ := inv1 ha
    rw [Val.xorl_commut]; exact ⟨_, op2 hb hx rfl, .lessdef_refl _⟩
  · obtain ⟨y, hy, ⟨⟩⟩ := inv1 hb
    exact ⟨_, op2 ha hy rfl, .lessdef_refl _⟩
  · exact ⟨_, op2 ha hb rfl, .lessdef_refl _⟩

/-! ## Integer division and modulus -/

/-- `SelectLongproof.eval_divls_base`. -/
theorem eval_divls_base (le : Letenv) (a b : Expr) (x y z : Val)
    (ha : EvalExpr ge sp e m le a x) (hb : EvalExpr ge sp e m le b y)
    (h : Val.divls x y = some z) :
    ∃ v, EvalExpr ge sp e m le (SelectLong.divls_base a b) v ∧ Val.lessdef z v :=
  ⟨z, op2 ha hb h, .lessdef_refl _⟩

/-- `SelectLongproof.eval_divlu_base`. -/
theorem eval_divlu_base (le : Letenv) (a b : Expr) (x y z : Val)
    (ha : EvalExpr ge sp e m le a x) (hb : EvalExpr ge sp e m le b y)
    (h : Val.divlu x y = some z) :
    ∃ v, EvalExpr ge sp e m le (SelectLong.divlu_base a b) v ∧ Val.lessdef z v :=
  ⟨z, op2 ha hb h, .lessdef_refl _⟩

private theorem eval_modl_aux (le : Letenv) (divop : Operation) (a b : Expr) (x y q : Val)
    (ha : EvalExpr ge sp e m le a x) (hb : EvalExpr ge sp e m le b y)
    (h : eval_operation ge sp divop [x, y] m = some q) :
    EvalExpr ge sp e m le (SelectLong.modl_aux divop a b) (Val.subl x (Val.mull q y)) := by
  have h0 : EvalExpr ge sp e m (y :: x :: le) (.Eletvar 0) y := .eval_Eletvar _ 0 y (by simp)
  have h1 : EvalExpr ge sp e m (y :: x :: le) (.Eletvar 1) x := .eval_Eletvar _ 1 x (by simp)
  exact .eval_Elet _ _ _ _ _ ha (.eval_Elet _ _ _ _ _ (eval_lift hb)
    (op3 h1 (op2 h1 h0 h) h0 rfl))

/-- `SelectLongproof.eval_modls_base`. -/
theorem eval_modls_base (le : Letenv) (a b : Expr) (x y z : Val)
    (ha : EvalExpr ge sp e m le a x) (hb : EvalExpr ge sp e m le b y)
    (h : Val.modls x y = some z) :
    ∃ v, EvalExpr ge sp e m le (SelectLong.modls_base a b) v ∧ Val.lessdef z v := by
  obtain ⟨q, hq, rfl⟩ := Val.modls_divls x y z h
  exact ⟨_, eval_modl_aux ge sp e m le .Odivl a b x y q ha hb hq, .lessdef_refl _⟩

/-- `SelectLongproof.eval_modlu_base`. -/
theorem eval_modlu_base (le : Letenv) (a b : Expr) (x y z : Val)
    (ha : EvalExpr ge sp e m le a x) (hb : EvalExpr ge sp e m le b y)
    (h : Val.modlu x y = some z) :
    ∃ v, EvalExpr ge sp e m le (SelectLong.modlu_base a b) v ∧ Val.lessdef z v := by
  obtain ⟨q, hq, rfl⟩ := Val.modlu_divlu x y z h
  exact ⟨_, eval_modl_aux ge sp e m le .Odivlu a b x y q ha hb hq, .lessdef_refl _⟩

/-- `SelectLongproof.eval_shrxlimm`. -/
theorem eval_shrxlimm (le : Letenv) (a : Expr) (n : Int32) (x z : Val)
    (ha : EvalExpr ge sp e m le a x) (h : Val.shrxl x (.Vint n) = some z) :
    ∃ v, EvalExpr ge sp e m le (SelectLong.shrxlimm a n) v ∧ Val.lessdef z v := by
  unfold SelectLong.shrxlimm
  split
  · rename_i h0; cases eq_zero h0
    refine ⟨x, ha, ?_⟩
    cases x with
    | Vlong i =>
        have h : some (Val.Vlong (I64.shrx' i I32.zero)) = some z := h
        rw [I64.shrx'_zero] at h
        cases h
        exact .lessdef_refl _
    | _ => cases h
  · exact ⟨z, op1 ha h, .lessdef_refl _⟩

/-! ## General shifts -/

/-- `SelectLongproof.eval_shll`. -/
theorem eval_shll : binary_constructor_sound ge sp e m SelectLong.shll Val.shll := by
  intro le a x b y ha hb
  unfold SelectLong.shll
  split
  · cases inv0 hb
    exact eval_shllimm ge sp e m _ le _ _ ha
  · exact ⟨_, op2 ha hb rfl, .lessdef_refl _⟩

/-- `SelectLongproof.eval_shrl`. -/
theorem eval_shrl : binary_constructor_sound ge sp e m SelectLong.shrl Val.shrl := by
  intro le a x b y ha hb
  unfold SelectLong.shrl
  split
  · cases inv0 hb
    exact eval_shrlimm ge sp e m _ le _ _ ha
  · exact ⟨_, op2 ha hb rfl, .lessdef_refl _⟩

/-- `SelectLongproof.eval_shrlu`. -/
theorem eval_shrlu : binary_constructor_sound ge sp e m SelectLong.shrlu Val.shrlu := by
  intro le a x b y ha hb
  unfold SelectLong.shrlu
  split
  · cases inv0 hb
    exact eval_shrluimm ge sp e m _ le _ _ ha
  · exact ⟨_, op2 ha hb rfl, .lessdef_refl _⟩

/-! ## Comparisons

Long comparisons are partial (`Val.cmpl` returns an option), so the statements
assume that the comparison is defined, as in CompCert. -/

section CompImm

variable (default : Comparison → Int64 → Condition)
variable (intsem : Comparison → Int64 → Int64 → Bool)
variable (sem : Comparison → Val → Val → Option Bool)

/-- `SelectLongproof.eval_complimm`, stated on truth values. -/
theorem eval_complimm
    (sem_int : ∀ c x y, sem c (.Vlong x) (.Vlong y) = some (intsem c x y))
    (sem_undef : ∀ c v, sem c .Vundef v = none)
    (sem_eq : ∀ x y, sem .Ceq (.Vlong x) (.Vlong y) = some (I64.eq x y))
    (sem_ne : ∀ x y, sem .Cne (.Vlong x) (.Vlong y) = some (!I64.eq x y))
    (sem_default : ∀ c v n, sem c v (.Vlong n) = eval_condition (default c n) [v] m)
    (le : Letenv) (c : Comparison) (a : Expr) (n₂ : Int64) (x : Val) (b : Bool)
    (ha : EvalExpr ge sp e m le a x) (h : sem c x (.Vlong n₂) = some b) :
    EvalExpr ge sp e m le (SelectLong.complimm default intsem c a n₂) (Val.of_bool b) := by
  have dfl : EvalExpr ge sp e m le (.Eop (.Ocmp (default c n₂)) (a ::: .Enil))
      (Val.of_bool b) := by
    refine op1 ha ?_
    show some (Val.of_optbool (eval_condition (default c n₂) [x] m)) = _
    rw [← sem_default, h]
    cases b <;> rfl
  unfold SelectLong.complimm
  split
  · cases inv0 ha
    cases (sem_int _ _ _).symm.trans h
    refine op0 ?_
    cases intsem c _ n₂ <;> rfl
  · split
    · rename_i h0; cases eq_zero_l h0
      obtain ⟨x, hx, ⟨⟩⟩ := inv1 ha
      cases x <;> try exact nomatch (sem_undef _ _).symm.trans h
      cases (sem_eq _ _).symm.trans h
      refine op1 hx ?_
      show some (Val.of_optbool (some (I64.eq _ I64.zero))) = _
      cases I64.eq _ I64.zero <;> rfl
    · exact dfl
  · split
    · rename_i h0; cases eq_zero_l h0
      obtain ⟨x, hx, ⟨⟩⟩ := inv1 ha
      cases x <;> try exact nomatch (sem_undef _ _).symm.trans h
      cases (sem_ne _ _).symm.trans h
      refine op1 hx ?_
      show some (Val.of_optbool (some (!I64.eq _ I64.zero))) = _
      cases I64.eq _ I64.zero <;> rfl
    · exact dfl
  · exact dfl

end CompImm

omit [ExternalCalls] in
private theorem of_optbool_some (b : Bool) : some (Val.of_optbool (some b)) =
    some (Val.of_bool b) := by cases b <;> rfl

/-- `SelectLongproof.eval_cmpl`. -/
theorem eval_cmpl (c : Comparison) (le : Letenv) (a : Expr) (x : Val) (b : Expr) (y v : Val)
    (ha : EvalExpr ge sp e m le a x) (hb : EvalExpr ge sp e m le b y)
    (hcmp : Val.cmpl c x y = some v) :
    EvalExpr ge sp e m le (SelectLong.cmpl c a b) v := by
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp hcmp
  unfold SelectLong.cmpl
  split
  · cases inv0 ha
    exact eval_complimm ge sp e m _ _ Val.cmpl_bool (fun _ _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) le _ b _ y r hb
      ((Val.swap_cmpl_bool _ _ _).trans hr)
  · cases inv0 hb
    exact eval_complimm ge sp e m _ _ Val.cmpl_bool (fun _ _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) le _ a _ x r ha hr
  · split
    · rename_i h; cases arithShiftl?_some h
      obtain ⟨x, hx, ⟨⟩⟩ := inv1 ha
      exact op2 hb hx ((congrArg (fun o => some (Val.of_optbool o))
        ((Val.swap_cmpl_bool _ _ _).trans hr)).trans (of_optbool_some r))
    · rename_i h; cases arithShiftl?_some h
      obtain ⟨y, hy, ⟨⟩⟩ := inv1 hb
      exact op2 ha hy ((congrArg (fun o => some (Val.of_optbool o)) hr).trans (of_optbool_some r))
    · exact op2 ha hb ((congrArg (fun o => some (Val.of_optbool o)) hr).trans (of_optbool_some r))

/-- `SelectLongproof.eval_cmplu`. -/
theorem eval_cmplu (c : Comparison) (le : Letenv) (a : Expr) (x : Val) (b : Expr) (y v : Val)
    (ha : EvalExpr ge sp e m le a x) (hb : EvalExpr ge sp e m le b y)
    (hcmp : Val.cmplu (Mem.valid_pointer m) c x y = some v) :
    EvalExpr ge sp e m le (SelectLong.cmplu c a b) v := by
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp hcmp
  unfold SelectLong.cmplu
  split
  · cases inv0 ha
    exact eval_complimm ge sp e m _ _ (Val.cmplu_bool (Mem.valid_pointer m)) (fun _ _ _ => rfl)
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) le _ b _ y r hb
      ((Val.swap_cmplu_bool _ _ _ _).trans hr)
  · cases inv0 hb
    exact eval_complimm ge sp e m _ _ (Val.cmplu_bool (Mem.valid_pointer m)) (fun _ _ _ => rfl)
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) le _ a _ x r ha hr
  · split
    · rename_i h; cases arithShiftl?_some h
      obtain ⟨x, hx, ⟨⟩⟩ := inv1 ha
      exact op2 hb hx ((congrArg (fun o => some (Val.of_optbool o))
        ((Val.swap_cmplu_bool _ _ _ _).trans hr)).trans (of_optbool_some r))
    · rename_i h; cases arithShiftl?_some h
      obtain ⟨y, hy, ⟨⟩⟩ := inv1 hb
      exact op2 ha hy ((congrArg (fun o => some (Val.of_optbool o)) hr).trans (of_optbool_some r))
    · exact op2 ha hb ((congrArg (fun o => some (Val.of_optbool o)) hr).trans (of_optbool_some r))

/-! ## Floating-point conversions -/

/-- `SelectLongproof.eval_longoffloat`. -/
theorem eval_longoffloat (le : Letenv) (a : Expr) (x y : Val)
    (ha : EvalExpr ge sp e m le a x) (h : Val.longoffloat x = some y) :
    ∃ v, EvalExpr ge sp e m le (SelectLong.longoffloat a) v ∧ Val.lessdef y v :=
  ⟨y, op1 ha h, .lessdef_refl _⟩

/-- `SelectLongproof.eval_longuoffloat`. -/
theorem eval_longuoffloat (le : Letenv) (a : Expr) (x y : Val)
    (ha : EvalExpr ge sp e m le a x) (h : Val.longuoffloat x = some y) :
    ∃ v, EvalExpr ge sp e m le (SelectLong.longuoffloat a) v ∧ Val.lessdef y v :=
  ⟨y, op1 ha h, .lessdef_refl _⟩

/-- `SelectLongproof.eval_floatoflong`. -/
theorem eval_floatoflong (le : Letenv) (a : Expr) (x y : Val)
    (ha : EvalExpr ge sp e m le a x) (h : Val.floatoflong x = some y) :
    ∃ v, EvalExpr ge sp e m le (SelectLong.floatoflong a) v ∧ Val.lessdef y v :=
  ⟨y, op1 ha h, .lessdef_refl _⟩

/-- `SelectLongproof.eval_floatoflongu`. -/
theorem eval_floatoflongu (le : Letenv) (a : Expr) (x y : Val)
    (ha : EvalExpr ge sp e m le a x) (h : Val.floatoflongu x = some y) :
    ∃ v, EvalExpr ge sp e m le (SelectLong.floatoflongu a) v ∧ Val.lessdef y v :=
  ⟨y, op1 ha h, .lessdef_refl _⟩

/-- `SelectLongproof.eval_longofsingle`. -/
theorem eval_longofsingle (le : Letenv) (a : Expr) (x y : Val)
    (ha : EvalExpr ge sp e m le a x) (h : Val.longofsingle x = some y) :
    ∃ v, EvalExpr ge sp e m le (SelectLong.longofsingle a) v ∧ Val.lessdef y v :=
  ⟨y, op1 ha h, .lessdef_refl _⟩

/-- `SelectLongproof.eval_longuofsingle`. -/
theorem eval_longuofsingle (le : Letenv) (a : Expr) (x y : Val)
    (ha : EvalExpr ge sp e m le a x) (h : Val.longuofsingle x = some y) :
    ∃ v, EvalExpr ge sp e m le (SelectLong.longuofsingle a) v ∧ Val.lessdef y v :=
  ⟨y, op1 ha h, .lessdef_refl _⟩

/-- `SelectLongproof.eval_singleoflong`. -/
theorem eval_singleoflong (le : Letenv) (a : Expr) (x y : Val)
    (ha : EvalExpr ge sp e m le a x) (h : Val.singleoflong x = some y) :
    ∃ v, EvalExpr ge sp e m le (SelectLong.singleoflong a) v ∧ Val.lessdef y v :=
  ⟨y, op1 ha h, .lessdef_refl _⟩

/-- `SelectLongproof.eval_singleoflongu`. -/
theorem eval_singleoflongu (le : Letenv) (a : Expr) (x y : Val)
    (ha : EvalExpr ge sp e m le a x) (h : Val.singleoflongu x = some y) :
    ∃ v, EvalExpr ge sp e m le (SelectLong.singleoflongu a) v ∧ Val.lessdef y v :=
  ⟨y, op1 ha h, .lessdef_refl _⟩

end SmartConstructors
end SelectLongproof
end LCC.AArch64
