/- Injection of AArch64 scalar operations. Arbitrary pointers may
   change block and offset; they are not interchangeable with integers. -/
import LCC.AArch64.Eval

namespace LCC.AArch64.EvalInject

variable {j : Meminj} {x y x' y' : Val}

/-- A failed source evaluation imposes no obligation on the target. -/
inductive Result (j : Meminj) : Option Val → Option Val → Prop where
  | none {target} : Result j .none target
  | some {v w} (hinj : Val.inject j v w) : Result j (.some v) (.some w)

theorem Result.get {v : Val} {a b : Option Val} (r : Result j a b) (h : a = Option.some v) :
    ∃ w, b = Option.some w ∧ Val.inject j v w := by
  subst a
  cases r with
  | some hinj => exact ⟨_, rfl, hinj⟩

private theorem result_map {α : Type} (a : Option α) (f : α → Val)
    (h : ∀ x, Val.inject j (f x) (f x)) : Result j (a.map f) (a.map f) := by
  cases a with
  | none => exact .none
  | some _ => exact .some (h _)

theorem lift64 (f : Float → Float → Float) (hx : Val.inject j x x') (hy : Val.inject j y y') :
    Val.inject j (FP64.lift f x y) (FP64.lift f x' y') := by
  cases hx <;> cases hy <;> constructor

theorem lift32 (f : Float32' → Float32' → Float32') (hx : Val.inject j x x') (hy : Val.inject j y y') :
    Val.inject j (FP32.lift f x y) (FP32.lift f x' y') := by
  cases hx <;> cases hy <;> constructor

theorem mul_inj (hx : Val.inject j x x') (hy : Val.inject j y y') :
    Val.inject j (Val.mul x y) (Val.mul x' y') := by
  cases hx <;> cases hy <;> constructor

theorem and_inj (hx : Val.inject j x x') (hy : Val.inject j y y') :
    Val.inject j (Val.and x y) (Val.and x' y') := by
  cases hx <;> cases hy <;> constructor

theorem or_inj (hx : Val.inject j x x') (hy : Val.inject j y y') :
    Val.inject j (Val.or x y) (Val.or x' y') := by
  cases hx <;> cases hy <;> constructor

theorem xor_inj (hx : Val.inject j x x') (hy : Val.inject j y y') :
    Val.inject j (Val.xor x y) (Val.xor x' y') := by
  cases hx <;> cases hy <;> constructor

theorem shl_inj (hx : Val.inject j x x') (hy : Val.inject j y y') :
    Val.inject j (Val.shl x y) (Val.shl x' y') := by
  cases hx <;> cases hy <;> first
    | constructor
    | simp only [Val.shl]; split <;> constructor

theorem shr_inj (hx : Val.inject j x x') (hy : Val.inject j y y') :
    Val.inject j (Val.shr x y) (Val.shr x' y') := by
  cases hx <;> cases hy <;> first
    | constructor
    | simp only [Val.shr]; split <;> constructor

theorem shru_inj (hx : Val.inject j x x') (hy : Val.inject j y y') :
    Val.inject j (Val.shru x y) (Val.shru x' y') := by
  cases hx <;> cases hy <;> first
    | constructor
    | simp only [Val.shru]; split <;> constructor

theorem ror_inj (hx : Val.inject j x x') (hy : Val.inject j y y') :
    Val.inject j (Val.ror x y) (Val.ror x' y') := by
  cases hx <;> cases hy <;> constructor

theorem mull_inj (hx : Val.inject j x x') (hy : Val.inject j y y') :
    Val.inject j (Val.mull x y) (Val.mull x' y') := by
  cases hx <;> cases hy <;> constructor

theorem mullhs_inj (hx : Val.inject j x x') (hy : Val.inject j y y') :
    Val.inject j (Val.mullhs x y) (Val.mullhs x' y') := by
  cases hx <;> cases hy <;> constructor

theorem mullhu_inj (hx : Val.inject j x x') (hy : Val.inject j y y') :
    Val.inject j (Val.mullhu x y) (Val.mullhu x' y') := by
  cases hx <;> cases hy <;> constructor

theorem andl_inj (hx : Val.inject j x x') (hy : Val.inject j y y') :
    Val.inject j (Val.andl x y) (Val.andl x' y') := by
  cases hx <;> cases hy <;> constructor

theorem orl_inj (hx : Val.inject j x x') (hy : Val.inject j y y') :
    Val.inject j (Val.orl x y) (Val.orl x' y') := by
  cases hx <;> cases hy <;> constructor

theorem xorl_inj (hx : Val.inject j x x') (hy : Val.inject j y y') :
    Val.inject j (Val.xorl x y) (Val.xorl x' y') := by
  cases hx <;> cases hy <;> constructor

theorem shll_inj (hx : Val.inject j x x') (hy : Val.inject j y y') :
    Val.inject j (Val.shll x y) (Val.shll x' y') := by
  cases hx <;> cases hy <;> first
    | constructor
    | simp only [Val.shll]; split <;> constructor

theorem shrl_inj (hx : Val.inject j x x') (hy : Val.inject j y y') :
    Val.inject j (Val.shrl x y) (Val.shrl x' y') := by
  cases hx <;> cases hy <;> first
    | constructor
    | simp only [Val.shrl]; split <;> constructor

theorem shrlu_inj (hx : Val.inject j x x') (hy : Val.inject j y y') :
    Val.inject j (Val.shrlu x y) (Val.shrlu x' y') := by
  cases hx <;> cases hy <;> first
    | constructor
    | simp only [Val.shrlu]; split <;> constructor

theorem rorl_inj (hx : Val.inject j x x') (hy : Val.inject j y y') :
    Val.inject j (Val.rorl x y) (Val.rorl x' y') := by
  cases hx <;> cases hy <;> constructor

theorem divs_inj (hx : Val.inject j x x') (hy : Val.inject j y y') :
    Result j (Val.divs x y) (Val.divs x' y') := by
  cases hx <;> cases hy <;> first
    | exact .none
    | simp only [Val.divs]; split <;> first | exact .none | exact .some (by constructor)

theorem divu_inj (hx : Val.inject j x x') (hy : Val.inject j y y') :
    Result j (Val.divu x y) (Val.divu x' y') := by
  cases hx <;> cases hy <;> first
    | exact .none
    | simp only [Val.divu]; split <;> first | exact .none | exact .some (by constructor)

theorem divls_inj (hx : Val.inject j x x') (hy : Val.inject j y y') :
    Result j (Val.divls x y) (Val.divls x' y') := by
  cases hx <;> cases hy <;> first
    | exact .none
    | simp only [Val.divls]; split <;> first | exact .none | exact .some (by constructor)

theorem divlu_inj (hx : Val.inject j x x') (hy : Val.inject j y y') :
    Result j (Val.divlu x y) (Val.divlu x' y') := by
  cases hx <;> cases hy <;> first
    | exact .none
    | simp only [Val.divlu]; split <;> first | exact .none | exact .some (by constructor)

theorem shrx_inj (hx : Val.inject j x x') (hy : Val.inject j y y') :
    Result j (Val.shrx x y) (Val.shrx x' y') := by
  cases hx <;> cases hy <;> first
    | exact .none
    | simp only [Val.shrx]; split <;> first | exact .none | exact .some (by constructor)

theorem shrxl_inj (hx : Val.inject j x x') (hy : Val.inject j y y') :
    Result j (Val.shrxl x y) (Val.shrxl x' y') := by
  cases hx <;> cases hy <;> first
    | exact .none
    | simp only [Val.shrxl]; split <;> first | exact .none | exact .some (by constructor)

theorem negint_inj (hx : Val.inject j x x') :
    Val.inject j (Val.negint x) (Val.negint x') := by
  cases hx <;> constructor

theorem notint_inj (hx : Val.inject j x x') :
    Val.inject j (Val.notint x) (Val.notint x') := by
  cases hx <;> constructor

theorem zero_ext_inj (n : Nat) (hx : Val.inject j x x') :
    Val.inject j (Val.zero_ext n x) (Val.zero_ext n x') := by
  cases hx <;> constructor

theorem sign_ext_inj (n : Nat) (hx : Val.inject j x x') :
    Val.inject j (Val.sign_ext n x) (Val.sign_ext n x') := by
  cases hx <;> constructor

theorem negl_inj (hx : Val.inject j x x') :
    Val.inject j (Val.negl x) (Val.negl x') := by
  cases hx <;> constructor

theorem notl_inj (hx : Val.inject j x x') :
    Val.inject j (Val.notl x) (Val.notl x') := by
  cases hx <;> constructor

theorem zero_ext_l_inj (n : Nat) (hx : Val.inject j x x') :
    Val.inject j (Val.zero_ext_l n x) (Val.zero_ext_l n x') := by
  cases hx <;> constructor

theorem sign_ext_l_inj (n : Nat) (hx : Val.inject j x x') :
    Val.inject j (Val.sign_ext_l n x) (Val.sign_ext_l n x') := by
  cases hx <;> constructor

theorem negf_inj (hx : Val.inject j x x') :
    Val.inject j (Val.negf x) (Val.negf x') := by
  cases hx <;> constructor

theorem absf_inj (hx : Val.inject j x x') :
    Val.inject j (Val.absf x) (Val.absf x') := by
  cases hx <;> constructor

theorem negfs_inj (hx : Val.inject j x x') :
    Val.inject j (Val.negfs x) (Val.negfs x') := by
  cases hx <;> constructor

theorem absfs_inj (hx : Val.inject j x x') :
    Val.inject j (Val.absfs x) (Val.absfs x') := by
  cases hx <;> constructor

theorem singleoffloat_inj (hx : Val.inject j x x') :
    Val.inject j (singleoffloat x) (singleoffloat x') := by
  cases hx <;> constructor

theorem floatofsingle_inj (hx : Val.inject j x x') :
    Val.inject j (floatofsingle x) (floatofsingle x') := by
  cases hx <;> constructor

theorem longofint_inj (hx : Val.inject j x x') :
    Val.inject j (Val.longofint x) (Val.longofint x') := by
  cases hx <;> constructor

theorem longofintu_inj (hx : Val.inject j x x') :
    Val.inject j (Val.longofintu x) (Val.longofintu x') := by
  cases hx <;> constructor

theorem intoffloat_inj (hx : Val.inject j x x') :
    Result j (Val.intoffloat x) (Val.intoffloat x') := by
  cases hx <;> simp only [Val.intoffloat] <;> first
    | exact .none
    | exact .some (by constructor)
    | exact result_map _ _ (by intro; constructor)

theorem intuoffloat_inj (hx : Val.inject j x x') :
    Result j (Val.intuoffloat x) (Val.intuoffloat x') := by
  cases hx <;> simp only [Val.intuoffloat] <;> first
    | exact .none
    | exact .some (by constructor)
    | exact result_map _ _ (by intro; constructor)

theorem floatofint_inj (hx : Val.inject j x x') :
    Result j (Val.floatofint x) (Val.floatofint x') := by
  cases hx <;> simp only [Val.floatofint] <;> first
    | exact .none
    | exact .some (by constructor)
    | exact result_map _ _ (by intro; constructor)

theorem floatofintu_inj (hx : Val.inject j x x') :
    Result j (Val.floatofintu x) (Val.floatofintu x') := by
  cases hx <;> simp only [Val.floatofintu] <;> first
    | exact .none
    | exact .some (by constructor)
    | exact result_map _ _ (by intro; constructor)

theorem intofsingle_inj (hx : Val.inject j x x') :
    Result j (Val.intofsingle x) (Val.intofsingle x') := by
  cases hx <;> simp only [Val.intofsingle] <;> first
    | exact .none
    | exact .some (by constructor)
    | exact result_map _ _ (by intro; constructor)

theorem intuofsingle_inj (hx : Val.inject j x x') :
    Result j (Val.intuofsingle x) (Val.intuofsingle x') := by
  cases hx <;> simp only [Val.intuofsingle] <;> first
    | exact .none
    | exact .some (by constructor)
    | exact result_map _ _ (by intro; constructor)

theorem singleofint_inj (hx : Val.inject j x x') :
    Result j (Val.singleofint x) (Val.singleofint x') := by
  cases hx <;> simp only [Val.singleofint] <;> first
    | exact .none
    | exact .some (by constructor)
    | exact result_map _ _ (by intro; constructor)

theorem singleofintu_inj (hx : Val.inject j x x') :
    Result j (Val.singleofintu x) (Val.singleofintu x') := by
  cases hx <;> simp only [Val.singleofintu] <;> first
    | exact .none
    | exact .some (by constructor)
    | exact result_map _ _ (by intro; constructor)

theorem longoffloat_inj (hx : Val.inject j x x') :
    Result j (Val.longoffloat x) (Val.longoffloat x') := by
  cases hx <;> simp only [Val.longoffloat] <;> first
    | exact .none
    | exact .some (by constructor)
    | exact result_map _ _ (by intro; constructor)

theorem longuoffloat_inj (hx : Val.inject j x x') :
    Result j (Val.longuoffloat x) (Val.longuoffloat x') := by
  cases hx <;> simp only [Val.longuoffloat] <;> first
    | exact .none
    | exact .some (by constructor)
    | exact result_map _ _ (by intro; constructor)

theorem floatoflong_inj (hx : Val.inject j x x') :
    Result j (Val.floatoflong x) (Val.floatoflong x') := by
  cases hx <;> simp only [Val.floatoflong] <;> first
    | exact .none
    | exact .some (by constructor)
    | exact result_map _ _ (by intro; constructor)

theorem floatoflongu_inj (hx : Val.inject j x x') :
    Result j (Val.floatoflongu x) (Val.floatoflongu x') := by
  cases hx <;> simp only [Val.floatoflongu] <;> first
    | exact .none
    | exact .some (by constructor)
    | exact result_map _ _ (by intro; constructor)

theorem longofsingle_inj (hx : Val.inject j x x') :
    Result j (Val.longofsingle x) (Val.longofsingle x') := by
  cases hx <;> simp only [Val.longofsingle] <;> first
    | exact .none
    | exact .some (by constructor)
    | exact result_map _ _ (by intro; constructor)

theorem longuofsingle_inj (hx : Val.inject j x x') :
    Result j (Val.longuofsingle x) (Val.longuofsingle x') := by
  cases hx <;> simp only [Val.longuofsingle] <;> first
    | exact .none
    | exact .some (by constructor)
    | exact result_map _ _ (by intro; constructor)

theorem singleoflong_inj (hx : Val.inject j x x') :
    Result j (Val.singleoflong x) (Val.singleoflong x') := by
  cases hx <;> simp only [Val.singleoflong] <;> first
    | exact .none
    | exact .some (by constructor)
    | exact result_map _ _ (by intro; constructor)

theorem singleoflongu_inj (hx : Val.inject j x x') :
    Result j (Val.singleoflongu x) (Val.singleoflongu x') := by
  cases hx <;> simp only [Val.singleoflongu] <;> first
    | exact .none
    | exact .some (by constructor)
    | exact result_map _ _ (by intro; constructor)


theorem shift_inj (s : Shift) (n : Amount32) (hx : Val.inject j x x') :
    Val.inject j (eval_shift s x n) (eval_shift s x' n) := by
  cases s with
  | Slsl => exact shl_inj hx (.inject_int _)
  | Slsr => exact shru_inj hx (.inject_int _)
  | Sasr => exact shr_inj hx (.inject_int _)
  | Sror => exact ror_inj hx (.inject_int _)

theorem shiftl_inj (s : Shift) (n : Amount64) (hx : Val.inject j x x') :
    Val.inject j (eval_shiftl s x n) (eval_shiftl s x' n) := by
  cases s with
  | Slsl => exact shll_inj hx (.inject_int _)
  | Slsr => exact shrlu_inj hx (.inject_int _)
  | Sasr => exact shrl_inj hx (.inject_int _)
  | Sror => exact rorl_inj hx (.inject_int _)

theorem extend_inj (e : Extension) (n : Amount64) (hx : Val.inject j x x') :
    Val.inject j (eval_extend e x n) (eval_extend e x' n) := by
  cases e with
  | Xsgn32 => exact shll_inj (longofint_inj hx) (.inject_int _)
  | Xuns32 => exact shll_inj (longofintu_inj hx) (.inject_int _)

end LCC.AArch64.EvalInject
