/- Memory injection for the complete AArch64 operation evaluator. -/
import LCC.AArch64.EvalInjectCond

namespace LCC.AArch64
open EvalInject
universe u v

variable {j : Meminj} {xs ys : List Val}

private theorem nullary_inj {v w : Val} (args : Val.inject_list j xs ys) (h : Val.inject j v w) :
    Result j (nullary v xs) (nullary w ys) := by
  cases args with
  | inject_list_nil => exact .some h
  | inject_list_cons => exact .none

private theorem unary_inj {f : Val → Option Val} (args : Val.inject_list j xs ys)
    (h : ∀ {x x'}, Val.inject j x x' → Result j (f x) (f x')) :
    Result j (unary f xs) (unary f ys) := by
  cases args with
  | inject_list_nil => exact .none
  | inject_list_cons hx tail =>
    cases tail with
    | inject_list_nil => exact h hx
    | inject_list_cons => exact .none

private theorem binary_inj {f : Val → Val → Option Val} (args : Val.inject_list j xs ys)
    (h : ∀ {x x' y y'}, Val.inject j x x' → Val.inject j y y' → Result j (f x y) (f x' y')) :
    Result j (binary f xs) (binary f ys) := by
  cases args with
  | inject_list_nil => exact .none
  | inject_list_cons hx tail =>
    cases tail with
    | inject_list_nil => exact .none
    | inject_list_cons hy tail =>
      cases tail with
      | inject_list_nil => exact h hx hy
      | inject_list_cons => exact .none

private theorem ternary_inj {f : Val → Val → Val → Option Val} (args : Val.inject_list j xs ys)
    (h : ∀ {x x' y y' z z'}, Val.inject j x x' → Val.inject j y y' → Val.inject j z z' →
      Result j (f x y z) (f x' y' z')) :
    Result j (ternary f xs) (ternary f ys) := by
  cases args with
  | inject_list_nil => exact .none
  | inject_list_cons hx tail =>
    cases tail with
    | inject_list_nil => exact .none
    | inject_list_cons hy tail =>
      cases tail with
      | inject_list_nil => exact .none
      | inject_list_cons hz tail =>
        cases tail with
        | inject_list_nil => exact h hx hy hz
        | inject_list_cons => exact .none

private theorem cond_inj (c : Condition) {m m' : Mem}
    (args : Val.inject_list j xs ys) (mem : PointerCompat j m m') :
    eval_condition c xs m = none ∨ eval_condition c xs m = eval_condition c ys m' := by
  cases h : eval_condition c xs m with
  | none => exact .inl rfl
  | some b => exact .inr (EvalInject.condition args mem h).symm

set_option maxHeartbeats 1600000 in
theorem EvalInject.operation {F V : Type u} {F' V' : Type v}
    {ge : Genv.T F V} {ge' : Genv.T F' V'} {sp sp' : Val}
    {op : Operation} {m m' : Mem} {v : Val}
    (sym : ∀ id ofs, id ∈ globals_operation op →
      Val.inject j (Genv.symbol_address ge id ofs) (Genv.symbol_address ge' id ofs))
    (mem : PointerCompat j m m') (stack : Val.inject j sp sp') (args : Val.inject_list j xs ys)
    (ev : eval_operation ge sp op xs m = some v) :
    ∃ w, eval_operation ge' sp' op ys m' = some w ∧ Val.inject j v w := by
  apply Result.get _ ev
  cases op <;> simp only [eval_operation]
  case Omove => exact unary_inj args (fun hx => .some hx)
  case Ointconst n => exact nullary_inj args (.inject_int n)
  case Olongconst n => exact nullary_inj args (.inject_long n)
  case Ofloatconst n => exact nullary_inj args (.inject_float n)
  case Osingleconst n => exact nullary_inj args (.inject_single n)
  case Oaddrsymbol _ _ => exact nullary_inj args (sym _ _ (.head _))
  case Oaddrstack _ => exact nullary_inj args (Val.offset_ptr_inject _ _ _ _ stack)
  case Oshift s a => exact unary_inj args (fun hx => .some (shift_inj s a hx))
  case Oadd => exact binary_inj args (fun hx hy => .some (Val.add_inject _ _ _ _ _ hx hy))
  case Oaddshift s a =>
    exact binary_inj args (fun hx hy => .some (Val.add_inject _ _ _ _ _ hx (shift_inj s a hy)))
  case Oaddimm n => exact unary_inj args (fun hx => .some (Val.add_inject _ _ _ _ _ hx (.inject_int n)))
  case Oneg => exact unary_inj args (fun hx => .some (negint_inj hx))
  case Onegshift s a => exact unary_inj args (fun hx => .some (negint_inj (shift_inj s a hx)))
  case Osub => exact binary_inj args (fun hx hy => .some (Val.sub_inject _ _ _ _ _ hx hy))
  case Osubshift s a =>
    exact binary_inj args (fun hx hy => .some (Val.sub_inject _ _ _ _ _ hx (shift_inj s a hy)))
  case Omul => exact binary_inj args (fun hx hy => .some (mul_inj hx hy))
  case Omuladd =>
    exact ternary_inj args (fun hx hy hz => .some (Val.add_inject _ _ _ _ _ hx (mul_inj hy hz)))
  case Omulsub =>
    exact ternary_inj args (fun hx hy hz => .some (Val.sub_inject _ _ _ _ _ hx (mul_inj hy hz)))
  case Odiv => exact binary_inj args (fun hx hy => divs_inj hx hy)
  case Odivu => exact binary_inj args (fun hx hy => divu_inj hx hy)
  case Oand => exact binary_inj args (fun hx hy => .some (and_inj hx hy))
  case Oandshift s a => exact binary_inj args (fun hx hy => .some (and_inj hx (shift_inj s a hy)))
  case Oandimm n => exact unary_inj args (fun hx => .some (and_inj hx (.inject_int n)))
  case Oor => exact binary_inj args (fun hx hy => .some (or_inj hx hy))
  case Oorshift s a => exact binary_inj args (fun hx hy => .some (or_inj hx (shift_inj s a hy)))
  case Oorimm n => exact unary_inj args (fun hx => .some (or_inj hx (.inject_int n)))
  case Oxor => exact binary_inj args (fun hx hy => .some (xor_inj hx hy))
  case Oxorshift s a => exact binary_inj args (fun hx hy => .some (xor_inj hx (shift_inj s a hy)))
  case Oxorimm n => exact unary_inj args (fun hx => .some (xor_inj hx (.inject_int n)))
  case Onot => exact unary_inj args (fun hx => .some (notint_inj hx))
  case Onotshift s a => exact unary_inj args (fun hx => .some (notint_inj (shift_inj s a hx)))
  case Obic => exact binary_inj args (fun hx hy => .some (and_inj hx (notint_inj hy)))
  case Obicshift s a =>
    exact binary_inj args (fun hx hy => .some (and_inj hx (notint_inj (shift_inj s a hy))))
  case Oorn => exact binary_inj args (fun hx hy => .some (or_inj hx (notint_inj hy)))
  case Oornshift s a =>
    exact binary_inj args (fun hx hy => .some (or_inj hx (notint_inj (shift_inj s a hy))))
  case Oeqv => exact binary_inj args (fun hx hy => .some (xor_inj hx (notint_inj hy)))
  case Oeqvshift s a =>
    exact binary_inj args (fun hx hy => .some (xor_inj hx (notint_inj (shift_inj s a hy))))
  case Oshl => exact binary_inj args (fun hx hy => .some (shl_inj hx hy))
  case Oshr => exact binary_inj args (fun hx hy => .some (shr_inj hx hy))
  case Oshru => exact binary_inj args (fun hx hy => .some (shru_inj hx hy))
  case Oshrximm n => exact unary_inj args (fun hx => shrx_inj hx (.inject_int n))
  case Ozext s => exact unary_inj args (fun hx => .some (zero_ext_inj s.toNat hx))
  case Osext s => exact unary_inj args (fun hx => .some (sign_ext_inj s.toNat hx))
  case Oshlzext s a =>
    exact unary_inj args (fun hx => .some (shl_inj (zero_ext_inj s.toNat hx) (.inject_int a.val)))
  case Oshlsext s a =>
    exact unary_inj args (fun hx => .some (shl_inj (sign_ext_inj s.toNat hx) (.inject_int a.val)))
  case Ozextshr a s =>
    exact unary_inj args (fun hx => .some (zero_ext_inj s.toNat (shru_inj hx (.inject_int a.val))))
  case Osextshr a s =>
    exact unary_inj args (fun hx => .some (sign_ext_inj s.toNat (shr_inj hx (.inject_int a.val))))
  case Oshiftl s a => exact unary_inj args (fun hx => .some (shiftl_inj s a hx))
  case Oextend x a => exact unary_inj args (fun hx => .some (extend_inj x a hx))
  case Omakelong => exact binary_inj args (fun hx hy => .some (Val.longofwords_inject _ _ _ _ _ hx hy))
  case Olowlong => exact unary_inj args (fun hx => .some (Val.loword_inject _ _ _ hx))
  case Ohighlong => exact unary_inj args (fun hx => .some (Val.hiword_inject _ _ _ hx))
  case Oaddl => exact binary_inj args (fun hx hy => .some (Val.addl_inject _ _ _ _ _ hx hy))
  case Oaddlshift s a =>
    exact binary_inj args (fun hx hy => .some (Val.addl_inject _ _ _ _ _ hx (shiftl_inj s a hy)))
  case Oaddlext x a =>
    exact binary_inj args (fun hx hy => .some (Val.addl_inject _ _ _ _ _ hx (extend_inj x a hy)))
  case Oaddlimm n =>
    exact unary_inj args (fun hx => .some (Val.addl_inject _ _ _ _ _ hx (.inject_long n)))
  case Onegl => exact unary_inj args (fun hx => .some (negl_inj hx))
  case Oneglshift s a => exact unary_inj args (fun hx => .some (negl_inj (shiftl_inj s a hx)))
  case Osubl => exact binary_inj args (fun hx hy => .some (Val.subl_inject _ _ _ _ _ hx hy))
  case Osublshift s a =>
    exact binary_inj args (fun hx hy => .some (Val.subl_inject _ _ _ _ _ hx (shiftl_inj s a hy)))
  case Osublext x a =>
    exact binary_inj args (fun hx hy => .some (Val.subl_inject _ _ _ _ _ hx (extend_inj x a hy)))
  case Omull => exact binary_inj args (fun hx hy => .some (mull_inj hx hy))
  case Omulladd =>
    exact ternary_inj args (fun hx hy hz => .some (Val.addl_inject _ _ _ _ _ hx (mull_inj hy hz)))
  case Omullsub =>
    exact ternary_inj args (fun hx hy hz => .some (Val.subl_inject _ _ _ _ _ hx (mull_inj hy hz)))
  case Omullhs => exact binary_inj args (fun hx hy => .some (mullhs_inj hx hy))
  case Omullhu => exact binary_inj args (fun hx hy => .some (mullhu_inj hx hy))
  case Odivl => exact binary_inj args (fun hx hy => divls_inj hx hy)
  case Odivlu => exact binary_inj args (fun hx hy => divlu_inj hx hy)
  case Oandl => exact binary_inj args (fun hx hy => .some (andl_inj hx hy))
  case Oandlshift s a => exact binary_inj args (fun hx hy => .some (andl_inj hx (shiftl_inj s a hy)))
  case Oandlimm n => exact unary_inj args (fun hx => .some (andl_inj hx (.inject_long n)))
  case Oorl => exact binary_inj args (fun hx hy => .some (orl_inj hx hy))
  case Oorlshift s a => exact binary_inj args (fun hx hy => .some (orl_inj hx (shiftl_inj s a hy)))
  case Oorlimm n => exact unary_inj args (fun hx => .some (orl_inj hx (.inject_long n)))
  case Oxorl => exact binary_inj args (fun hx hy => .some (xorl_inj hx hy))
  case Oxorlshift s a => exact binary_inj args (fun hx hy => .some (xorl_inj hx (shiftl_inj s a hy)))
  case Oxorlimm n => exact unary_inj args (fun hx => .some (xorl_inj hx (.inject_long n)))
  case Onotl => exact unary_inj args (fun hx => .some (notl_inj hx))
  case Onotlshift s a => exact unary_inj args (fun hx => .some (notl_inj (shiftl_inj s a hx)))
  case Obicl => exact binary_inj args (fun hx hy => .some (andl_inj hx (notl_inj hy)))
  case Obiclshift s a =>
    exact binary_inj args (fun hx hy => .some (andl_inj hx (notl_inj (shiftl_inj s a hy))))
  case Oornl => exact binary_inj args (fun hx hy => .some (orl_inj hx (notl_inj hy)))
  case Oornlshift s a =>
    exact binary_inj args (fun hx hy => .some (orl_inj hx (notl_inj (shiftl_inj s a hy))))
  case Oeqvl => exact binary_inj args (fun hx hy => .some (xorl_inj hx (notl_inj hy)))
  case Oeqvlshift s a =>
    exact binary_inj args (fun hx hy => .some (xorl_inj hx (notl_inj (shiftl_inj s a hy))))
  case Oshll => exact binary_inj args (fun hx hy => .some (shll_inj hx hy))
  case Oshrl => exact binary_inj args (fun hx hy => .some (shrl_inj hx hy))
  case Oshrlu => exact binary_inj args (fun hx hy => .some (shrlu_inj hx hy))
  case Oshrlximm n => exact unary_inj args (fun hx => shrxl_inj hx (.inject_int n))
  case Ozextl s => exact unary_inj args (fun hx => .some (zero_ext_l_inj s.toNat hx))
  case Osextl s => exact unary_inj args (fun hx => .some (sign_ext_l_inj s.toNat hx))
  case Oshllzext s a =>
    exact unary_inj args (fun hx => .some (shll_inj (zero_ext_l_inj s.toNat hx) (.inject_int a.val)))
  case Oshllsext s a =>
    exact unary_inj args (fun hx => .some (shll_inj (sign_ext_l_inj s.toNat hx) (.inject_int a.val)))
  case Ozextshrl a s =>
    exact unary_inj args (fun hx => .some (zero_ext_l_inj s.toNat (shrlu_inj hx (.inject_int a.val))))
  case Osextshrl a s =>
    exact unary_inj args (fun hx => .some (sign_ext_l_inj s.toNat (shrl_inj hx (.inject_int a.val))))
  case Onegf => exact unary_inj args (fun hx => .some (negf_inj hx))
  case Oabsf => exact unary_inj args (fun hx => .some (absf_inj hx))
  case Oaddf => exact binary_inj args (fun hx hy => .some (lift64 FP64.add hx hy))
  case Osubf => exact binary_inj args (fun hx hy => .some (lift64 FP64.sub hx hy))
  case Omulf => exact binary_inj args (fun hx hy => .some (lift64 FP64.mul hx hy))
  case Odivf => exact binary_inj args (fun hx hy => .some (lift64 FP64.div hx hy))
  case Onegfs => exact unary_inj args (fun hx => .some (negfs_inj hx))
  case Oabsfs => exact unary_inj args (fun hx => .some (absfs_inj hx))
  case Oaddfs => exact binary_inj args (fun hx hy => .some (lift32 FP32.add hx hy))
  case Osubfs => exact binary_inj args (fun hx hy => .some (lift32 FP32.sub hx hy))
  case Omulfs => exact binary_inj args (fun hx hy => .some (lift32 FP32.mul hx hy))
  case Odivfs => exact binary_inj args (fun hx hy => .some (lift32 FP32.div hx hy))
  case Osingleoffloat => exact unary_inj args (fun hx => .some (singleoffloat_inj hx))
  case Ofloatofsingle => exact unary_inj args (fun hx => .some (floatofsingle_inj hx))
  case Ointoffloat => exact unary_inj args (fun hx => intoffloat_inj hx)
  case Ointuoffloat => exact unary_inj args (fun hx => intuoffloat_inj hx)
  case Ofloatofint => exact unary_inj args (fun hx => floatofint_inj hx)
  case Ofloatofintu => exact unary_inj args (fun hx => floatofintu_inj hx)
  case Ointofsingle => exact unary_inj args (fun hx => intofsingle_inj hx)
  case Ointuofsingle => exact unary_inj args (fun hx => intuofsingle_inj hx)
  case Osingleofint => exact unary_inj args (fun hx => singleofint_inj hx)
  case Osingleofintu => exact unary_inj args (fun hx => singleofintu_inj hx)
  case Olongoffloat => exact unary_inj args (fun hx => longoffloat_inj hx)
  case Olonguoffloat => exact unary_inj args (fun hx => longuoffloat_inj hx)
  case Ofloatoflong => exact unary_inj args (fun hx => floatoflong_inj hx)
  case Ofloatoflongu => exact unary_inj args (fun hx => floatoflongu_inj hx)
  case Olongofsingle => exact unary_inj args (fun hx => longofsingle_inj hx)
  case Olonguofsingle => exact unary_inj args (fun hx => longuofsingle_inj hx)
  case Osingleoflong => exact unary_inj args (fun hx => singleoflong_inj hx)
  case Osingleoflongu => exact unary_inj args (fun hx => singleoflongu_inj hx)
  case Ocmp c =>
    apply Result.some
    rcases cond_inj c args mem with h | h
    · rw [h]
      exact .val_inject_undef _
    · rw [h]
      cases eval_condition c ys m' with
      | none => constructor
      | some b => cases b <;> constructor
  case Osel c ty =>
    cases args with
    | inject_list_nil => exact .none
    | inject_list_cons hx tail =>
      cases tail with
      | inject_list_nil => exact .none
      | inject_list_cons hy tail =>
        exact .some (Val.select_inject _ _ _ _ _ _ _ ty (cond_inj c tail mem) hx hy)

theorem eval_operation_inject {F V : Type u} {F' V' : Type v}
    {ge : Genv.T F V} {ge' : Genv.T F' V'} {sp sp' : Val}
    {op : Operation} {m m' : Mem} {v : Val}
    (sym : ∀ id ofs, Val.inject j (Genv.symbol_address ge id ofs)
      (Genv.symbol_address ge' id ofs))
    (mem : Mem.inject j m m') (stack : Val.inject j sp sp') (args : Val.inject_list j xs ys)
    (ev : eval_operation ge sp op xs m = some v) :
    ∃ w, eval_operation ge' sp' op ys m' = some w ∧ Val.inject j v w :=
  EvalInject.operation (fun id ofs _ => sym id ofs) (.inject mem) stack args ev

end LCC.AArch64
