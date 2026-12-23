/-
  Port of aarch64/ValueAOp.v: value analysis for the AArch64 operators.

  The abstract operators are written like the concrete ones in Eval.lean, by
  arity, so that soundness follows operator by operator from ValueDomain.
-/
import LCC.AArch64.ValueDomain
import LCC.AArch64.Eval

namespace LCC.AArch64
namespace ValueAOp

open ValueDomain

def eval_static_shift (s : Shift) (v : aval) (n : Amount32) : aval :=
  match s with
  | .Slsl => shl v (.I n.val)
  | .Slsr => shru v (.I n.val)
  | .Sasr => shr v (.I n.val)
  | .Sror => ror v (.I n.val)

def eval_static_shiftl (s : Shift) (v : aval) (n : Amount64) : aval :=
  match s with
  | .Slsl => shll v (.I n.val)
  | .Slsr => shrlu v (.I n.val)
  | .Sasr => shrl v (.I n.val)
  | .Sror => rorl v (.I n.val)

def eval_static_extend (x : Extension) (v : aval) (n : Amount64) : aval :=
  shll (match x with | .Xsgn32 => longofint v | .Xuns32 => longofintu v) (.I n.val)

/-- `ValueAOp.eval_static_condition`. -/
def eval_static_condition [CompilerOptions] (cond : Condition) (vl : List aval) : abool :=
  match cond, vl with
  | .Ccomp c, [v₁, v₂] => cmp_bool c v₁ v₂
  | .Ccompu c, [v₁, v₂] => cmpu_bool c v₁ v₂
  | .Ccompimm c n, [v₁] => cmp_bool c v₁ (.I n)
  | .Ccompuimm c n, [v₁] => cmpu_bool c v₁ (.I n)
  | .Ccompshift c s a, [v₁, v₂] => cmp_bool c v₁ (eval_static_shift s v₂ a)
  | .Ccompushift c s a, [v₁, v₂] => cmpu_bool c v₁ (eval_static_shift s v₂ a)
  | .Cmaskzero m, [v₁] => maskzero v₁ m
  | .Cmasknotzero m, [v₁] => cnot (maskzero v₁ m)
  | .Ccompl c, [v₁, v₂] => cmpl_bool c v₁ v₂
  | .Ccomplu c, [v₁, v₂] => cmplu_bool c v₁ v₂
  | .Ccomplimm c n, [v₁] => cmpl_bool c v₁ (.L n)
  | .Ccompluimm c n, [v₁] => cmplu_bool c v₁ (.L n)
  | .Ccomplshift c s a, [v₁, v₂] => cmpl_bool c v₁ (eval_static_shiftl s v₂ a)
  | .Ccomplushift c s a, [v₁, v₂] => cmplu_bool c v₁ (eval_static_shiftl s v₂ a)
  | .Cmasklzero m, [v₁] => cmpl_bool .Ceq (andl v₁ (.L m)) (.L I64.zero)
  | .Cmasklnotzero m, [v₁] => cmpl_bool .Cne (andl v₁ (.L m)) (.L I64.zero)
  | .Ccompf c, [v₁, v₂] => cmpf_bool c v₁ v₂
  | .Cnotcompf c, [v₁, v₂] => cnot (cmpf_bool c v₁ v₂)
  | .Ccompfzero c, [v₁] => cmpf_bool c v₁ (.F Float.zero)
  | .Cnotcompfzero c, [v₁] => cnot (cmpf_bool c v₁ (.F Float.zero))
  | .Ccompfs c, [v₁, v₂] => cmpfs_bool c v₁ v₂
  | .Cnotcompfs c, [v₁, v₂] => cnot (cmpfs_bool c v₁ v₂)
  | .Ccompfszero c, [v₁] => cmpfs_bool c v₁ (.FS Float32'.zero)
  | .Cnotcompfszero c, [v₁] => cnot (cmpfs_bool c v₁ (.FS Float32'.zero))
  | _, _ => .Bnone

/-- `ValueAOp.eval_static_addressing`. -/
def eval_static_addressing (addr : Addressing) (vl : List aval) : aval :=
  match addr, vl with
  | .Aindexed n, [v₁] => addl v₁ (.L n)
  | .Aindexed2, [v₁, v₂] => addl v₁ v₂
  | .Aindexed2shift a, [v₁, v₂] => addl v₁ (shll v₂ (.I a.val))
  | .Aindexed2ext x a, [v₁, v₂] => addl v₁ (eval_static_extend x v₂ a)
  | .Aglobal s ofs, [] => .Ptr (.Gl s ofs)
  | .Ainstack ofs, [] => .Ptr (.Stk ofs)
  | _, _ => .Vbot

/-! Abstract operators of a fixed arity; other argument lists are bottom. -/

def nullary (a : aval) : List aval → aval
  | [] => a
  | _ => .Vbot

def unary (f : aval → aval) : List aval → aval
  | [v] => f v
  | _ => .Vbot

def binary (f : aval → aval → aval) : List aval → aval
  | [v₁, v₂] => f v₁ v₂
  | _ => .Vbot

def ternary (f : aval → aval → aval → aval) : List aval → aval
  | [v₁, v₂, v₃] => f v₁ v₂ v₃
  | _ => .Vbot

/-- `ValueAOp.eval_static_operation`. -/
def eval_static_operation [CompilerOptions] (op : Operation) (vl : List aval) : aval :=
  match op with
  | .Omove => unary id vl
  | .Ointconst n => nullary (.I n) vl
  | .Olongconst n => nullary (.L n) vl
  | .Ofloatconst n => nullary (if propagate_float_constants () then .F n else ntop) vl
  | .Osingleconst n => nullary (if propagate_float_constants () then .FS n else ntop) vl
  | .Oaddrsymbol id ofs => nullary (.Ptr (.Gl id ofs)) vl
  | .Oaddrstack ofs => nullary (.Ptr (.Stk ofs)) vl
  | .Oshift s a => unary (fun v₁ => eval_static_shift s v₁ a) vl
  | .Oadd => binary add vl
  | .Oaddshift s a => binary (fun v₁ v₂ => add v₁ (eval_static_shift s v₂ a)) vl
  | .Oaddimm n => unary (fun v₁ => add v₁ (.I n)) vl
  | .Oneg => unary neg vl
  | .Onegshift s a => unary (fun v₁ => neg (eval_static_shift s v₁ a)) vl
  | .Osub => binary sub vl
  | .Osubshift s a => binary (fun v₁ v₂ => sub v₁ (eval_static_shift s v₂ a)) vl
  | .Omul => binary mul vl
  | .Omuladd => ternary (fun v₁ v₂ v₃ => add v₁ (mul v₂ v₃)) vl
  | .Omulsub => ternary (fun v₁ v₂ v₃ => sub v₁ (mul v₂ v₃)) vl
  | .Odiv => binary divs vl
  | .Odivu => binary divu vl
  | .Oand => binary and vl
  | .Oandshift s a => binary (fun v₁ v₂ => and v₁ (eval_static_shift s v₂ a)) vl
  | .Oandimm n => unary (fun v₁ => and v₁ (.I n)) vl
  | .Oor => binary or vl
  | .Oorshift s a => binary (fun v₁ v₂ => or v₁ (eval_static_shift s v₂ a)) vl
  | .Oorimm n => unary (fun v₁ => or v₁ (.I n)) vl
  | .Oxor => binary xor vl
  | .Oxorshift s a => binary (fun v₁ v₂ => xor v₁ (eval_static_shift s v₂ a)) vl
  | .Oxorimm n => unary (fun v₁ => xor v₁ (.I n)) vl
  | .Onot => unary notint vl
  | .Onotshift s a => unary (fun v₁ => notint (eval_static_shift s v₁ a)) vl
  | .Obic => binary (fun v₁ v₂ => and v₁ (notint v₂)) vl
  | .Obicshift s a => binary (fun v₁ v₂ => and v₁ (notint (eval_static_shift s v₂ a))) vl
  | .Oorn => binary (fun v₁ v₂ => or v₁ (notint v₂)) vl
  | .Oornshift s a => binary (fun v₁ v₂ => or v₁ (notint (eval_static_shift s v₂ a))) vl
  | .Oeqv => binary (fun v₁ v₂ => xor v₁ (notint v₂)) vl
  | .Oeqvshift s a => binary (fun v₁ v₂ => xor v₁ (notint (eval_static_shift s v₂ a))) vl
  | .Oshl => binary shl vl
  | .Oshr => binary shr vl
  | .Oshru => binary shru vl
  | .Oshrximm n => unary (fun v₁ => shrx v₁ (.I n)) vl
  | .Ozext s => unary (fun v₁ => zero_ext s.toNat v₁) vl
  | .Osext s => unary (fun v₁ => sign_ext s.toNat v₁) vl
  | .Oshlzext s a => unary (fun v₁ => shl (zero_ext s.toNat v₁) (.I a.val)) vl
  | .Oshlsext s a => unary (fun v₁ => shl (sign_ext s.toNat v₁) (.I a.val)) vl
  | .Ozextshr a s => unary (fun v₁ => zero_ext s.toNat (shru v₁ (.I a.val))) vl
  | .Osextshr a s => unary (fun v₁ => sign_ext s.toNat (shr v₁ (.I a.val))) vl
  | .Oshiftl s a => unary (fun v₁ => eval_static_shiftl s v₁ a) vl
  | .Oextend x a => unary (fun v₁ => eval_static_extend x v₁ a) vl
  | .Omakelong => binary longofwords vl
  | .Olowlong => unary loword vl
  | .Ohighlong => unary hiword vl
  | .Oaddl => binary addl vl
  | .Oaddlshift s a => binary (fun v₁ v₂ => addl v₁ (eval_static_shiftl s v₂ a)) vl
  | .Oaddlext x a => binary (fun v₁ v₂ => addl v₁ (eval_static_extend x v₂ a)) vl
  | .Oaddlimm n => unary (fun v₁ => addl v₁ (.L n)) vl
  | .Onegl => unary negl vl
  | .Oneglshift s a => unary (fun v₁ => negl (eval_static_shiftl s v₁ a)) vl
  | .Osubl => binary subl vl
  | .Osublshift s a => binary (fun v₁ v₂ => subl v₁ (eval_static_shiftl s v₂ a)) vl
  | .Osublext x a => binary (fun v₁ v₂ => subl v₁ (eval_static_extend x v₂ a)) vl
  | .Omull => binary mull vl
  | .Omulladd => ternary (fun v₁ v₂ v₃ => addl v₁ (mull v₂ v₃)) vl
  | .Omullsub => ternary (fun v₁ v₂ v₃ => subl v₁ (mull v₂ v₃)) vl
  | .Omullhs => binary mullhs vl
  | .Omullhu => binary mullhu vl
  | .Odivl => binary divls vl
  | .Odivlu => binary divlu vl
  | .Oandl => binary andl vl
  | .Oandlshift s a => binary (fun v₁ v₂ => andl v₁ (eval_static_shiftl s v₂ a)) vl
  | .Oandlimm n => unary (fun v₁ => andl v₁ (.L n)) vl
  | .Oorl => binary orl vl
  | .Oorlshift s a => binary (fun v₁ v₂ => orl v₁ (eval_static_shiftl s v₂ a)) vl
  | .Oorlimm n => unary (fun v₁ => orl v₁ (.L n)) vl
  | .Oxorl => binary xorl vl
  | .Oxorlshift s a => binary (fun v₁ v₂ => xorl v₁ (eval_static_shiftl s v₂ a)) vl
  | .Oxorlimm n => unary (fun v₁ => xorl v₁ (.L n)) vl
  | .Onotl => unary notl vl
  | .Onotlshift s a => unary (fun v₁ => notl (eval_static_shiftl s v₁ a)) vl
  | .Obicl => binary (fun v₁ v₂ => andl v₁ (notl v₂)) vl
  | .Obiclshift s a => binary (fun v₁ v₂ => andl v₁ (notl (eval_static_shiftl s v₂ a))) vl
  | .Oornl => binary (fun v₁ v₂ => orl v₁ (notl v₂)) vl
  | .Oornlshift s a => binary (fun v₁ v₂ => orl v₁ (notl (eval_static_shiftl s v₂ a))) vl
  | .Oeqvl => binary (fun v₁ v₂ => xorl v₁ (notl v₂)) vl
  | .Oeqvlshift s a => binary (fun v₁ v₂ => xorl v₁ (notl (eval_static_shiftl s v₂ a))) vl
  | .Oshll => binary shll vl
  | .Oshrl => binary shrl vl
  | .Oshrlu => binary shrlu vl
  | .Oshrlximm n => unary (fun v₁ => shrxl v₁ (.I n)) vl
  | .Ozextl s => unary (fun v₁ => zero_ext_l s.toNat v₁) vl
  | .Osextl s => unary (fun v₁ => sign_ext_l s.toNat v₁) vl
  | .Oshllzext s a => unary (fun v₁ => shll (zero_ext_l s.toNat v₁) (.I a.val)) vl
  | .Oshllsext s a => unary (fun v₁ => shll (sign_ext_l s.toNat v₁) (.I a.val)) vl
  | .Ozextshrl a s => unary (fun v₁ => zero_ext_l s.toNat (shrlu v₁ (.I a.val))) vl
  | .Osextshrl a s => unary (fun v₁ => sign_ext_l s.toNat (shrl v₁ (.I a.val))) vl
  | .Onegf => unary negf vl
  | .Oabsf => unary absf vl
  | .Oaddf => binary addf vl
  | .Osubf => binary subf vl
  | .Omulf => binary mulf vl
  | .Odivf => binary divf vl
  | .Onegfs => unary negfs vl
  | .Oabsfs => unary absfs vl
  | .Oaddfs => binary addfs vl
  | .Osubfs => binary subfs vl
  | .Omulfs => binary mulfs vl
  | .Odivfs => binary divfs vl
  | .Osingleoffloat => unary ValueDomain.singleoffloat vl
  | .Ofloatofsingle => unary ValueDomain.floatofsingle vl
  | .Ointoffloat => unary intoffloat vl
  | .Ointuoffloat => unary intuoffloat vl
  | .Ofloatofint => unary floatofint vl
  | .Ofloatofintu => unary floatofintu vl
  | .Ointofsingle => unary intofsingle vl
  | .Ointuofsingle => unary intuofsingle vl
  | .Osingleofint => unary singleofint vl
  | .Osingleofintu => unary singleofintu vl
  | .Olongoffloat => unary longoffloat vl
  | .Olonguoffloat => unary longuoffloat vl
  | .Ofloatoflong => unary floatoflong vl
  | .Ofloatoflongu => unary floatoflongu vl
  | .Olongofsingle => unary longofsingle vl
  | .Olonguofsingle => unary longuofsingle vl
  | .Osingleoflong => unary singleoflong vl
  | .Osingleoflongu => unary singleoflongu vl
  | .Ocmp c => of_optbool (eval_static_condition c vl)
  | .Osel c ty =>
    match vl with
    | v₁ :: v₂ :: vl => select (eval_static_condition c vl) v₁ v₂ ty
    | _ => .Vbot

section Soundness

variable {bc : block_classification} {ge : RTL.genv} {sp : Block}

theorem eval_static_shift_sound {v : Val} {av : aval} (s : Shift) (n : Amount32)
    (h : vmatch bc v av) : vmatch bc (eval_shift s v n) (eval_static_shift s av n) := by
  cases s
  · exact shl_sound h (.vmatch_i _)
  · exact shru_sound h (.vmatch_i _)
  · exact shr_sound h (.vmatch_i _)
  · exact ror_sound h (.vmatch_i _)

theorem eval_static_shiftl_sound {v : Val} {av : aval} (s : Shift) (n : Amount64)
    (h : vmatch bc v av) : vmatch bc (eval_shiftl s v n) (eval_static_shiftl s av n) := by
  cases s
  · exact shll_sound h (.vmatch_i _)
  · exact shrlu_sound h (.vmatch_i _)
  · exact shrl_sound h (.vmatch_i _)
  · exact rorl_sound h (.vmatch_i _)

theorem eval_static_extend_sound {v : Val} {av : aval} (x : Extension) (n : Amount64)
    (h : vmatch bc v av) : vmatch bc (eval_extend x v n) (eval_static_extend x av n) := by
  cases x
  · exact shll_sound (longofint_sound h) (.vmatch_i _)
  · exact shll_sound (longofintu_sound h) (.vmatch_i _)

/-- Hint database `va`, one step. -/
local macro "va" : tactic => `(tactic| with_reducible first
  | assumption
  | exact .vmatch_i _ | exact .vmatch_l _ | exact .vmatch_f _ | exact .vmatch_s _
  | apply eval_static_shift_sound | apply eval_static_shiftl_sound
  | apply eval_static_extend_sound
  | apply add_sound | apply sub_sound | apply mul_sound | apply neg_sound
  | apply and_sound | apply or_sound | apply xor_sound | apply notint_sound
  | apply shl_sound | apply shr_sound | apply shru_sound | apply ror_sound
  | apply zero_ext_sound | apply sign_ext_sound
  | apply addl_sound | apply subl_sound | apply mull_sound | apply negl_sound
  | apply andl_sound | apply orl_sound | apply xorl_sound | apply notl_sound
  | apply shll_sound | apply shrl_sound | apply shrlu_sound | apply rorl_sound
  | apply zero_ext_l_sound | apply sign_ext_l_sound
  | apply mullhs_sound | apply mullhu_sound
  | apply longofint_sound | apply longofintu_sound
  | apply longofwords_sound | apply loword_sound | apply hiword_sound
  | apply negf_sound | apply absf_sound | apply addf_sound | apply subf_sound
  | apply mulf_sound | apply divf_sound | apply negfs_sound | apply absfs_sound
  | apply addfs_sound | apply subfs_sound | apply mulfs_sound | apply divfs_sound
  | apply ValueDomain.singleoffloat_sound | apply ValueDomain.floatofsingle_sound)

private theorem maskzero_eq (v : Val) (n : Int32) :
    Val.cmp_bool .Ceq (Val.and v (.Vint n)) (.Vint I32.zero) = Val.maskzero_bool v n := by
  cases v <;> rfl

private theorem masknotzero_eq (v : Val) (n : Int32) :
    Val.cmp_bool .Cne (Val.and v (.Vint n)) (.Vint I32.zero) =
      (Val.maskzero_bool v n).map (!·) := by
  cases v <;> rfl

/-- `ValueAOp.eval_static_condition_sound`. -/
theorem eval_static_condition_sound [CompilerOptions] (bc : block_classification)
    (cond : Condition) (vargs : List Val) (m : Mem) (aargs : List aval) (VM : ListForall2 (vmatch bc) vargs aargs) :
    cmatch (eval_condition cond vargs m) (eval_static_condition cond aargs) := by
  rcases VM with _ | ⟨h₁, _ | ⟨h₂, _ | ⟨h₃, _⟩⟩⟩
  · cases cond <;> exact .cmatch_none
  · cases cond
    case Cmaskzero n => simpa only [eval_condition, eval_static_condition, maskzero_eq] using maskzero_sound n h₁
    case Cmasknotzero n => simpa only [eval_condition, eval_static_condition, masknotzero_eq] using cnot_sound (maskzero_sound n h₁)
    all_goals first
      | exact .cmatch_none
      | exact cmp_bool_sound _ h₁ (.vmatch_i _)
      | exact cmpu_bool_sound _ _ h₁ (.vmatch_i _)
      | exact cmpl_bool_sound _ h₁ (.vmatch_l _)
      | exact cmplu_bool_sound _ _ h₁ (.vmatch_l _)
      | exact cmpl_bool_sound _ (andl_sound h₁ (.vmatch_l _)) (.vmatch_l _)
      | exact cmpf_bool_sound _ h₁ (.vmatch_f _)
      | exact cnot_sound (cmpf_bool_sound _ h₁ (.vmatch_f _))
      | exact cmpfs_bool_sound _ h₁ (.vmatch_s _)
      | exact cnot_sound (cmpfs_bool_sound _ h₁ (.vmatch_s _))
  · cases cond
    all_goals first
      | exact .cmatch_none
      | exact cmp_bool_sound _ h₁ h₂
      | exact cmpu_bool_sound _ _ h₁ h₂
      | exact cmpl_bool_sound _ h₁ h₂
      | exact cmplu_bool_sound _ _ h₁ h₂
      | exact cmp_bool_sound _ h₁ (eval_static_shift_sound _ _ h₂)
      | exact cmpu_bool_sound _ _ h₁ (eval_static_shift_sound _ _ h₂)
      | exact cmpl_bool_sound _ h₁ (eval_static_shiftl_sound _ _ h₂)
      | exact cmplu_bool_sound _ _ h₁ (eval_static_shiftl_sound _ _ h₂)
      | exact cmpf_bool_sound _ h₁ h₂
      | exact cnot_sound (cmpf_bool_sound _ h₁ h₂)
      | exact cmpfs_bool_sound _ h₁ h₂
      | exact cnot_sound (cmpfs_bool_sound _ h₁ h₂)
  · cases cond <;> exact .cmatch_none

/-- `ValueAOp.symbol_address_sound`. -/
theorem symbol_address_sound (bc : block_classification) (ge : RTL.genv)
    (GENV : genv_match bc ge) (id : Ident) (ofs : Ptrofs) :
    vmatch bc (Genv.symbol_address ge id ofs) (.Ptr (.Gl id ofs)) :=
  ValueDomain.symbol_address_sound GENV

/-- `ValueAOp.symbol_address_sound_2`. -/
theorem symbol_address_sound_2 (bc : block_classification) (ge : RTL.genv)
    (GENV : genv_match bc ge) (id : Ident) (ofs : Ptrofs) :
    vmatch bc (Genv.symbol_address ge id ofs) (.Ifptr (.Gl id ofs)) := by
  unfold Genv.symbol_address
  cases hs : Genv.find_symbol ge id with
  | none => exact .vmatch_ifptr_undef _
  | some b => exact .vmatch_ifptr_p b ofs (.Gl id ofs) (.pmatch_gl id ((GENV.1 id b).1 hs))

private theorem stack_address_sound (STACK : bc sp = .BCstack) (ofs : Ptrofs) :
    vmatch bc (Val.offset_ptr (.Vptr sp POfs.zero) ofs) (.Ptr (.Stk ofs)) := by
  have h : POfs.add POfs.zero ofs = ofs := by rw [POfs.add_commut, POfs.add_zero]
  simp only [Val.offset_ptr, h]
  exact .vmatch_ptr sp ofs (.Stk ofs) (.pmatch_stk STACK)

/-- `ValueAOp.eval_static_addressing_sound`. -/
theorem eval_static_addressing_sound (bc : block_classification) (ge : RTL.genv)
    (GENV : genv_match bc ge) (sp : Block) (STACK : bc sp = .BCstack)
    (addr : Addressing) (vargs : List Val) (vres : Val) (aargs : List aval)
    (HEVAL : eval_addressing ge (.Vptr sp POfs.zero) addr vargs = some vres)
    (VM : ListForall2 (vmatch bc) vargs aargs) :
    vmatch bc vres (eval_static_addressing addr aargs) := by
  rcases VM with _ | ⟨h₁, _ | ⟨h₂, _ | ⟨h₃, _⟩⟩⟩ <;> cases addr <;>
    simp only [eval_addressing, Option.some.injEq, reduceCtorEq] at HEVAL <;> subst vres
  · exact symbol_address_sound bc ge GENV _ _
  · exact stack_address_sound STACK _
  · exact addl_sound h₁ (.vmatch_l _)
  · exact addl_sound h₁ h₂
  · exact addl_sound h₁ (shll_sound h₂ (.vmatch_i _))
  · exact addl_sound h₁ (eval_static_extend_sound _ _ h₂)

private theorem nullary_sound {v vres : Val} {a : aval} {vl : List Val} {al : List aval}
    (h : vmatch bc v a) (VM : ListForall2 (vmatch bc) vl al)
    (e : AArch64.nullary v vl = some vres) : vmatch bc vres (nullary a al) := by
  cases VM <;> cases e
  exact h

private theorem unary_sound {f : Val → Option Val} {g : aval → aval} {vres : Val}
    {vl : List Val} {al : List aval}
    (h : ∀ {v a}, vmatch bc v a → f v = some vres → vmatch bc vres (g a))
    (VM : ListForall2 (vmatch bc) vl al) (e : AArch64.unary f vl = some vres) :
    vmatch bc vres (unary g al) := by
  rcases VM with _ | ⟨h₁, _ | _⟩ <;> first | exact h h₁ e | cases e

private theorem binary_sound {f : Val → Val → Option Val} {g : aval → aval → aval} {vres : Val}
    {vl : List Val} {al : List aval}
    (h : ∀ {v w a b}, vmatch bc v a → vmatch bc w b → f v w = some vres → vmatch bc vres (g a b))
    (VM : ListForall2 (vmatch bc) vl al) (e : AArch64.binary f vl = some vres) :
    vmatch bc vres (binary g al) := by
  rcases VM with _ | ⟨h₁, _ | ⟨h₂, _ | _⟩⟩ <;> first | exact h h₁ h₂ e | cases e

private theorem ternary_sound {f : Val → Val → Val → Option Val}
    {g : aval → aval → aval → aval} {vres : Val} {vl : List Val} {al : List aval}
    (h : ∀ {u v w a b c}, vmatch bc u a → vmatch bc v b → vmatch bc w c → f u v w = some vres →
      vmatch bc vres (g a b c))
    (VM : ListForall2 (vmatch bc) vl al) (e : AArch64.ternary f vl = some vres) :
    vmatch bc vres (ternary g al) := by
  rcases VM with _ | ⟨h₁, _ | ⟨h₂, _ | ⟨h₃, _ | _⟩⟩⟩ <;> first | exact h h₁ h₂ h₃ e | cases e

/-- `ValueAOp.eval_static_operation_sound`. -/
theorem eval_static_operation_sound [CompilerOptions] (bc : block_classification)
    (ge : RTL.genv) (GENV : genv_match bc ge) (sp : Block) (STACK : bc sp = .BCstack)
    (op : Operation) (vargs : List Val) (m : Mem) (vres : Val)
    (aargs : List aval)
    (HEVAL : eval_operation ge (.Vptr sp POfs.zero) op vargs m = some vres)
    (VM : ListForall2 (vmatch bc) vargs aargs) :
    vmatch bc vres (eval_static_operation op aargs) := by
  cases op
  case Ocmp c =>
    cases HEVAL
    exact of_optbool_sound (eval_static_condition_sound bc c vargs m aargs VM)
  case Osel c ty =>
    rcases VM with _ | ⟨h₁, _ | ⟨h₂, h⟩⟩ <;> cases HEVAL
    exact select_sound ty (eval_static_condition_sound bc c _ m _ h) h₁ h₂
  case Oaddrsymbol => exact nullary_sound (symbol_address_sound bc ge GENV _ _) VM HEVAL
  case Oaddrstack => exact nullary_sound (stack_address_sound STACK _) VM HEVAL
  case Ofloatconst | Osingleconst => exact nullary_sound (by split <;> constructor) VM HEVAL
  case Omove => exact unary_sound (fun h e => by cases e; exact h) VM HEVAL
  case Oneg => exact unary_sound (fun h e => by cases e; exact neg_sound h) VM HEVAL
  case Onegshift =>
    exact unary_sound (fun h e => by cases e; exact neg_sound (eval_static_shift_sound _ _ h)) VM HEVAL
  -- The operators that can fail.
  case Odiv => exact binary_sound (fun h₁ h₂ => divs_sound h₁ h₂) VM HEVAL
  case Odivu => exact binary_sound (fun h₁ h₂ => divu_sound h₁ h₂) VM HEVAL
  case Odivl => exact binary_sound (fun h₁ h₂ => divls_sound h₁ h₂) VM HEVAL
  case Odivlu => exact binary_sound (fun h₁ h₂ => divlu_sound h₁ h₂) VM HEVAL
  case Oshrximm => exact unary_sound (fun h => shrx_sound h (.vmatch_i _)) VM HEVAL
  case Oshrlximm => exact unary_sound (fun h => shrxl_sound h (.vmatch_i _)) VM HEVAL
  case Ointoffloat => exact unary_sound (fun h => intoffloat_sound h) VM HEVAL
  case Ointuoffloat => exact unary_sound (fun h => intuoffloat_sound h) VM HEVAL
  case Ofloatofint => exact unary_sound (fun h => floatofint_sound h) VM HEVAL
  case Ofloatofintu => exact unary_sound (fun h => floatofintu_sound h) VM HEVAL
  case Ointofsingle => exact unary_sound (fun h => intofsingle_sound h) VM HEVAL
  case Ointuofsingle => exact unary_sound (fun h => intuofsingle_sound h) VM HEVAL
  case Osingleofint => exact unary_sound (fun h => singleofint_sound h) VM HEVAL
  case Osingleofintu => exact unary_sound (fun h => singleofintu_sound h) VM HEVAL
  case Olongoffloat => exact unary_sound (fun h => longoffloat_sound h) VM HEVAL
  case Olonguoffloat => exact unary_sound (fun h => longuoffloat_sound h) VM HEVAL
  case Ofloatoflong => exact unary_sound (fun h => floatoflong_sound h) VM HEVAL
  case Ofloatoflongu => exact unary_sound (fun h => floatoflongu_sound h) VM HEVAL
  case Olongofsingle => exact unary_sound (fun h => longofsingle_sound h) VM HEVAL
  case Olonguofsingle => exact unary_sound (fun h => longuofsingle_sound h) VM HEVAL
  case Osingleoflong => exact unary_sound (fun h => singleoflong_sound h) VM HEVAL
  case Osingleoflongu => exact unary_sound (fun h => singleoflongu_sound h) VM HEVAL
  all_goals
    dsimp only [eval_operation, eval_static_operation] at HEVAL ⊢
    first
    | with_reducible refine nullary_sound ?_ VM HEVAL
    | with_reducible refine unary_sound (fun h e => ?_) VM HEVAL
      injection e with e
      subst e
    | with_reducible refine binary_sound (fun h₁ h₂ e => ?_) VM HEVAL
      injection e with e
      subst e
    | with_reducible refine ternary_sound (fun h₁ h₂ h₃ e => ?_) VM HEVAL
      injection e with e
      subst e
    repeat va

end Soundness

end ValueAOp
end LCC.AArch64
