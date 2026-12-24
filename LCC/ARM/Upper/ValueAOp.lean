/-
  LCC — Lean C Compiler
  Port of CompCert `arm/ValueAOp.v`: value analysis for ARM operators.
-/
import LCC.ARM.Upper.ValueDomain
import LCC.ARM.Upper.Op

namespace LCC.ARM.Upper

variable [Conf]
set_option linter.unusedSectionVars false

namespace ValueAOp

open ValueDomain

/-- `ValueAOp.eval_static_shift`. -/
def eval_static_shift (s : Shift) (v : aval) : aval :=
  match s with
  | .Slsl x => shl v (.I x.s_amount)
  | .Slsr x => shru v (.I x.s_amount)
  | .Sasr x => shr v (.I x.s_amount)
  | .Sror x => ror v (.I x.s_amount)

/-- `ValueAOp.eval_static_condition`. -/
def eval_static_condition [CompilerOptions] : Condition → List aval → abool
  | .Ccomp c, [v₁, v₂] => cmp_bool c v₁ v₂
  | .Ccompu c, [v₁, v₂] => cmpu_bool c v₁ v₂
  | .Ccompshift c s, [v₁, v₂] => cmp_bool c v₁ (eval_static_shift s v₂)
  | .Ccompushift c s, [v₁, v₂] => cmpu_bool c v₁ (eval_static_shift s v₂)
  | .Ccompimm c n, [v₁] => cmp_bool c v₁ (.I n)
  | .Ccompuimm c n, [v₁] => cmpu_bool c v₁ (.I n)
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
def eval_static_addressing : Addressing → List aval → aval
  | .Aindexed n, [v₁] => add v₁ (.I n)
  | .Aindexed2, [v₁, v₂] => add v₁ v₂
  | .Aindexed2shift s, [v₁, v₂] => add v₁ (eval_static_shift s v₂)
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

/-- `ValueAOp.eval_static_operation`. -/
def eval_static_operation [CompilerOptions] (op : Operation) (vl : List aval) : aval :=
  match op with
  | .Omove => unary id vl
  | .Ointconst n => nullary (.I n) vl
  | .Ofloatconst n => nullary (if propagate_float_constants () then .F n else ntop) vl
  | .Osingleconst n => nullary (if propagate_float_constants () then .FS n else ntop) vl
  | .Oaddrsymbol id ofs => nullary (.Ptr (.Gl id ofs)) vl
  | .Oaddrstack ofs => nullary (.Ptr (.Stk ofs)) vl
  | .Ocast8signed => unary (sign_ext 8) vl
  | .Ocast16signed => unary (sign_ext 16) vl
  | .Oadd => binary add vl
  | .Oaddshift s => binary (fun v₁ v₂ => add v₁ (eval_static_shift s v₂)) vl
  | .Oaddimm n => unary (fun v₁ => add v₁ (.I n)) vl
  | .Osub => binary sub vl
  | .Osubshift s => binary (fun v₁ v₂ => sub v₁ (eval_static_shift s v₂)) vl
  | .Orsubshift s => binary (fun v₁ v₂ => sub (eval_static_shift s v₂) v₁) vl
  | .Orsubimm n => unary (fun v₁ => sub (.I n) v₁) vl
  | .Omul => binary mul vl
  | .Omla =>
    match vl with
    | [v₁, v₂, v₃] => add (mul v₁ v₂) v₃
    | _ => .Vbot
  | .Omulhs => binary mulhs vl
  | .Omulhu => binary mulhu vl
  | .Odiv => binary divs vl
  | .Odivu => binary divu vl
  | .Oand => binary and vl
  | .Oandshift s => binary (fun v₁ v₂ => and v₁ (eval_static_shift s v₂)) vl
  | .Oandimm n => unary (fun v₁ => and v₁ (.I n)) vl
  | .Oor => binary or vl
  | .Oorshift s => binary (fun v₁ v₂ => or v₁ (eval_static_shift s v₂)) vl
  | .Oorimm n => unary (fun v₁ => or v₁ (.I n)) vl
  | .Oxor => binary xor vl
  | .Oxorshift s => binary (fun v₁ v₂ => xor v₁ (eval_static_shift s v₂)) vl
  | .Oxorimm n => unary (fun v₁ => xor v₁ (.I n)) vl
  | .Obic => binary (fun v₁ v₂ => and v₁ (notint v₂)) vl
  | .Obicshift s => binary (fun v₁ v₂ => and v₁ (notint (eval_static_shift s v₂))) vl
  | .Onot => unary notint vl
  | .Onotshift s => unary (fun v₁ => notint (eval_static_shift s v₁)) vl
  | .Oshl => binary shl vl
  | .Oshr => binary shr vl
  | .Oshru => binary shru vl
  | .Oshift s => unary (eval_static_shift s) vl
  | .Oshrximm n => unary (fun v₁ => shrx v₁ (.I n)) vl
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
  | .Osingleoffloat => unary singleoffloat vl
  | .Ofloatofsingle => unary floatofsingle vl
  | .Ointoffloat => unary intoffloat vl
  | .Ointuoffloat => unary intuoffloat vl
  | .Ofloatofint => unary floatofint vl
  | .Ofloatofintu => unary floatofintu vl
  | .Ointofsingle => unary intofsingle vl
  | .Ointuofsingle => unary intuofsingle vl
  | .Osingleofint => unary singleofint vl
  | .Osingleofintu => unary singleofintu vl
  | .Omakelong => binary longofwords vl
  | .Olowlong => unary loword vl
  | .Ohighlong => unary hiword vl
  | .Ocmp c => of_optbool (eval_static_condition c vl)
  | .Osel c ty =>
    match vl with
    | v₁ :: v₂ :: vl => select (eval_static_condition c vl) v₁ v₂ ty
    | _ => .Vbot

section Soundness

variable {bc : block_classification} {ge : RTL.genv} {sp : Block}

/-- `ValueAOp.eval_static_shift_sound`. -/
theorem eval_static_shift_sound {v : Val} {av : aval} (s : Shift)
    (h : vmatch bc v av) : vmatch bc (eval_shift s v) (eval_static_shift s av) := by
  cases s
  · exact shl_sound h (.vmatch_i _)
  · exact shru_sound h (.vmatch_i _)
  · exact shr_sound h (.vmatch_i _)
  · exact ror_sound h (.vmatch_i _)

/-- `ValueAOp.eval_static_condition_sound`. -/
theorem eval_static_condition_sound [CompilerOptions] (bc : block_classification)
    (cond : Condition) (vargs : List Val) (m : Mem) (aargs : List aval) (VM : ListForall2 (vmatch bc) vargs aargs) :
    cmatch (eval_condition cond vargs m) (eval_static_condition cond aargs) := by
  rcases VM with _ | ⟨h₁, _ | ⟨h₂, _ | ⟨h₃, _⟩⟩⟩
  · cases cond <;> exact .cmatch_none
  · cases cond
    all_goals first
      | exact .cmatch_none
      | exact cmp_bool_sound _ h₁ (.vmatch_i _)
      | exact cmpu_bool_sound _ _ h₁ (.vmatch_i _)
      | exact cmpf_bool_sound _ h₁ (.vmatch_f _)
      | exact cnot_sound (cmpf_bool_sound _ h₁ (.vmatch_f _))
      | exact cmpfs_bool_sound _ h₁ (.vmatch_s _)
      | exact cnot_sound (cmpfs_bool_sound _ h₁ (.vmatch_s _))
  · cases cond
    all_goals first
      | exact .cmatch_none
      | exact cmp_bool_sound _ h₁ h₂
      | exact cmpu_bool_sound _ _ h₁ h₂
      | exact cmp_bool_sound _ h₁ (eval_static_shift_sound _ h₂)
      | exact cmpu_bool_sound _ _ h₁ (eval_static_shift_sound _ h₂)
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
    (_GENV : genv_match bc ge) (sp : Block) (STACK : bc sp = .BCstack)
    (addr : Addressing) (vargs : List Val) (vres : Val) (aargs : List aval)
    (HEVAL : eval_addressing ge (.Vptr sp POfs.zero) addr vargs = some vres)
    (VM : ListForall2 (vmatch bc) vargs aargs) :
    vmatch bc vres (eval_static_addressing addr aargs) := by
  rcases VM with _ | ⟨h₁, _ | ⟨h₂, _ | ⟨h₃, _⟩⟩⟩ <;> cases addr <;>
    simp only [eval_addressing, ARM.eval_addressing, Option.some.injEq, reduceCtorEq] at HEVAL <;> subst vres
  · exact stack_address_sound STACK _
  · exact add_sound h₁ (.vmatch_i _)
  · exact add_sound h₁ h₂
  · exact add_sound h₁ (eval_static_shift_sound _ h₂)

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
  all_goals rcases VM with _ | ⟨h₁, _ | ⟨h₂, _ | ⟨h₃, _ | _⟩⟩⟩
  all_goals try (cases HEVAL; done)
  case Oaddrsymbol => cases HEVAL; exact symbol_address_sound bc ge GENV _ _
  case Oaddrstack => cases HEVAL; exact stack_address_sound STACK _
  case Ointconst => cases HEVAL; exact .vmatch_i _
  case Ofloatconst | Osingleconst =>
    cases HEVAL
    simp only [eval_static_operation, nullary]
    split <;> constructor
  -- The operators that can fail.
  case Odiv => exact divs_sound h₁ h₂ HEVAL
  case Odivu => exact divu_sound h₁ h₂ HEVAL
  case Oshrximm => exact shrx_sound h₁ (.vmatch_i _) HEVAL
  case Ointoffloat => exact intoffloat_sound h₁ HEVAL
  case Ointuoffloat => exact intuoffloat_sound h₁ HEVAL
  case Ofloatofint => exact floatofint_sound h₁ HEVAL
  case Ofloatofintu => exact floatofintu_sound h₁ HEVAL
  case Ointofsingle => exact intofsingle_sound h₁ HEVAL
  case Ointuofsingle => exact intuofsingle_sound h₁ HEVAL
  case Osingleofint => exact singleofint_sound h₁ HEVAL
  case Osingleofintu => exact singleofintu_sound h₁ HEVAL
  all_goals injection HEVAL with HEVAL; subst HEVAL
  case Omove => exact h₁
  case Ocast8signed => exact sign_ext_sound 8 h₁
  case Ocast16signed => exact sign_ext_sound 16 h₁
  case Oadd => exact add_sound h₁ h₂
  case Oaddshift => exact add_sound h₁ (eval_static_shift_sound _ h₂)
  case Oaddimm => exact add_sound h₁ (.vmatch_i _)
  case Osub => exact sub_sound h₁ h₂
  case Osubshift => exact sub_sound h₁ (eval_static_shift_sound _ h₂)
  case Orsubshift => exact sub_sound (eval_static_shift_sound _ h₂) h₁
  case Orsubimm => exact sub_sound (.vmatch_i _) h₁
  case Omul => exact mul_sound h₁ h₂
  case Omla => exact add_sound (mul_sound h₁ h₂) h₃
  case Omulhs => exact mulhs_sound h₁ h₂
  case Omulhu => exact mulhu_sound h₁ h₂
  case Oand => exact and_sound h₁ h₂
  case Oandshift => exact and_sound h₁ (eval_static_shift_sound _ h₂)
  case Oandimm => exact and_sound h₁ (.vmatch_i _)
  case Oor => exact or_sound h₁ h₂
  case Oorshift => exact or_sound h₁ (eval_static_shift_sound _ h₂)
  case Oorimm => exact or_sound h₁ (.vmatch_i _)
  case Oxor => exact xor_sound h₁ h₂
  case Oxorshift => exact xor_sound h₁ (eval_static_shift_sound _ h₂)
  case Oxorimm => exact xor_sound h₁ (.vmatch_i _)
  case Obic => exact and_sound h₁ (notint_sound h₂)
  case Obicshift => exact and_sound h₁ (notint_sound (eval_static_shift_sound _ h₂))
  case Onot => exact notint_sound h₁
  case Onotshift => exact notint_sound (eval_static_shift_sound _ h₁)
  case Oshl => exact shl_sound h₁ h₂
  case Oshr => exact shr_sound h₁ h₂
  case Oshru => exact shru_sound h₁ h₂
  case Oshift => exact eval_static_shift_sound _ h₁
  case Onegf => exact negf_sound h₁
  case Oabsf => exact absf_sound h₁
  case Oaddf => exact addf_sound h₁ h₂
  case Osubf => exact subf_sound h₁ h₂
  case Omulf => exact mulf_sound h₁ h₂
  case Odivf => exact divf_sound h₁ h₂
  case Onegfs => exact negfs_sound h₁
  case Oabsfs => exact absfs_sound h₁
  case Oaddfs => exact addfs_sound h₁ h₂
  case Osubfs => exact subfs_sound h₁ h₂
  case Omulfs => exact mulfs_sound h₁ h₂
  case Odivfs => exact divfs_sound h₁ h₂
  case Osingleoffloat => exact singleoffloat_sound h₁
  case Ofloatofsingle => exact floatofsingle_sound h₁
  case Omakelong => exact longofwords_sound h₁ h₂
  case Olowlong => exact loword_sound h₁
  case Ohighlong => exact hiword_sound h₁

end Soundness

end ValueAOp
end LCC.ARM.Upper
