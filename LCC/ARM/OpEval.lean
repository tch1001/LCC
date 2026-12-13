/- Evaluation of all ARM conditions, operations and addressing modes.
   As in arm/Op.v, None represents a failed operation, whereas Vundef
   represents an indeterminate value. -/
import LCC.ARM.Values

namespace LCC.ARM

def eval_shift (s : Shift) (v : Val) : Val :=
  match s with
  | .Slsl x => Val.shl v (Vint x.s_amount)
  | .Slsr x => Val.shru v (Vint x.s_amount)
  | .Sasr x => Val.shr v (Vint x.s_amount)
  | .Sror x => Val.ror v (Vint x.s_amount)

def eval_condition (cond : Condition) (vl : List Val) (vp : ValidPtr) : Option Bool :=
  match cond with
  | .Ccomp c => match vl with
    | [v1, v2] => Val.cmp_bool c v1 v2
    | _ => none
  | .Ccompu c => match vl with
    | [v1, v2] => Val.cmpu_bool vp c v1 v2
    | _ => none
  | .Ccompshift c s => match vl with
    | [v1, v2] => Val.cmp_bool c v1 (eval_shift s v2)
    | _ => none
  | .Ccompushift c s => match vl with
    | [v1, v2] => Val.cmpu_bool vp c v1 (eval_shift s v2)
    | _ => none
  | .Ccompimm c n => match vl with
    | [v1] => Val.cmp_bool c v1 (Vint n)
    | _ => none
  | .Ccompuimm c n => match vl with
    | [v1] => Val.cmpu_bool vp c v1 (Vint n)
    | _ => none
  | .Ccompf c => match vl with
    | [v1, v2] => Val.cmpf_bool c v1 v2
    | _ => none
  | .Cnotcompf c => match vl with
    | [v1, v2] => Option.map (!·) (Val.cmpf_bool c v1 v2)
    | _ => none
  | .Ccompfzero c => match vl with
    | [v1] => Val.cmpf_bool c v1 (Vfloat Float.zero)
    | _ => none
  | .Cnotcompfzero c => match vl with
    | [v1] => Option.map (!·) (Val.cmpf_bool c v1 (Vfloat Float.zero))
    | _ => none
  | .Ccompfs c => match vl with
    | [v1, v2] => Val.cmpfs_bool c v1 v2
    | _ => none
  | .Cnotcompfs c => match vl with
    | [v1, v2] => Option.map (!·) (Val.cmpfs_bool c v1 v2)
    | _ => none
  | .Ccompfszero c => match vl with
    | [v1] => Val.cmpfs_bool c v1 (Vsingle Float32'.zero)
    | _ => none
  | .Cnotcompfszero c => match vl with
    | [v1] => Option.map (!·) (Val.cmpfs_bool c v1 (Vsingle Float32'.zero))
    | _ => none

def eval_operation (cfg : Config) (ge : Symbols) (sp : Val) (op : Operation)
    (vl : List Val) (vp : ValidPtr) : Option Val :=
  match op with
  | .Omove => match vl with
    | [v1] => some v1
    | _ => none
  | .Ointconst n => match vl with
    | [] => some (Vint n)
    | _ => none
  | .Ofloatconst n => match vl with
    | [] => some (Vfloat n)
    | _ => none
  | .Osingleconst n => match vl with
    | [] => some (Vsingle n)
    | _ => none
  | .Oaddrsymbol s ofs => match vl with
    | [] => some (symbol_address ge s ofs)
    | _ => none
  | .Oaddrstack ofs => match vl with
    | [] => some (Val.offset_ptr sp ofs)
    | _ => none
  | .Ocast8signed => match vl with
    | [v1] => some (Val.sign_ext 8 v1)
    | _ => none
  | .Ocast16signed => match vl with
    | [v1] => some (Val.sign_ext 16 v1)
    | _ => none
  | .Oadd => match vl with
    | [v1, v2] => some (Val.add v1 v2)
    | _ => none
  | .Oaddshift s => match vl with
    | [v1, v2] => some (Val.add v1 (eval_shift s v2))
    | _ => none
  | .Oaddimm n => match vl with
    | [v1] => some (Val.add v1 (Vint n))
    | _ => none
  | .Osub => match vl with
    | [v1, v2] => some (Val.sub v1 v2)
    | _ => none
  | .Osubshift s => match vl with
    | [v1, v2] => some (Val.sub v1 (eval_shift s v2))
    | _ => none
  | .Orsubshift s => match vl with
    | [v1, v2] => some (Val.sub (eval_shift s v2) v1)
    | _ => none
  | .Orsubimm n => match vl with
    | [v1] => some (Val.sub (Vint n) v1)
    | _ => none
  | .Omul => match vl with
    | [v1, v2] => some (Val.mul v1 v2)
    | _ => none
  | .Omla => match vl with
    | [v1, v2, v3] => some (Val.add (Val.mul v1 v2) v3)
    | _ => none
  | .Omulhs => match vl with
    | [v1, v2] => some (Val.mulhs v1 v2)
    | _ => none
  | .Omulhu => match vl with
    | [v1, v2] => some (Val.mulhu v1 v2)
    | _ => none
  | .Odiv => match vl with
    | [v1, v2] => Val.divs v1 v2
    | _ => none
  | .Odivu => match vl with
    | [v1, v2] => Val.divu v1 v2
    | _ => none
  | .Oand => match vl with
    | [v1, v2] => some (Val.and v1 v2)
    | _ => none
  | .Oandshift s => match vl with
    | [v1, v2] => some (Val.and v1 (eval_shift s v2))
    | _ => none
  | .Oandimm n => match vl with
    | [v1] => some (Val.and v1 (Vint n))
    | _ => none
  | .Oor => match vl with
    | [v1, v2] => some (Val.or v1 v2)
    | _ => none
  | .Oorshift s => match vl with
    | [v1, v2] => some (Val.or v1 (eval_shift s v2))
    | _ => none
  | .Oorimm n => match vl with
    | [v1] => some (Val.or v1 (Vint n))
    | _ => none
  | .Oxor => match vl with
    | [v1, v2] => some (Val.xor v1 v2)
    | _ => none
  | .Oxorshift s => match vl with
    | [v1, v2] => some (Val.xor v1 (eval_shift s v2))
    | _ => none
  | .Oxorimm n => match vl with
    | [v1] => some (Val.xor v1 (Vint n))
    | _ => none
  | .Obic => match vl with
    | [v1, v2] => some (Val.and v1 (Val.notint v2))
    | _ => none
  | .Obicshift s => match vl with
    | [v1, v2] => some (Val.and v1 (Val.notint (eval_shift s v2)))
    | _ => none
  | .Onot => match vl with
    | [v1] => some (Val.notint v1)
    | _ => none
  | .Onotshift s => match vl with
    | [v1] => some (Val.notint (eval_shift s v1))
    | _ => none
  | .Oshl => match vl with
    | [v1, v2] => some (Val.shl v1 v2)
    | _ => none
  | .Oshr => match vl with
    | [v1, v2] => some (Val.shr v1 v2)
    | _ => none
  | .Oshru => match vl with
    | [v1, v2] => some (Val.shru v1 v2)
    | _ => none
  | .Oshift s => match vl with
    | [v1] => some (eval_shift s v1)
    | _ => none
  | .Oshrximm n => match vl with
    | [v1] => Val.shrx v1 (Vint n)
    | _ => none
  | .Onegf => match vl with
    | [v1] => some (Val.negf v1)
    | _ => none
  | .Oabsf => match vl with
    | [v1] => some (Val.absf v1)
    | _ => none
  | .Oaddf => match vl with
    | [v1, v2] => some (Val.addf cfg v1 v2)
    | _ => none
  | .Osubf => match vl with
    | [v1, v2] => some (Val.subf cfg v1 v2)
    | _ => none
  | .Omulf => match vl with
    | [v1, v2] => some (Val.mulf cfg v1 v2)
    | _ => none
  | .Odivf => match vl with
    | [v1, v2] => some (Val.divf cfg v1 v2)
    | _ => none
  | .Onegfs => match vl with
    | [v1] => some (Val.negfs v1)
    | _ => none
  | .Oabsfs => match vl with
    | [v1] => some (Val.absfs v1)
    | _ => none
  | .Oaddfs => match vl with
    | [v1, v2] => some (Val.addfs cfg v1 v2)
    | _ => none
  | .Osubfs => match vl with
    | [v1, v2] => some (Val.subfs cfg v1 v2)
    | _ => none
  | .Omulfs => match vl with
    | [v1, v2] => some (Val.mulfs cfg v1 v2)
    | _ => none
  | .Odivfs => match vl with
    | [v1, v2] => some (Val.divfs cfg v1 v2)
    | _ => none
  | .Osingleoffloat => match vl with
    | [v1] => some (Val.singleoffloat cfg v1)
    | _ => none
  | .Ofloatofsingle => match vl with
    | [v1] => some (Val.floatofsingle cfg v1)
    | _ => none
  | .Ointoffloat => match vl with
    | [v1] => Val.intoffloat v1
    | _ => none
  | .Ointuoffloat => match vl with
    | [v1] => Val.intuoffloat v1
    | _ => none
  | .Ofloatofint => match vl with
    | [v1] => Val.floatofint v1
    | _ => none
  | .Ofloatofintu => match vl with
    | [v1] => Val.floatofintu v1
    | _ => none
  | .Ointofsingle => match vl with
    | [v1] => Val.intofsingle v1
    | _ => none
  | .Ointuofsingle => match vl with
    | [v1] => Val.intuofsingle v1
    | _ => none
  | .Osingleofint => match vl with
    | [v1] => Val.singleofint v1
    | _ => none
  | .Osingleofintu => match vl with
    | [v1] => Val.singleofintu v1
    | _ => none
  | .Omakelong => match vl with
    | [v1, v2] => some (Val.longofwords v1 v2)
    | _ => none
  | .Olowlong => match vl with
    | [v1] => some (Val.loword v1)
    | _ => none
  | .Ohighlong => match vl with
    | [v1] => some (Val.hiword v1)
    | _ => none
  | .Ocmp c => some (Val.of_optbool (eval_condition c vl vp))
  | .Osel c ty => match vl with
    | v1 :: v2 :: vl => some (Val.select (eval_condition c vl vp) v1 v2 ty)
    | _ => none

def eval_addressing (sp : Val) (addr : Addressing) (vl : List Val) : Option Val :=
  match addr with
  | .Aindexed n => match vl with
    | [v1] => some (Val.add v1 (Vint n))
    | _ => none
  | .Aindexed2 => match vl with
    | [v1, v2] => some (Val.add v1 v2)
    | _ => none
  | .Aindexed2shift s => match vl with
    | [v1, v2] => some (Val.add v1 (eval_shift s v2))
    | _ => none
  | .Ainstack ofs => match vl with
    | [] => some (Val.offset_ptr sp ofs)
    | _ => none

theorem eval_addressing_Ainstack_inv (sp : Val) (ofs : Ptrofs) (vs : List Val) (v : Val)
    (h : eval_addressing sp (.Ainstack ofs) vs = some v) :
    vs = [] ∧ v = Val.offset_ptr sp ofs := by
  cases vs <;> simp_all [eval_addressing]

theorem eval_shift_stack_addressing (sp : Block) (addr : Addressing)
    (vl : List Val) (d : Int) :
    eval_addressing (.Vptr sp 0) (shift_stack_addressing d addr) vl =
      eval_addressing (.Vptr sp (I32.repr d)) addr vl := by
  cases addr <;> cases vl <;> first | rfl | simp [shift_stack_addressing,
    eval_addressing, Val.offset_ptr, I32.add, BitVec.zero_add]

theorem eval_shift_stack_operation (cfg : Config) (ge : Symbols) (sp : Block) (op : Operation)
    (vl : List Val) (vp : ValidPtr) (d : Int) :
    eval_operation cfg ge (.Vptr sp 0) (shift_stack_operation d op) vl vp =
      eval_operation cfg ge (.Vptr sp (I32.repr d)) op vl vp := by
  cases op <;> first | rfl | (cases vl <;>
    simp [shift_stack_operation, eval_operation, Val.offset_ptr, I32.add])

theorem eval_offset_addressing (sp : Val) (addr : Addressing) (args : List Val)
    (delta : Int) (addr' : Addressing) (v : Val)
    (h : offset_addressing addr delta = some addr')
    (he : eval_addressing sp addr args = some v) :
    eval_addressing sp addr' args = some (Val.add v (Vint (I32.repr delta))) := by
  cases addr <;> simp [offset_addressing] at h <;> subst addr'
  · match args with
    | [] | _ :: _ :: _ => simp [eval_addressing] at he
    | [x] =>
      simp [eval_addressing] at he
      subst v
      exact congrArg some (Val.add_int_assoc _ _ _).symm
  · obtain ⟨rfl, rfl⟩ := eval_addressing_Ainstack_inv _ _ _ _ he
    cases sp <;> simp [eval_addressing, Val.offset_ptr, Val.add, I32.add_assoc]

theorem condition_depends_on_memory_correct (c : Condition) (args : List Val)
    (m₁ m₂ : ValidPtr) (h : condition_depends_on_memory c = false) :
    eval_condition c args m₁ = eval_condition c args m₂ := by
  cases c <;> first | rfl | simp [condition_depends_on_memory] at h

theorem op_depends_on_memory_correct (cfg : Config) (ge : Symbols) (sp : Val)
    (op : Operation) (args : List Val) (m₁ m₂ : ValidPtr) (h : op_depends_on_memory op = false) :
    eval_operation cfg ge sp op args m₁ = eval_operation cfg ge sp op args m₂ := by
  cases op <;> try rfl
  case Ocmp c => simp [eval_operation, condition_depends_on_memory_correct c args m₁ m₂ h]
  case Osel c ty =>
    match args with
    | a :: b :: l => simp [eval_operation, condition_depends_on_memory_correct c l m₁ m₂ h]
    | [] | [_] => rfl

theorem eval_negate_condition (cond : Condition) (vl : List Val) (vp : ValidPtr) :
    eval_condition (negate_condition cond) vl vp = (eval_condition cond vl vp).map (!·) := by
  have inv (b : Option Bool) : ((b.map (!·)).map (!·)) = b := by
    cases b <;> simp
  cases cond <;> (match vl with
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ =>
      first | rfl | simp only [negate_condition, eval_condition, Val.negate_cmp_bool,
        Val.negate_cmpu_bool, inv])

end LCC.ARM
