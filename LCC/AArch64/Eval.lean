/- Executable semantics of aarch64/Op.v. -/
import LCC.AArch64.Floats
import LCC.AArch64.Op
import LCC.Common.Globalenvs

namespace LCC.AArch64
universe u

def eval_shift (s : Shift) (v : Val) (n : Amount32) : Val :=
  match s with
  | .Slsl => Val.shl v (.Vint n.val)
  | .Slsr => Val.shru v (.Vint n.val)
  | .Sasr => Val.shr v (.Vint n.val)
  | .Sror => Val.ror v (.Vint n.val)

def eval_shiftl (s : Shift) (v : Val) (n : Amount64) : Val :=
  match s with
  | .Slsl => Val.shll v (.Vint n.val)
  | .Slsr => Val.shrlu v (.Vint n.val)
  | .Sasr => Val.shrl v (.Vint n.val)
  | .Sror => Val.rorl v (.Vint n.val)

def eval_extend (x : Extension) (v : Val) (n : Amount64) : Val :=
  let w := match x with
    | .Xsgn32 => Val.longofint v
    | .Xuns32 => Val.longofintu v
  Val.shll w (.Vint n.val)

def eval_condition (cond : Condition) (vl : List Val) (m : Mem) : Option Bool :=
  match cond, vl with
  | .Ccomp c, [v1, v2] => Val.cmp_bool c v1 v2
  | .Ccompu c, [v1, v2] => Val.cmpu_bool (Mem.valid_pointer m) c v1 v2
  | .Ccompimm c n, [v1] => Val.cmp_bool c v1 (.Vint n)
  | .Ccompuimm c n, [v1] => Val.cmpu_bool (Mem.valid_pointer m) c v1 (.Vint n)
  | .Ccompshift c s a, [v1, v2] => Val.cmp_bool c v1 (eval_shift s v2 a)
  | .Ccompushift c s a, [v1, v2] => Val.cmpu_bool (Mem.valid_pointer m) c v1 (eval_shift s v2 a)
  | .Cmaskzero n, [v1] => Val.cmp_bool .Ceq (Val.and v1 (.Vint n)) (.Vint I32.zero)
  | .Cmasknotzero n, [v1] => Val.cmp_bool .Cne (Val.and v1 (.Vint n)) (.Vint I32.zero)
  | .Ccompl c, [v1, v2] => Val.cmpl_bool c v1 v2
  | .Ccomplu c, [v1, v2] => Val.cmplu_bool (Mem.valid_pointer m) c v1 v2
  | .Ccomplimm c n, [v1] => Val.cmpl_bool c v1 (.Vlong n)
  | .Ccompluimm c n, [v1] => Val.cmplu_bool (Mem.valid_pointer m) c v1 (.Vlong n)
  | .Ccomplshift c s a, [v1, v2] => Val.cmpl_bool c v1 (eval_shiftl s v2 a)
  | .Ccomplushift c s a, [v1, v2] => Val.cmplu_bool (Mem.valid_pointer m) c v1 (eval_shiftl s v2 a)
  | .Cmasklzero n, [v1] => Val.cmpl_bool .Ceq (Val.andl v1 (.Vlong n)) (.Vlong I64.zero)
  | .Cmasklnotzero n, [v1] => Val.cmpl_bool .Cne (Val.andl v1 (.Vlong n)) (.Vlong I64.zero)
  | .Ccompf c, [v1, v2] => Val.cmpf_bool c v1 v2
  | .Cnotcompf c, [v1, v2] => (Val.cmpf_bool c v1 v2).map Bool.not
  | .Ccompfzero c, [v1] => Val.cmpf_bool c v1 (.Vfloat Float.zero)
  | .Cnotcompfzero c, [v1] => (Val.cmpf_bool c v1 (.Vfloat Float.zero)).map Bool.not
  | .Ccompfs c, [v1, v2] => Val.cmpfs_bool c v1 v2
  | .Cnotcompfs c, [v1, v2] => (Val.cmpfs_bool c v1 v2).map Bool.not
  | .Ccompfszero c, [v1] => Val.cmpfs_bool c v1 (.Vsingle Float32'.zero)
  | .Cnotcompfszero c, [v1] => (Val.cmpfs_bool c v1 (.Vsingle Float32'.zero)).map Bool.not
  | _, _ => none

def eval_addressing {F V : Type u} (ge : Genv.T F V) (sp : Val)
    (addr : Addressing) (vl : List Val) : Option Val :=
  match addr, vl with
  | .Aindexed n, [v1] => some (Val.addl v1 (.Vlong n))
  | .Aindexed2, [v1, v2] => some (Val.addl v1 v2)
  | .Aindexed2shift a, [v1, v2] => some (Val.addl v1 (Val.shll v2 (.Vint a.val)))
  | .Aindexed2ext x a, [v1, v2] => some (Val.addl v1 (eval_extend x v2 a))
  | .Aglobal s ofs, [] => some (Genv.symbol_address ge s ofs)
  | .Ainstack n, [] => some (Val.offset_ptr sp n)
  | _, _ => none

/-- Operand patterns enforce the exact arity required by each operation.
    Partial operations also return none on an undefined input. -/
def nullary (v : Val) : List Val → Option Val
  | [] => some v
  | _ => none

def unary (f : Val → Option Val) : List Val → Option Val
  | [v] => f v
  | _ => none

def binary (f : Val → Val → Option Val) : List Val → Option Val
  | [x, y] => f x y
  | _ => none

def ternary (f : Val → Val → Val → Option Val) : List Val → Option Val
  | [x, y, z] => f x y z
  | _ => none

def eval_operation {F V : Type u} (ge : Genv.T F V) (sp : Val)
    (op : Operation) (vl : List Val) (m : Mem) : Option Val :=
  match op with
  | .Omove => unary (fun v1 => some v1) vl
  | .Ointconst n => nullary (.Vint n) vl
  | .Olongconst n => nullary (.Vlong n) vl
  | .Ofloatconst n => nullary (.Vfloat n) vl
  | .Osingleconst n => nullary (.Vsingle n) vl
  | .Oaddrsymbol s ofs => nullary (Genv.symbol_address ge s ofs) vl
  | .Oaddrstack ofs => nullary (Val.offset_ptr sp ofs) vl
  | .Oshift s a => unary (fun v1 => some (eval_shift s v1 a)) vl
  | .Oadd => binary (fun v1 v2 => some (Val.add v1 v2)) vl
  | .Oaddshift s a => binary (fun v1 v2 => some (Val.add v1 (eval_shift s v2 a))) vl
  | .Oaddimm n => unary (fun v1 => some (Val.add v1 (.Vint n))) vl
  | .Oneg => unary (fun v1 => some (Val.negint v1)) vl
  | .Onegshift s a => unary (fun v1 => some (Val.negint (eval_shift s v1 a))) vl
  | .Osub => binary (fun v1 v2 => some (Val.sub v1 v2)) vl
  | .Osubshift s a => binary (fun v1 v2 => some (Val.sub v1 (eval_shift s v2 a))) vl
  | .Omul => binary (fun v1 v2 => some (Val.mul v1 v2)) vl
  | .Omuladd => ternary (fun v1 v2 v3 => some (Val.add v1 (Val.mul v2 v3))) vl
  | .Omulsub => ternary (fun v1 v2 v3 => some (Val.sub v1 (Val.mul v2 v3))) vl
  | .Odiv => binary (fun v1 v2 => Val.divs v1 v2) vl
  | .Odivu => binary (fun v1 v2 => Val.divu v1 v2) vl
  | .Oand => binary (fun v1 v2 => some (Val.and v1 v2)) vl
  | .Oandshift s a => binary (fun v1 v2 => some (Val.and v1 (eval_shift s v2 a))) vl
  | .Oandimm n => unary (fun v1 => some (Val.and v1 (.Vint n))) vl
  | .Oor => binary (fun v1 v2 => some (Val.or v1 v2)) vl
  | .Oorshift s a => binary (fun v1 v2 => some (Val.or v1 (eval_shift s v2 a))) vl
  | .Oorimm n => unary (fun v1 => some (Val.or v1 (.Vint n))) vl
  | .Oxor => binary (fun v1 v2 => some (Val.xor v1 v2)) vl
  | .Oxorshift s a => binary (fun v1 v2 => some (Val.xor v1 (eval_shift s v2 a))) vl
  | .Oxorimm n => unary (fun v1 => some (Val.xor v1 (.Vint n))) vl
  | .Onot => unary (fun v1 => some (Val.notint v1)) vl
  | .Onotshift s a => unary (fun v1 => some (Val.notint (eval_shift s v1 a))) vl
  | .Obic => binary (fun v1 v2 => some (Val.and v1 (Val.notint v2))) vl
  | .Obicshift s a => binary (fun v1 v2 => some (Val.and v1 (Val.notint (eval_shift s v2 a)))) vl
  | .Oorn => binary (fun v1 v2 => some (Val.or v1 (Val.notint v2))) vl
  | .Oornshift s a => binary (fun v1 v2 => some (Val.or v1 (Val.notint (eval_shift s v2 a)))) vl
  | .Oeqv => binary (fun v1 v2 => some (Val.xor v1 (Val.notint v2))) vl
  | .Oeqvshift s a => binary (fun v1 v2 => some (Val.xor v1 (Val.notint (eval_shift s v2 a)))) vl
  | .Oshl => binary (fun v1 v2 => some (Val.shl v1 v2)) vl
  | .Oshr => binary (fun v1 v2 => some (Val.shr v1 v2)) vl
  | .Oshru => binary (fun v1 v2 => some (Val.shru v1 v2)) vl
  | .Oshrximm n => unary (fun v1 => Val.shrx v1 (.Vint n)) vl
  | .Ozext s => unary (fun v1 => some (Val.zero_ext s.toNat v1)) vl
  | .Osext s => unary (fun v1 => some (Val.sign_ext s.toNat v1)) vl
  | .Oshlzext s a => unary (fun v1 => some (Val.shl (Val.zero_ext s.toNat v1) (.Vint a.val))) vl
  | .Oshlsext s a => unary (fun v1 => some (Val.shl (Val.sign_ext s.toNat v1) (.Vint a.val))) vl
  | .Ozextshr a s => unary (fun v1 => some (Val.zero_ext s.toNat (Val.shru v1 (.Vint a.val)))) vl
  | .Osextshr a s => unary (fun v1 => some (Val.sign_ext s.toNat (Val.shr v1 (.Vint a.val)))) vl
  | .Oshiftl s a => unary (fun v1 => some (eval_shiftl s v1 a)) vl
  | .Oextend x a => unary (fun v1 => some (eval_extend x v1 a)) vl
  | .Omakelong => binary (fun v1 v2 => some (Val.longofwords v1 v2)) vl
  | .Olowlong => unary (fun v1 => some (Val.loword v1)) vl
  | .Ohighlong => unary (fun v1 => some (Val.hiword v1)) vl
  | .Oaddl => binary (fun v1 v2 => some (Val.addl v1 v2)) vl
  | .Oaddlshift s a => binary (fun v1 v2 => some (Val.addl v1 (eval_shiftl s v2 a))) vl
  | .Oaddlext x a => binary (fun v1 v2 => some (Val.addl v1 (eval_extend x v2 a))) vl
  | .Oaddlimm n => unary (fun v1 => some (Val.addl v1 (.Vlong n))) vl
  | .Onegl => unary (fun v1 => some (Val.negl v1)) vl
  | .Oneglshift s a => unary (fun v1 => some (Val.negl (eval_shiftl s v1 a))) vl
  | .Osubl => binary (fun v1 v2 => some (Val.subl v1 v2)) vl
  | .Osublshift s a => binary (fun v1 v2 => some (Val.subl v1 (eval_shiftl s v2 a))) vl
  | .Osublext x a => binary (fun v1 v2 => some (Val.subl v1 (eval_extend x v2 a))) vl
  | .Omull => binary (fun v1 v2 => some (Val.mull v1 v2)) vl
  | .Omulladd => ternary (fun v1 v2 v3 => some (Val.addl v1 (Val.mull v2 v3))) vl
  | .Omullsub => ternary (fun v1 v2 v3 => some (Val.subl v1 (Val.mull v2 v3))) vl
  | .Omullhs => binary (fun v1 v2 => some (Val.mullhs v1 v2)) vl
  | .Omullhu => binary (fun v1 v2 => some (Val.mullhu v1 v2)) vl
  | .Odivl => binary (fun v1 v2 => Val.divls v1 v2) vl
  | .Odivlu => binary (fun v1 v2 => Val.divlu v1 v2) vl
  | .Oandl => binary (fun v1 v2 => some (Val.andl v1 v2)) vl
  | .Oandlshift s a => binary (fun v1 v2 => some (Val.andl v1 (eval_shiftl s v2 a))) vl
  | .Oandlimm n => unary (fun v1 => some (Val.andl v1 (.Vlong n))) vl
  | .Oorl => binary (fun v1 v2 => some (Val.orl v1 v2)) vl
  | .Oorlshift s a => binary (fun v1 v2 => some (Val.orl v1 (eval_shiftl s v2 a))) vl
  | .Oorlimm n => unary (fun v1 => some (Val.orl v1 (.Vlong n))) vl
  | .Oxorl => binary (fun v1 v2 => some (Val.xorl v1 v2)) vl
  | .Oxorlshift s a => binary (fun v1 v2 => some (Val.xorl v1 (eval_shiftl s v2 a))) vl
  | .Oxorlimm n => unary (fun v1 => some (Val.xorl v1 (.Vlong n))) vl
  | .Onotl => unary (fun v1 => some (Val.notl v1)) vl
  | .Onotlshift s a => unary (fun v1 => some (Val.notl (eval_shiftl s v1 a))) vl
  | .Obicl => binary (fun v1 v2 => some (Val.andl v1 (Val.notl v2))) vl
  | .Obiclshift s a => binary (fun v1 v2 => some (Val.andl v1 (Val.notl (eval_shiftl s v2 a)))) vl
  | .Oornl => binary (fun v1 v2 => some (Val.orl v1 (Val.notl v2))) vl
  | .Oornlshift s a => binary (fun v1 v2 => some (Val.orl v1 (Val.notl (eval_shiftl s v2 a)))) vl
  | .Oeqvl => binary (fun v1 v2 => some (Val.xorl v1 (Val.notl v2))) vl
  | .Oeqvlshift s a => binary (fun v1 v2 => some (Val.xorl v1 (Val.notl (eval_shiftl s v2 a)))) vl
  | .Oshll => binary (fun v1 v2 => some (Val.shll v1 v2)) vl
  | .Oshrl => binary (fun v1 v2 => some (Val.shrl v1 v2)) vl
  | .Oshrlu => binary (fun v1 v2 => some (Val.shrlu v1 v2)) vl
  | .Oshrlximm n => unary (fun v1 => Val.shrxl v1 (.Vint n)) vl
  | .Ozextl s => unary (fun v1 => some (Val.zero_ext_l s.toNat v1)) vl
  | .Osextl s => unary (fun v1 => some (Val.sign_ext_l s.toNat v1)) vl
  | .Oshllzext s a => unary (fun v1 => some (Val.shll (Val.zero_ext_l s.toNat v1) (.Vint a.val))) vl
  | .Oshllsext s a => unary (fun v1 => some (Val.shll (Val.sign_ext_l s.toNat v1) (.Vint a.val))) vl
  | .Ozextshrl a s => unary (fun v1 => some (Val.zero_ext_l s.toNat (Val.shrlu v1 (.Vint a.val)))) vl
  | .Osextshrl a s => unary (fun v1 => some (Val.sign_ext_l s.toNat (Val.shrl v1 (.Vint a.val)))) vl
  | .Onegf => unary (fun v1 => some (Val.negf v1)) vl
  | .Oabsf => unary (fun v1 => some (Val.absf v1)) vl
  | .Oaddf => binary (fun v1 v2 => some (FP64.lift FP64.add v1 v2)) vl
  | .Osubf => binary (fun v1 v2 => some (FP64.lift FP64.sub v1 v2)) vl
  | .Omulf => binary (fun v1 v2 => some (FP64.lift FP64.mul v1 v2)) vl
  | .Odivf => binary (fun v1 v2 => some (FP64.lift FP64.div v1 v2)) vl
  | .Onegfs => unary (fun v1 => some (Val.negfs v1)) vl
  | .Oabsfs => unary (fun v1 => some (Val.absfs v1)) vl
  | .Oaddfs => binary (fun v1 v2 => some (FP32.lift FP32.add v1 v2)) vl
  | .Osubfs => binary (fun v1 v2 => some (FP32.lift FP32.sub v1 v2)) vl
  | .Omulfs => binary (fun v1 v2 => some (FP32.lift FP32.mul v1 v2)) vl
  | .Odivfs => binary (fun v1 v2 => some (FP32.lift FP32.div v1 v2)) vl
  | .Osingleoffloat => unary (fun v1 => some (singleoffloat v1)) vl
  | .Ofloatofsingle => unary (fun v1 => some (floatofsingle v1)) vl
  | .Ointoffloat => unary (fun v1 => Val.intoffloat v1) vl
  | .Ointuoffloat => unary (fun v1 => Val.intuoffloat v1) vl
  | .Ofloatofint => unary (fun v1 => Val.floatofint v1) vl
  | .Ofloatofintu => unary (fun v1 => Val.floatofintu v1) vl
  | .Ointofsingle => unary (fun v1 => Val.intofsingle v1) vl
  | .Ointuofsingle => unary (fun v1 => Val.intuofsingle v1) vl
  | .Osingleofint => unary (fun v1 => Val.singleofint v1) vl
  | .Osingleofintu => unary (fun v1 => Val.singleofintu v1) vl
  | .Olongoffloat => unary (fun v1 => Val.longoffloat v1) vl
  | .Olonguoffloat => unary (fun v1 => Val.longuoffloat v1) vl
  | .Ofloatoflong => unary (fun v1 => Val.floatoflong v1) vl
  | .Ofloatoflongu => unary (fun v1 => Val.floatoflongu v1) vl
  | .Olongofsingle => unary (fun v1 => Val.longofsingle v1) vl
  | .Olonguofsingle => unary (fun v1 => Val.longuofsingle v1) vl
  | .Osingleoflong => unary (fun v1 => Val.singleoflong v1) vl
  | .Osingleoflongu => unary (fun v1 => Val.singleoflongu v1) vl
  | .Ocmp c => some (Val.of_optbool (eval_condition c vl m))
  | .Osel c ty =>
      match vl with
      | x :: y :: args => some (Val.select (eval_condition c args m) x y ty)
      | _ => none

end LCC.AArch64
