/- CompCert arm/Asm.v. Register-only semantics, including PC and flags.
   Memory accesses and control transfers are handled separately. -/
import LCC.ARM.Asm
import LCC.ARM.OpEval

namespace LCC.ARM.Asm

open Preg Ireg Freg Crbit

abbrev Regset := Preg → Val

def set (rs : Regset) (r : Preg) (v : Val) : Regset := fun r' => if r' = r then v else rs r'

@[simp] theorem set_same (rs : Regset) (r : Preg) (v : Val) : set rs r v r = v := by simp [set]
@[simp] theorem set_other (rs : Regset) (r : Preg) (v : Val) (r' : Preg) (h : r' ≠ r) :
    set rs r v r' = rs r' := by simp [set, h]

def undef_regs : List Preg → Regset → Regset
  | [], rs => rs
  | r :: l, rs => undef_regs l (set rs r Vundef)

def undef_flags (rs : Regset) : Regset
  | .CR _ => Vundef
  | r => rs r

def set_pair (p : Rpair Preg) (v : Val) (rs : Regset) :=
  match p with
  | .One r => set rs r v
  | .Twolong hi lo => set (set rs hi (Val.hiword v)) lo (Val.loword v)

def set_res : BuiltinRes Preg → Val → Regset → Regset
  | .BR r, v, rs => set rs r v
  | .BR_none, _, rs => rs
  | .BR_splitlong hi lo, v, rs => set_res lo (Val.loword v) (set_res hi (Val.hiword v) rs)

def nextinstr (rs : Regset) := set rs PC (Val.offset_ptr (rs PC) 1)
def nextinstr_nf (rs : Regset) := nextinstr (undef_flags rs)

def eval_shift_op (so : ShiftOp) (rs : Regset) : Val :=
  match so with
  | .SOimm n => Vint n
  | .SOreg r => rs (IR r)
  | .SOlsl r n => Val.shl (rs (IR r)) (Vint n)
  | .SOlsr r n => Val.shru (rs (IR r)) (Vint n)
  | .SOasr r n => Val.shr (rs (IR r)) (Vint n)
  | .SOror r n => Val.ror (rs (IR r)) (Vint n)

def set_flags (rs : Regset) (neg zero carry overflow : Val) : Regset
  | .CR .CN => neg
  | .CR .CZ => zero
  | .CR .CC => carry
  | .CR .CV => overflow
  | r => rs r

def compare_int (rs : Regset) (x y : Val) (vp : ValidPtr) :=
  set_flags rs (Val.negative (Val.sub x y)) (Val.cmpu vp .Ceq x y)
    (Val.cmpu vp .Cge x y) (Val.sub_overflow x y)

/-- The flags of a sum. The carry is the unsigned overflow. -/
def addFlags (rs : Regset) : Val → Val → Regset
  | .Vint a, .Vint b =>
    set_flags rs (Vint (I32.negative (I32.add a b)))
      (Val.of_bool (I32.eq (I32.add a b) I32.zero)) (Vint (I32.add_carry a b I32.zero))
      (Vint (I32.add_overflow a b I32.zero))
  | _, _ => undef_flags rs

def compare_order (rs : Regset) (ord : Option Ordering) : Regset :=
  let lt := cmpOfComparison .Clt ord
  let eq := cmpOfComparison .Ceq ord
  let gt := cmpOfComparison .Cgt ord
  set_flags rs (Val.of_bool lt) (Val.of_bool eq)
    (Val.of_bool (!lt)) (Val.of_bool (!(eq || lt || gt)))

def compare_float (rs : Regset) (x y : Val) :=
  match x, y with
  | .Vfloat f, .Vfloat g => compare_order rs (Float.compare f g)
  | _, _ => undef_flags rs

def compare_float32 (rs : Regset) (x y : Val) :=
  match x, y with
  | .Vsingle f, .Vsingle g => compare_order rs (Float32'.compare f g)
  | _, _ => undef_flags rs

def eval_testcond (c : Testcond) (rs : Regset) : Option Bool := do
  let bit := fun b => match rs (CR b) with
    | .Vint n => some n
    | _ => none
  match c with
  | .TCeq => return I32.eq (← bit CZ) 1
  | .TCne => return I32.eq (← bit CZ) 0
  | .TClo => return I32.eq (← bit CC) 0
  | .TCls => return I32.eq (← bit CC) 0 || I32.eq (← bit CZ) 1
  | .TChs => return I32.eq (← bit CC) 1
  | .TChi => return I32.eq (← bit CC) 1 && I32.eq (← bit CZ) 0
  | .TClt => return I32.eq (I32.xor (← bit CV) (← bit CN)) 1
  | .TCle => return I32.eq (I32.xor (← bit CV) (← bit CN)) 1 || I32.eq (← bit CZ) 1
  | .TCge => return I32.eq (I32.xor (← bit CV) (← bit CN)) 0
  | .TCgt => return I32.eq (I32.xor (← bit CV) (← bit CN)) 0 && I32.eq (← bit CZ) 0
  | .TCpl => return I32.eq (← bit CN) 0
  | .TCmi => return I32.eq (← bit CN) 1

def ite_val (cond : Option Bool) (yes no : Val) : Val :=
  match cond with
  | some true => yes
  | some false => no
  | none => Vundef

private def exec_div (cfg : Config) (op : Val → Val → Option Val)
    (d a b : Ireg) (rs : Regset) : Option Regset := do
  let v ← op (rs (IR a)) (rs (IR b))
  let rs' := if cfg.hardware_idiv then rs else undef_regs
    [IR IR0, IR IR1, IR IR2, IR IR3, IR IR12, FR FR0, FR FR1, FR FR2, FR FR3,
      FR FR4, FR FR5, FR FR6, FR FR7] rs
  return nextinstr (set rs' (IR d) v)

/-- Register operations. None includes invalid division and instructions
    belonging to the separate memory and branch cases. -/
def exec_data (cfg : Config) (ge : Symbols) (vp : ValidPtr)
    (i : Instruction) (rs : Regset) : Option Regset :=
  let wr := fun r v => some (nextinstr (set rs (IR r) v))
  let nf := fun r v => some (nextinstr_nf (set rs (IR r) v))
  let fp := fun r v => some (nextinstr (set rs (FR r) v))
  let cvt := fun r v => some (nextinstr (set (set rs (FR FR6) Vundef) (IR r) (Val.maketotal v)))
  match i with
  | .Padd r a so => nf r (Val.add (rs (IR a)) (eval_shift_op so rs))
  | .Pand r a so => nf r (Val.and (rs (IR a)) (eval_shift_op so rs))
  | .Pasr r a b => nf r (Val.shr (rs (IR a)) (rs (IR b)))
  | .Pbic r a so => nf r (Val.and (rs (IR a)) (Val.notint (eval_shift_op so rs)))
  | .Pcmp a so => some (nextinstr (compare_int rs (rs (IR a)) (eval_shift_op so rs) vp))
  -- Upstream has the flags of a comparison with the negated operand. The
  -- processor gives others for 0 and for the smallest integer.
  | .Pcmn a so => some (nextinstr (addFlags rs (rs (IR a)) (eval_shift_op so rs)))
  | .Peor r a so => nf r (Val.xor (rs (IR a)) (eval_shift_op so rs))
  | .Plsl r a b => nf r (Val.shl (rs (IR a)) (rs (IR b)))
  | .Plsr r a b => nf r (Val.shru (rs (IR a)) (rs (IR b)))
  | .Pmla r a b c => wr r (Val.add (Val.mul (rs (IR a)) (rs (IR b))) (rs (IR c)))
  | .Pmov r so => nf r (eval_shift_op so rs)
  | .Pmovw r n => wr r (Vint n)
  | .Pmovt r n => wr r (Val.or (Val.and (rs (IR r)) (Vint 65535)) (Vint (I32.shl n 16)))
  | .Pmul r a b => wr r (Val.mul (rs (IR a)) (rs (IR b)))
  | .Pmvn r so => nf r (Val.notint (eval_shift_op so rs))
  | .Porr r a so => nf r (Val.or (rs (IR a)) (eval_shift_op so rs))
  | .Prsb r a so => nf r (Val.sub (eval_shift_op so rs) (rs (IR a)))
  | .Psdiv r a b => exec_div cfg Val.divs r a b rs
  | .Psbfx r a lsb sz => wr r (Val.sign_ext sz.toNat (Val.shru (rs (IR a)) (Vint lsb)))
  | .Psmull lo hi a b => some (nextinstr (set
      (set rs (IR lo) (Val.mul (rs (IR a)) (rs (IR b))))
      (IR hi) (Val.mulhs (rs (IR a)) (rs (IR b)))))
  | .Psub r a so => nf r (Val.sub (rs (IR a)) (eval_shift_op so rs))
  | .Pudiv r a b => exec_div cfg Val.divu r a b rs
  | .Pumull lo hi a b => some (nextinstr (set
      (set rs (IR lo) (Val.mul (rs (IR a)) (rs (IR b))))
      (IR hi) (Val.mulhu (rs (IR a)) (rs (IR b)))))
  | .Pfcpyd r a => fp r (rs (FR a))
  | .Pfabsd r a => fp r (Val.absf (rs (FR a)))
  | .Pfnegd r a => fp r (Val.negf (rs (FR a)))
  | .Pfaddd r a b => fp r (Val.addf cfg (rs (FR a)) (rs (FR b)))
  | .Pfdivd r a b => fp r (Val.divf cfg (rs (FR a)) (rs (FR b)))
  | .Pfmuld r a b => fp r (Val.mulf cfg (rs (FR a)) (rs (FR b)))
  | .Pfsubd r a b => fp r (Val.subf cfg (rs (FR a)) (rs (FR b)))
  | .Pflid r f => some (nextinstr (set (set rs (IR IR14) Vundef) (FR r) (Vfloat f)))
  | .Pfcmpd a b => some (nextinstr (compare_float rs (rs (FR a)) (rs (FR b))))
  | .Pfcmpzd a => some (nextinstr (compare_float rs (rs (FR a)) (Vfloat Float.zero)))
  | .Pfsitod r a => fp r (Val.maketotal (Val.floatofint (rs (IR a))))
  | .Pfuitod r a => fp r (Val.maketotal (Val.floatofintu (rs (IR a))))
  | .Pftosizd r a => cvt r (Val.intoffloat (rs (FR a)))
  | .Pftouizd r a => cvt r (Val.intuoffloat (rs (FR a)))
  | .Pfabss r a => fp r (Val.absfs (rs (FR a)))
  | .Pfnegs r a => fp r (Val.negfs (rs (FR a)))
  | .Pfadds r a b => fp r (Val.addfs cfg (rs (FR a)) (rs (FR b)))
  | .Pfdivs r a b => fp r (Val.divfs cfg (rs (FR a)) (rs (FR b)))
  | .Pfmuls r a b => fp r (Val.mulfs cfg (rs (FR a)) (rs (FR b)))
  | .Pfsubs r a b => fp r (Val.subfs cfg (rs (FR a)) (rs (FR b)))
  | .Pflis r f => fp r (Vsingle f)
  | .Pfcmps a b => some (nextinstr (compare_float32 rs (rs (FR a)) (rs (FR b))))
  | .Pfcmpzs a => some (nextinstr (compare_float32 rs (rs (FR a)) (Vsingle Float32'.zero)))
  | .Pfsitos r a => fp r (Val.maketotal (Val.singleofint (rs (IR a))))
  | .Pfuitos r a => fp r (Val.maketotal (Val.singleofintu (rs (IR a))))
  | .Pftosizs r a => cvt r (Val.intofsingle (rs (FR a)))
  | .Pftouizs r a => cvt r (Val.intuofsingle (rs (FR a)))
  | .Pfcvtsd r a => fp r (Val.singleoffloat cfg (rs (FR a)))
  | .Pfcvtds r a => fp r (Val.floatofsingle cfg (rs (FR a)))
  | .Plabel _ | .Pcfi_rel_offset _ => some (nextinstr rs)
  | .Ploadsymbol r id ofs => wr r (symbol_address ge id ofs)
  | .Pmovite c r t f => wr r (ite_val (eval_testcond c rs) (eval_shift_op t rs) (eval_shift_op f rs))
  | .Pfmovite c r t f => fp r (ite_val (eval_testcond c rs) (rs (FR t)) (rs (FR f)))
  | _ => none

end LCC.ARM.Asm
