/- ARM32 instance of the scalar operations of common/Values.v.
   Float arithmetic is parameterized by the actual ARM configuration.
   Every pointer offset is a 32-bit modular integer. -/
import LCC.ARM.Archi
import LCC.ARM.Op
import LCC.Target.Float

namespace LCC.ARM

abbrev Block := Pos
abbrev ValidPtr := Block → Int → Bool
abbrev Symbols := Ident → Option Block

inductive Val : Type where
  | Vundef : Val
  | Vint (n : Int32) : Val
  | Vlong (n : Int64) : Val
  | Vfloat (f : Float) : Val
  | Vsingle (f : Float32') : Val
  | Vptr (b : Block) (ofs : Ptrofs) : Val
  deriving DecidableEq, Repr

export Val (Vundef Vint Vlong Vfloat Vsingle Vptr)

instance : Inhabited Val := ⟨Vundef⟩

def Vzero : Val := Vint I32.zero

def Vone : Val := Vint I32.one

def Vmone : Val := Vint I32.mone

def Vtrue : Val := Vint I32.one

def Vfalse : Val := Vint I32.zero

def Vnullptr := Vzero
def Vptrofs := Vint

def symbol_address (ge : Symbols) (id : Ident) (ofs : Ptrofs) :=
  match ge id with
  | some b => Vptr b ofs
  | none => Vundef

namespace Val

def has_type (v : Val) (t : Typ) : Prop :=
  match v, t with
  | Vundef, _ => True
  | Vint _, .Tint => True
  | Vlong _, .Tlong => True
  | Vfloat _, .Tfloat => True
  | Vsingle _, .Tsingle => True
  | Vptr _ _, .Tint => True
  | Vptr _ _, .Tlong => False
  | Vint _, .Tany32 => True
  | Vsingle _, .Tany32 => True
  | Vptr _ _, .Tany32 => True
  | _, .Tany64 => True
  | _, _ => False

def has_type_list : List Val → List Typ → Prop
  | [], [] => True
  | v1 :: vs, t1 :: ts => has_type v1 t1 ∧ has_type_list vs ts
  | _, _ => False

def neg (v : Val) : Val :=
  match v with
  | Vint n => Vint (I32.neg n)
  | _ => Vundef

def negf (v : Val) : Val :=
  match v with
  | Vfloat f => Vfloat (Float.neg f)
  | _ => Vundef

def absf (v : Val) : Val :=
  match v with
  | Vfloat f => Vfloat (Float.abs f)
  | _ => Vundef

def negfs (v : Val) : Val :=
  match v with
  | Vsingle f => Vsingle (Float32'.neg f)
  | _ => Vundef

def absfs (v : Val) : Val :=
  match v with
  | Vsingle f => Vsingle (Float32'.abs f)
  | _ => Vundef

def maketotal (ov : Option Val) : Val :=
  match ov with
  | some v => v
  | none => Vundef

def intoffloat (v : Val) : Option Val :=
  match v with
  | Vfloat f => (Float.to_int f).map Vint
  | _ => none

def intuoffloat (v : Val) : Option Val :=
  match v with
  | Vfloat f => (Float.to_intu f).map Vint
  | _ => none

def floatofint (v : Val) : Option Val :=
  match v with
  | Vint n => some (Vfloat (Float.of_int n))
  | _ => none

def floatofintu (v : Val) : Option Val :=
  match v with
  | Vint n => some (Vfloat (Float.of_intu n))
  | _ => none

def intofsingle (v : Val) : Option Val :=
  match v with
  | Vsingle f => (Float32'.to_int f).map Vint
  | _ => none

def intuofsingle (v : Val) : Option Val :=
  match v with
  | Vsingle f => (Float32'.to_intu f).map Vint
  | _ => none

def singleofint (v : Val) : Option Val :=
  match v with
  | Vint n => some (Vsingle (Float32'.of_int n))
  | _ => none

def singleofintu (v : Val) : Option Val :=
  match v with
  | Vint n => some (Vsingle (Float32'.of_intu n))
  | _ => none

def notint (v : Val) : Val :=
  match v with
  | Vint n => Vint (I32.not n)
  | _ => Vundef

def of_bool (b : Bool) : Val := if b then Vtrue else Vfalse

def is_bool (v : Val) : Bool := decide (v = Vtrue) || decide (v = Vfalse)

def norm_bool (v : Val) : Val := if is_bool v then v else Vundef

def boolval (v : Val) : Val :=
  match v with
  | Vint n => of_bool (!(I32.eq n I32.zero))
  | Vptr _ _ => Vtrue
  | _ => Vundef

def notbool (v : Val) : Val :=
  match v with
  | Vint n => of_bool (I32.eq n I32.zero)
  | Vptr _ _ => Vfalse
  | _ => Vundef

def zero_ext (nbits : Nat) (v : Val) : Val :=
  match v with
  | Vint n => Vint (I32.zero_ext nbits n)
  | _ => Vundef

def sign_ext (nbits : Nat) (v : Val) : Val :=
  match v with
  | Vint n => Vint (I32.sign_ext nbits n)
  | _ => Vundef

def singleoffloat (cfg : Config) (v : Val) : Val :=
  match v with
  | Vfloat f => Vsingle (cfg.target.to_single f)
  | _ => Vundef

def floatofsingle (cfg : Config) (v : Val) : Val :=
  match v with
  | Vsingle f => Vfloat (cfg.target.of_single f)
  | _ => Vundef

def add : Val → Val → Val
  | Vint n1, Vint n2 => Vint (I32.add n1 n2)
  | Vptr b o, Vint n | Vint n, Vptr b o => Vptr b (I32.add o n)
  | _, _ => Vundef

def sub : Val → Val → Val
  | Vint n1, Vint n2 => Vint (I32.sub n1 n2)
  | Vptr b o, Vint n => Vptr b (I32.sub o n)
  | Vptr b o, Vptr b' o' => if b = b' then Vint (I32.sub o o') else Vundef
  | _, _ => Vundef

def mul (v1 v2 : Val) : Val :=
  match v1, v2 with
  | Vint n1, Vint n2 => Vint (I32.mul n1 n2)
  | _, _ => Vundef

def mulhs (v1 v2 : Val) : Val :=
  match v1, v2 with
  | Vint n1, Vint n2 => Vint (I32.mulhs n1 n2)
  | _, _ => Vundef

def mulhu (v1 v2 : Val) : Val :=
  match v1, v2 with
  | Vint n1, Vint n2 => Vint (I32.mulhu n1 n2)
  | _, _ => Vundef

def divs (v1 v2 : Val) : Option Val :=
  match v1, v2 with
  | Vint n1, Vint n2 =>
      if I32.eq n2 I32.zero
         || (I32.eq n1 (I32.repr I32.min_signed) && I32.eq n2 I32.mone)
      then none
      else some (Vint (I32.divs n1 n2))
  | _, _ => none

def mods (v1 v2 : Val) : Option Val :=
  match v1, v2 with
  | Vint n1, Vint n2 =>
      if I32.eq n2 I32.zero
         || (I32.eq n1 (I32.repr I32.min_signed) && I32.eq n2 I32.mone)
      then none
      else some (Vint (I32.mods n1 n2))
  | _, _ => none

def divu (v1 v2 : Val) : Option Val :=
  match v1, v2 with
  | Vint n1, Vint n2 =>
      if I32.eq n2 I32.zero then none else some (Vint (I32.divu n1 n2))
  | _, _ => none

def modu (v1 v2 : Val) : Option Val :=
  match v1, v2 with
  | Vint n1, Vint n2 =>
      if I32.eq n2 I32.zero then none else some (Vint (I32.modu n1 n2))
  | _, _ => none

def add_carry (v1 v2 cin : Val) : Val :=
  match v1, v2, cin with
  | Vint n1, Vint n2, Vint c => Vint (I32.add_carry n1 n2 c)
  | _, _, _ => Vundef

def sub_overflow (v1 v2 : Val) : Val :=
  match v1, v2 with
  | Vint n1, Vint n2 => Vint (I32.sub_overflow n1 n2 I32.zero)
  | _, _ => Vundef

def negative (v : Val) : Val :=
  match v with
  | Vint n => Vint (I32.negative n)
  | _ => Vundef

def and (v1 v2 : Val) : Val :=
  match v1, v2 with
  | Vint n1, Vint n2 => Vint (I32.and n1 n2)
  | _, _ => Vundef

def or (v1 v2 : Val) : Val :=
  match v1, v2 with
  | Vint n1, Vint n2 => Vint (I32.or n1 n2)
  | _, _ => Vundef

def xor (v1 v2 : Val) : Val :=
  match v1, v2 with
  | Vint n1, Vint n2 => Vint (I32.xor n1 n2)
  | _, _ => Vundef

def shl (v1 v2 : Val) : Val :=
  match v1, v2 with
  | Vint n1, Vint n2 =>
      if I32.ltu n2 I32.iwordsize then Vint (I32.shl n1 n2) else Vundef
  | _, _ => Vundef

def shr (v1 v2 : Val) : Val :=
  match v1, v2 with
  | Vint n1, Vint n2 =>
      if I32.ltu n2 I32.iwordsize then Vint (I32.shr n1 n2) else Vundef
  | _, _ => Vundef

def shr_carry (v1 v2 : Val) : Val :=
  match v1, v2 with
  | Vint n1, Vint n2 =>
      if I32.ltu n2 I32.iwordsize then Vint (I32.shr_carry n1 n2) else Vundef
  | _, _ => Vundef

def shrx (v1 v2 : Val) : Option Val :=
  match v1, v2 with
  | Vint n1, Vint n2 =>
      if I32.ltu n2 (I32.repr 31) then some (Vint (I32.shrx n1 n2)) else none
  | _, _ => none

def shru (v1 v2 : Val) : Val :=
  match v1, v2 with
  | Vint n1, Vint n2 =>
      if I32.ltu n2 I32.iwordsize then Vint (I32.shru n1 n2) else Vundef
  | _, _ => Vundef

def rol (v1 v2 : Val) : Val :=
  match v1, v2 with
  | Vint n1, Vint n2 => Vint (I32.rol n1 n2)
  | _, _ => Vundef

def rolm (v : Val) (amount mask : Int32) : Val :=
  match v with
  | Vint n => Vint (I32.rolm n amount mask)
  | _ => Vundef

def ror (v1 v2 : Val) : Val :=
  match v1, v2 with
  | Vint n1, Vint n2 => Vint (I32.ror n1 n2)
  | _, _ => Vundef

def addf (cfg : Config) (v1 v2 : Val) : Val :=
  match v1, v2 with
  | Vfloat f1, Vfloat f2 => Vfloat (Target.fp64.add cfg.target f1 f2)
  | _, _ => Vundef

def subf (cfg : Config) (v1 v2 : Val) : Val :=
  match v1, v2 with
  | Vfloat f1, Vfloat f2 => Vfloat (Target.fp64.sub cfg.target f1 f2)
  | _, _ => Vundef

def mulf (cfg : Config) (v1 v2 : Val) : Val :=
  match v1, v2 with
  | Vfloat f1, Vfloat f2 => Vfloat (Target.fp64.mul cfg.target f1 f2)
  | _, _ => Vundef

def divf (cfg : Config) (v1 v2 : Val) : Val :=
  match v1, v2 with
  | Vfloat f1, Vfloat f2 => Vfloat (Target.fp64.div cfg.target f1 f2)
  | _, _ => Vundef

def addfs (cfg : Config) (v1 v2 : Val) : Val :=
  match v1, v2 with
  | Vsingle f1, Vsingle f2 => Vsingle (Target.fp32.add cfg.target f1 f2)
  | _, _ => Vundef

def subfs (cfg : Config) (v1 v2 : Val) : Val :=
  match v1, v2 with
  | Vsingle f1, Vsingle f2 => Vsingle (Target.fp32.sub cfg.target f1 f2)
  | _, _ => Vundef

def mulfs (cfg : Config) (v1 v2 : Val) : Val :=
  match v1, v2 with
  | Vsingle f1, Vsingle f2 => Vsingle (Target.fp32.mul cfg.target f1 f2)
  | _, _ => Vundef

def divfs (cfg : Config) (v1 v2 : Val) : Val :=
  match v1, v2 with
  | Vsingle f1, Vsingle f2 => Vsingle (Target.fp32.div cfg.target f1 f2)
  | _, _ => Vundef

/-! ### Operations on 64-bit integers -/

def longofwords (v1 v2 : Val) : Val :=
  match v1, v2 with
  | Vint n1, Vint n2 => Vlong (I64.ofwords n1 n2)
  | _, _ => Vundef

def loword (v : Val) : Val :=
  match v with
  | Vlong n => Vint (I64.loword n)
  | _ => Vundef

def hiword (v : Val) : Val :=
  match v with
  | Vlong n => Vint (I64.hiword n)
  | _ => Vundef

def weak_valid_ptr (valid_ptr : Block → Int → Bool) (b : Block) (ofs : Int) :
    Bool :=
  valid_ptr b ofs || valid_ptr b (ofs - 1)

def cmp_bool (c : Comparison) (v1 v2 : Val) : Option Bool :=
  match v1, v2 with
  | Vint n1, Vint n2 => some (I32.cmp c n1 n2)
  | _, _ => none

def cmp_different_blocks (c : Comparison) : Option Bool :=
  match c with
  | .Ceq => some false
  | .Cne => some true
  | _ => none

def cmpu_bool (valid_ptr : Block → Int → Bool) (c : Comparison)
    (v1 v2 : Val) : Option Bool :=
  match v1, v2 with
  | Vint n1, Vint n2 => some (I32.cmpu c n1 n2)
  | Vint n1, Vptr b2 ofs2 =>
      if I32.eq n1 I32.zero
              && weak_valid_ptr valid_ptr b2 (I32.unsigned ofs2)
      then cmp_different_blocks c
      else none
  | Vptr b1 ofs1, Vptr b2 ofs2 =>
      if b1 = b2 then
        if weak_valid_ptr valid_ptr b1 (I32.unsigned ofs1)
           && weak_valid_ptr valid_ptr b2 (I32.unsigned ofs2)
        then some (I32.cmpu c ofs1 ofs2)
        else none
      else
        if valid_ptr b1 (I32.unsigned ofs1)
           && valid_ptr b2 (I32.unsigned ofs2)
        then cmp_different_blocks c
        else none
  | Vptr b1 ofs1, Vint n2 =>
      if I32.eq n2 I32.zero
              && weak_valid_ptr valid_ptr b1 (I32.unsigned ofs1)
      then cmp_different_blocks c
      else none
  | _, _ => none

def cmpf_bool (c : Comparison) (v1 v2 : Val) : Option Bool :=
  match v1, v2 with
  | Vfloat f1, Vfloat f2 => some (Float.cmp c f1 f2)
  | _, _ => none

def cmpfs_bool (c : Comparison) (v1 v2 : Val) : Option Bool :=
  match v1, v2 with
  | Vsingle f1, Vsingle f2 => some (Float32'.cmp c f1 f2)
  | _, _ => none

def of_optbool (ob : Option Bool) : Val :=
  match ob with
  | some true => Vtrue
  | some false => Vfalse
  | none => Vundef

def cmp (c : Comparison) (v1 v2 : Val) : Val :=
  of_optbool (cmp_bool c v1 v2)

def cmpu (valid_ptr : Block → Int → Bool) (c : Comparison) (v1 v2 : Val) :
    Val :=
  of_optbool (cmpu_bool valid_ptr c v1 v2)

def cmpf (c : Comparison) (v1 v2 : Val) : Val :=
  of_optbool (cmpf_bool c v1 v2)

def cmpfs (c : Comparison) (v1 v2 : Val) : Val :=
  of_optbool (cmpfs_bool c v1 v2)

def offset_ptr (v : Val) (delta : Ptrofs) : Val :=
  match v with
  | Vptr b ofs => Vptr b (I32.add ofs delta)
  | _ => Vundef

/-- Values.v `Val.normalize`: normalize a value to the given type, turning
    it into `Vundef` if it does not match the type. -/
def normalize (v : Val) (ty : Typ) : Val :=
  match v, ty with
  | Vundef, _ => Vundef
  | Vint _, .Tint => v
  | Vlong _, .Tlong => v
  | Vfloat _, .Tfloat => v
  | Vsingle _, .Tsingle => v
  | Vptr _ _, .Tint => v
  | Vptr _ _, .Tany32 => v
  | Vptr _ _, .Tlong => Vundef
  | Vint _, .Tany32 => v
  | Vsingle _, .Tany32 => v
  | _, .Tany64 => v
  | _, _ => Vundef

theorem normalize_type (v : Val) (ty : Typ) : has_type (normalize v ty) ty := by
  cases v <;> cases ty <;> simp [normalize, has_type]

theorem normalize_idem (v : Val) (ty : Typ) (h : has_type v ty) :
    normalize v ty = v := by
  cases v <;> cases ty <;> simp_all [has_type, normalize]

/-- Values.v `Val.select`: select between two values based on the result of
    a comparison. -/
def select (cmp : Option Bool) (v1 v2 : Val) (ty : Typ) : Val :=
  match cmp with
  | some b => normalize (if b then v1 else v2) ty
  | none => Vundef

/-- Values.v `Val.load_result`: reflects the effect of storing a value with
    a given memory chunk, then reading it back with the same chunk. Depending
    on the chunk and the type of the value, some normalization occurs. -/
def load_result (chunk : MemoryChunk) (v : Val) : Val :=
  match chunk, v with
  | .Mbool, Vint n => norm_bool (Vint (I32.zero_ext 8 n))
  | .Mint8signed, Vint n => Vint (I32.sign_ext 8 n)
  | .Mint8unsigned, Vint n => Vint (I32.zero_ext 8 n)
  | .Mint16signed, Vint n => Vint (I32.sign_ext 16 n)
  | .Mint16unsigned, Vint n => Vint (I32.zero_ext 16 n)
  | .Mint32, Vint n => Vint n
  | .Mint32, Vptr b ofs => Vptr b ofs
  | .Mint64, Vlong n => Vlong n
  | .Mfloat32, Vsingle f => Vsingle f
  | .Mfloat64, Vfloat f => Vfloat f
  | .Many32, Vint n => Vint n
  | .Many32, Vsingle f => Vsingle f
  | .Many32, Vptr b ofs => Vptr b ofs
  | .Many64, v => v
  | _, _ => Vundef

theorem negate_cmp_bool (c : Comparison) (x y : Val) :
    cmp_bool (negateComparison c) x y = (cmp_bool c x y).map (!·) := by
  cases x <;> cases y <;> simp [cmp_bool, I32.negate_cmp]

theorem negate_cmpu_bool (vp : ValidPtr) (c : Comparison) (x y : Val) :
    cmpu_bool vp (negateComparison c) x y = (cmpu_bool vp c x y).map (!·) := by
  have hd : cmp_different_blocks (negateComparison c) = (cmp_different_blocks c).map (!·) := by
    cases c <;> rfl
  cases x <;> cases y <;> simp [cmpu_bool, I32.negate_cmpu, hd] <;>
    repeat' first | rfl | split

theorem add_int_assoc (v : Val) (n m : Int32) :
    add (add v (Vint n)) (Vint m) = add v (Vint (I32.add n m)) := by
  cases v <;> simp [add, I32.add_assoc]

theorem sub_add_neg (v : Val) (n : Int32) :
    sub v (Vint n) = add v (Vint (I32.neg n)) := by
  cases v <;> simp [add, sub, I32.sub_add_opp]

theorem sub_int_assoc (v : Val) (n m : Int32) :
    sub (sub v (Vint n)) (Vint m) = sub v (Vint (I32.add n m)) := by
  simp only [sub_add_neg, add_int_assoc, I32.neg_add_distr]

end Val
end LCC.ARM
