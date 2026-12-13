/-
  Values.v address arithmetic and comparisons at the selected pointer width.
-/
import LCC.Target.Memory

namespace LCC.Target.Value

variable {t : Target}

def add (x y : Value t) : Value t :=
  match x, y with
  | .int a, .int b => .int (I32.add a b)
  | .ptr b d, .int n | .int n, .ptr b d =>
    if t.ptr64 then .undef else .ptr b (d + BitVec.ofInt _ (I32.unsigned n))
  | _, _ => .undef

def sub (x y : Value t) : Value t :=
  match x, y with
  | .int a, .int b => .int (I32.sub a b)
  | .ptr b d, .int n =>
    if t.ptr64 then .undef else .ptr b (d - BitVec.ofInt _ (I32.unsigned n))
  | .ptr b d, .ptr b' d' =>
    if t.ptr64 then .undef else
    if b = b' then .int (I32.repr (d - d').toNat) else .undef
  | _, _ => .undef

def addl (x y : Value t) : Value t :=
  match x, y with
  | .long a, .long b => .long (I64.add a b)
  | .ptr b d, .long n | .long n, .ptr b d =>
    if t.ptr64 then .ptr b (d + BitVec.ofInt _ (I64.unsigned n)) else .undef
  | _, _ => .undef

def subl (x y : Value t) : Value t :=
  match x, y with
  | .long a, .long b => .long (I64.sub a b)
  | .ptr b d, .long n =>
    if t.ptr64 then .ptr b (d - BitVec.ofInt _ (I64.unsigned n)) else .undef
  | .ptr b d, .ptr b' d' =>
    if !t.ptr64 then .undef else
    if b = b' then .long (I64.repr (d - d').toNat) else .undef
  | _, _ => .undef

theorem add_built (x y : Value built) : (x.add y).toVal = Val.add x.toVal y.toVal := by
  cases x <;> cases y <;> rfl

theorem sub_built (x y : Value built) : (x.sub y).toVal = Val.sub x.toVal y.toVal := by
  cases x <;> cases y <;> rfl

theorem addl_built (x y : Value built) : (x.addl y).toVal = Val.addl x.toVal y.toVal := by
  cases x <;> cases y <;> first | rfl |
    simp only [addl, toVal, Val.addl, show built.ptr64 = true from rfl, Archi.ptr64,
      ↓reduceIte, show built.pointerBits = 64 from rfl, BitVec.setWidth_eq] <;> rfl

theorem subl_built (x y : Value built) : (x.subl y).toVal = Val.subl x.toVal y.toVal := by
  cases x <;> cases y <;> first | rfl |
    simp only [subl, toVal, Val.subl, show built.ptr64 = true from rfl, Archi.ptr64,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte] <;> try rfl
  rename_i b d b' d'
  by_cases hb : b = b' <;> simp only [hb, ↓reduceIte] <;> rfl

/-- The difference between a pointer and a displacement from it is computed
    modulo the selected pointer width, including after wraparound. -/
theorem ptr_roundtrip (b : Block) (d : t.Ptrofs) (n : Int32) (h : t.ptr64 = false) :
    ((ptr b d).add (.int n)).sub (.ptr b d) = .int n := by
  have hw : t.pointerBits = 32 := by simp [pointerBits, h]
  simp only [add, sub, h, Bool.false_eq_true, ↓reduceIte]
  rw [BitVec.add_comm d, BitVec.add_sub_cancel, hw]
  exact congrArg int ((congrArg (fun x => I32.repr (I32.unsigned x))
    (I32.repr_unsigned n)).trans (I32.repr_unsigned n))

theorem ptr_roundtrip64 (b : Block) (d : t.Ptrofs) (n : Int64) (h : t.ptr64 = true) :
    ((ptr b d).addl (.long n)).subl (.ptr b d) = .long n := by
  have hw : t.pointerBits = 64 := by simp [pointerBits, h]
  simp only [addl, subl, h, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [BitVec.add_comm d, BitVec.add_sub_cancel, hw]
  exact congrArg long ((congrArg (fun x => I64.repr (I64.unsigned x))
    (I64.repr_unsigned n)).trans (I64.repr_unsigned n))

private def cmpOffset {n : Nat} (c : Comparison) (x y : BitVec n) : Bool :=
  match c with
  | .Ceq => x == y
  | .Cne => !(x == y)
  | .Clt => BitVec.ult x y
  | .Cle => !(BitVec.ult y x)
  | .Cgt => BitVec.ult y x
  | .Cge => !(BitVec.ult x y)

private def ptrCmp (valid : Block → Int → Bool) (c : Comparison)
    (b : Block) (d : t.Ptrofs) (b' : Block) (d' : t.Ptrofs) : Option Bool :=
  if b = b' then
    if Val.weak_valid_ptr valid b d.toNat && Val.weak_valid_ptr valid b' d'.toNat
    then some (cmpOffset c d d') else none
  else if valid b d.toNat && valid b' d'.toNat then Val.cmp_different_blocks c
  else none

def cmpu_bool (valid : Block → Int → Bool) (c : Comparison) (x y : Value t) : Option Bool :=
  match x, y with
  | .int a, .int b => some (I32.cmpu c a b)
  | .ptr b d, .int n | .int n, .ptr b d =>
    if t.ptr64 then none
    else if I32.eq n I32.zero && Val.weak_valid_ptr valid b d.toNat
    then Val.cmp_different_blocks c else none
  | .ptr b d, .ptr b' d' =>
    if t.ptr64 then none else ptrCmp valid c b d b' d'
  | _, _ => none

def cmplu_bool (valid : Block → Int → Bool) (c : Comparison) (x y : Value t) : Option Bool :=
  match x, y with
  | .long a, .long b => some (I64.cmpu c a b)
  | .ptr b d, .long n | .long n, .ptr b d =>
    if !t.ptr64 then none
    else if I64.eq n I64.zero && Val.weak_valid_ptr valid b d.toNat
    then Val.cmp_different_blocks c else none
  | .ptr b d, .ptr b' d' =>
    if !t.ptr64 then none else ptrCmp valid c b d b' d'
  | _, _ => none

theorem cmpu_built (valid : Block → Int → Bool) (c : Comparison) (x y : Value built) :
    x.cmpu_bool valid c y = Val.cmpu_bool valid c x.toVal y.toVal := by
  cases x <;> cases y <;> rfl

theorem cmplu_built (valid : Block → Int → Bool) (c : Comparison) (x y : Value built) :
    x.cmplu_bool valid c y = Val.cmplu_bool valid c x.toVal y.toVal := by
  cases x <;> cases y <;> first | rfl |
    simp only [cmplu_bool, ptrCmp, Val.cmplu_bool, toVal, show built.ptr64 = true from rfl,
      Archi.ptr64, Bool.not_true, Bool.false_eq_true, ↓reduceIte] <;> cases c <;> rfl

end LCC.Target.Value
