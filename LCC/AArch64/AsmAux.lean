/- AArch64 instruction semantics, following aarch64/Asm.v. -/
import LCC.AArch64.AsmMove
import LCC.AArch64.Floats
import LCC.Common.Switch

namespace LCC.AArch64.Asm

/-- Explicit linker interface for ADRP with ADD or a memory access. -/
structure Relocation where
  low : Genv → Ident → Ptrofs → Val
  high : Genv → Ident → Ptrofs → Val
  high_low : ∀ ge id ofs, Val.addl (high ge id ofs) (low ge id ofs) =
    LCC.Genv.symbol_address ge id ofs

/-- Decompose abstract symbol addresses for any low-offset assignment.
    The input may depend on the symbol as well as its addend. -/
def Relocation.ofLow (lo : Genv → Ident → Ptrofs → Int64) : Relocation where
  low ge id ofs := .Vlong (lo ge id ofs)
  high ge id ofs := LCC.Genv.symbol_address ge id
    (POfs.sub ofs (POfs.of_int64 (lo ge id ofs)))
  high_low ge id ofs := by
    rw [← LCC.Genv.shift_symbol_address_64 _ _ _ _ rfl]
    simp only [POfs.add, POfs.sub, I64.add, I64.sub, BitVec.sub_add_cancel]

def find_instr (pos : Int) (c : Code) := list_nth_z c pos

def is_label (lbl : Label) : Instruction → Bool
  | .Plabel l => lbl == l
  | _ => false

theorem is_label_correct (lbl : Label) (i : Instruction) :
    is_label lbl i = true ↔ i = .Plabel lbl := by
  cases i <;> first | exact iff_of_false (by decide) (by simp) | simp [is_label] <;> exact eq_comm

def label_pos (lbl : Label) (pos : Int) : Code → Option Int
  | [] => none
  | i :: c => if is_label lbl i then some (pos + 1) else label_pos lbl (pos + 1) c

inductive Outcome where
  | Next (rs : Regset) (m : Mem)
  | Stuck

def goto_label (f : Function) (lbl : Label) (rs : Regset) (m : Mem) : Outcome :=
  match label_pos lbl 0 f.fn_code, rs .PC with
  | some pos, .Vptr b _ => .Next (set rs .PC (.Vptr b (POfs.repr pos))) m
  | _, _ => .Stuck

def flag (rs : Regset) (c : Crbit) : Option Int32 :=
  match rs (.CR c) with
  | .Vint v => some v
  | _ => none

def eval_testcond (c : Testcond) (rs : Regset) : Option Bool := do
  match c with
  | .TCeq => return (← flag rs .CZ) == 1
  | .TCne => return (← flag rs .CZ) == 0
  | .TClo => return (← flag rs .CC) == 0
  | .TCls => return (← flag rs .CC) == 0 || (← flag rs .CZ) == 1
  | .TChs => return (← flag rs .CC) == 1
  | .TChi => return (← flag rs .CC) == 1 && (← flag rs .CZ) == 0
  | .TClt => return I32.xor (← flag rs .CV) (← flag rs .CN) == 1
  | .TCle => return I32.xor (← flag rs .CV) (← flag rs .CN) == 1 || (← flag rs .CZ) == 1
  | .TCge => return I32.xor (← flag rs .CV) (← flag rs .CN) == 0
  | .TCgt => return I32.xor (← flag rs .CV) (← flag rs .CN) == 0 && (← flag rs .CZ) == 0
  | .TCpl => return (← flag rs .CN) == 0
  | .TCmi => return (← flag rs .CN) == 1

def eval_testzero (sz : Isize) (v : Val) (m : Mem) : Option Bool :=
  match sz with
  | .W => Val.cmpu_bool (Mem.valid_pointer m) .Ceq v (.Vint 0)
  | .X => Val.cmplu_bool (Mem.valid_pointer m) .Ceq v (.Vlong 0)

def eval_testbit (sz : Isize) (v : Val) (n : Int32) : Option Bool :=
  match sz with
  | .W => Val.cmp_bool .Cne (Val.and v (.Vint (I32.shl 1 n))) (.Vint 0)
  | .X => Val.cmpl_bool .Cne (Val.andl v (.Vlong (I64.shl' 1 n))) (.Vlong 0)

def eval_addressing (rel : Relocation) (ge : Genv) (a : Addressing) (rs : Regset) : Val :=
  let base := fun r => rs (preg_of_iregsp r)
  match a with
  | .ADimm b n => Val.addl (base b) (.Vlong n)
  | .ADreg b r => Val.addl (base b) (rs (.IR r))
  | .ADlsl b r n => Val.addl (base b) (Val.shll (rs (.IR r)) (.Vint n))
  | .ADsxt b r n => Val.addl (base b) (Val.shll (Val.longofint (rs (.IR r))) (.Vint n))
  | .ADuxt b r n => Val.addl (base b) (Val.shll (Val.longofintu (rs (.IR r))) (.Vint n))
  | .ADadr b id ofs => Val.addl (base b) (rel.low ge id ofs)
  | .ADpostincr .. | .ADpreincr .. => .Vundef

def exec_load (rel : Relocation) (ge : Genv) (chunk : MemoryChunk) (transf : Val → Val)
    (a : Addressing) (r : Preg) (rs : Regset) (m : Mem) : Outcome :=
  match Mem.loadv chunk m (eval_addressing rel ge a rs) with
  | none => .Stuck
  | some v => .Next (write rs r (transf v)) m

def exec_store (rel : Relocation) (ge : Genv) (chunk : MemoryChunk)
    (a : Addressing) (v : Val) (rs : Regset) (m : Mem) : Outcome :=
  match Mem.storev chunk m (eval_addressing rel ge a rs) v with
  | none => .Stuck
  | some m' => .Next (nextinstr rs) m'

def set_flags (rs : Regset) (n z c v : Val) : Regset
  | .CR .CN => n
  | .CR .CZ => z
  | .CR .CC => c
  | .CR .CV => v
  | p => rs p

def compare_int (rs : Regset) (v1 v2 : Val) (m : Mem) :=
  set_flags rs (Val.negative (Val.sub v1 v2))
    (Val.cmpu (Mem.valid_pointer m) .Ceq v1 v2)
    (Val.cmpu (Mem.valid_pointer m) .Cge v1 v2)
    (Val.sub_overflow v1 v2)

def compare_long (rs : Regset) (v1 v2 : Val) (m : Mem) :=
  set_flags rs (Val.negativel (Val.subl v1 v2))
    (Val.maketotal (Val.cmplu (Mem.valid_pointer m) .Ceq v1 v2))
    (Val.maketotal (Val.cmplu (Mem.valid_pointer m) .Cge v1 v2))
    (Val.subl_overflow v1 v2)

/-- The integer comparisons for compiled code: only the flag that is read is
    computed. -/
def compare_int_lazy (rs : Regset) (v1 v2 : Val) (m : Mem) : Regset
  | .CR .CN => Val.negative (Val.sub v1 v2)
  | .CR .CZ => Val.cmpu (Mem.valid_pointer m) .Ceq v1 v2
  | .CR .CC => Val.cmpu (Mem.valid_pointer m) .Cge v1 v2
  | .CR .CV => Val.sub_overflow v1 v2
  | r => rs r

@[csimp] theorem compare_int_eq_lazy : @compare_int = @compare_int_lazy := by
  funext rs v1 v2 m r
  rcases r with r | r | r | _ | _ <;> (try cases r) <;> rfl

def compare_long_lazy (rs : Regset) (v1 v2 : Val) (m : Mem) : Regset
  | .CR .CN => Val.negativel (Val.subl v1 v2)
  | .CR .CZ => Val.maketotal (Val.cmplu (Mem.valid_pointer m) .Ceq v1 v2)
  | .CR .CC => Val.maketotal (Val.cmplu (Mem.valid_pointer m) .Cge v1 v2)
  | .CR .CV => Val.subl_overflow v1 v2
  | r => rs r

@[csimp] theorem compare_long_eq_lazy : @compare_long = @compare_long_lazy := by
  funext rs v1 v2 m r
  rcases r with r | r | r | _ | _ <;> (try cases r) <;> rfl

def compare_float (rs : Regset) (v1 v2 : Val) :=
  match v1, v2 with
  | .Vfloat x, .Vfloat y => set_flags rs (Val.of_bool (Float.cmp .Clt x y))
      (Val.of_bool (Float.cmp .Ceq x y)) (Val.of_bool (!Float.cmp .Clt x y))
      (Val.of_bool (!Float.ordered x y))
  | _, _ => undef_flags rs

def compare_single (rs : Regset) (v1 v2 : Val) :=
  match v1, v2 with
  | .Vsingle x, .Vsingle y => set_flags rs (Val.of_bool (Float32'.cmp .Clt x y))
      (Val.of_bool (Float32'.cmp .Ceq x y)) (Val.of_bool (!Float32'.cmp .Clt x y))
      (Val.of_bool (!Float32'.ordered x y))
  | _, _ => undef_flags rs

def eval_shift_op_int (v : Val) : ShiftOp → Val
  | .SOnone => v
  | .SOlsl n => Val.shl v (.Vint n)
  | .SOlsr n => Val.shru v (.Vint n)
  | .SOasr n => Val.shr v (.Vint n)
  | .SOror n => Val.ror v (.Vint n)

def eval_shift_op_long (v : Val) : ShiftOp → Val
  | .SOnone => v
  | .SOlsl n => Val.shll v (.Vint n)
  | .SOlsr n => Val.shrlu v (.Vint n)
  | .SOasr n => Val.shrl v (.Vint n)
  | .SOror n => Val.rorl v (.Vint n)

def eval_extend (v : Val) : ExtendOp → Val
  | .EOsxtb n => Val.shll (Val.longofint (Val.sign_ext 8 v)) (.Vint n)
  | .EOsxth n => Val.shll (Val.longofint (Val.sign_ext 16 v)) (.Vint n)
  | .EOsxtw n => Val.shll (Val.longofint v) (.Vint n)
  | .EOuxtb n => Val.shll (Val.longofintu (Val.zero_ext 8 v)) (.Vint n)
  | .EOuxth n => Val.shll (Val.longofintu (Val.zero_ext 16 v)) (.Vint n)
  | .EOuxtw n => Val.shll (Val.longofintu v) (.Vint n)
  | .EOuxtx n => Val.shll v (.Vint n)

def float32_of_bits : Val → Val
  | .Vint n => .Vsingle (Float32'.of_bits n)
  | _ => .Vundef

def float64_of_bits : Val → Val
  | .Vlong n => .Vfloat (Float.of_bits n)
  | _ => .Vundef

def branch (f : Function) (lbl : Label) (rs : Regset) (m : Mem)
    (yes : Bool) (test : Option Bool) : Outcome :=
  match test with
  | none => .Stuck
  | some b => if b = yes then goto_label f lbl rs m else .Next (nextinstr rs) m

def select (c : Testcond) (rs : Regset) (v1 v2 : Val) : Val :=
  match eval_testcond c rs with
  | some true => v1
  | some false => v2
  | none => .Vundef

/-- Staging the two stores keeps allocation and each possible fault separate. -/
def frame_result (rs : Regset) (sp : Val) : Option Mem → Outcome
  | none => .Stuck
  | some m =>
    let rs' := set (set rs (.IR .X15) (rs .SP)) .SP sp
    .Next (write rs' (.IR .X16) .Vundef) m

def frame_save_ra (rs : Regset) (sp : Val) (ra : Ptrofs) : Option Mem → Outcome
  | none => .Stuck
  | some m =>
    frame_result rs sp (Mem.storev .Mint64 m (Val.offset_ptr sp ra) (rs (.IR .X30)))

def frame_save_sp (rs : Regset) (link ra : Ptrofs) (alloc : Mem × Block) : Outcome :=
  let sp := Val.Vptr alloc.2 POfs.zero
  frame_save_ra rs sp ra (Mem.storev .Mint64 alloc.1 (Val.offset_ptr sp link) (rs .SP))

def allocframe (rs : Regset) (m : Mem) (sz : Int) (link ra : Ptrofs) : Outcome :=
  frame_save_sp rs link ra (Mem.alloc m 0 sz)

def freeframe (rs : Regset) (m : Mem) (sz : Int) (link : Ptrofs) : Outcome :=
  match Mem.loadv .Mint64 m (Val.offset_ptr (rs .SP) link), rs .SP with
  | some v, .Vptr stk _ =>
    match Mem.free m stk 0 sz with
    | none => .Stuck
    | some m' => .Next (write (set rs .SP v) (.IR .X16) .Vundef) m'
  | _, _ => .Stuck

end LCC.AArch64.Asm
