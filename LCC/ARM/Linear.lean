/- CompCert backend/Linear.v and backend/Lineartyping.v with ARM words,
   stack locations and ABI selection. -/
import LCC.ARM.Mach

namespace LCC.ARM

def params_of_builtin_arg {A : Type u} : BuiltinArg A → List A
  | .BA x => [x]
  | .BA_splitlong hi lo | .BA_addptr hi lo =>
    params_of_builtin_arg hi ++ params_of_builtin_arg lo
  | _ => []

def params_of_builtin_args {A : Type u} (args : List (BuiltinArg A)) :=
  args.flatMap params_of_builtin_arg

namespace Linear

/-- `Linear.Label`. -/
abbrev Label := Pos

/-- `Linear.instruction`. -/
inductive Instruction : Type where
  | Lgetstack (sl : Slot) (ofs : Int) (ty : Typ) (dst : Mreg)
  | Lsetstack (src : Mreg) (sl : Slot) (ofs : Int) (ty : Typ)
  | Lop (op : Operation) (args : List Mreg) (res : Mreg)
  | Lload (chunk : MemoryChunk) (addr : Addressing) (args : List Mreg)
      (dst : Mreg)
  | Lstore (chunk : MemoryChunk) (addr : Addressing) (args : List Mreg)
      (src : Mreg)
  | Lcall (sig : Signature) (ros : Sum Mreg Ident)
  | Ltailcall (sig : Signature) (ros : Sum Mreg Ident)
  | Lbuiltin (ef : ExternalFunction) (args : List (BuiltinArg Loc))
      (res : BuiltinRes Mreg)
  | Llabel (lbl : Label)
  | Lgoto (lbl : Label)
  | Lcond (cond : Condition) (args : List Mreg) (lbl : Label)
  | Ljumptable (arg : Mreg) (table : List Label)
  | Lreturn
  deriving Repr, DecidableEq

/-- `Linear.Code`. -/
abbrev Code := List Instruction

/-- `Linear.function`. -/
structure Function : Type where
  fn_sig : Signature
  fn_stacksize : Int
  fn_code : Code
  deriving Repr, DecidableEq

/-- `Linear.Fundef`. -/
abbrev Fundef := LCC.Fundef Function

/-- `Linear.Program`. -/
abbrev Program := ARM.Program Fundef Unit

/-- `Linear.funsig`. -/
def funsig : Fundef → Signature
  | .Internal f => f.fn_sig
  | .External ef => ef_sig ef

/-! ## Labels -/

/-- `Linear.is_label`. -/
def is_label (lbl : Label) : Instruction → Bool
  | .Llabel lbl' => decide (lbl = lbl')
  | _ => false

/-- `Linear.is_label_correct`. -/
theorem is_label_correct (lbl : Label) (instr : Instruction) :
    if is_label lbl instr then instr = .Llabel lbl
    else instr ≠ .Llabel lbl := by
  cases instr <;> simp [is_label, eq_comm]

/-- `Linear.find_label`: Code immediately following the first matching Label. -/
def find_label (lbl : Label) : Code → Option Code
  | [] => none
  | instr :: rest =>
      if is_label lbl instr then some rest else find_label lbl rest


end Linear

namespace Lineartyping

open Linear

variable (cfg : Config)

/-! ## Executable instruction checker -/

/-- `Lineartyping.slot_valid`. -/
def slot_valid (funct : Linear.Function) (sl : Slot) (ofs : Int)
    (ty : Typ) : Bool :=
  (match sl with
   | .Local | .Outgoing => decide (0 ≤ ofs)
   | .Incoming => decide
       (.S .Incoming ofs ty ∈ regs_of_rpairs (loc_parameters cfg funct.fn_sig))) &&
  decide (typealign ty ∣ ofs)

/-- `Lineartyping.slot_writable`. -/
def slot_writable : Slot → Bool
  | .Local | .Outgoing => true
  | .Incoming => false

/-- `Lineartyping.loc_valid`. -/
def loc_valid (funct : Linear.Function) : Loc → Bool
  | .R _ => true
  | .S .Local ofs ty => slot_valid cfg funct .Local ofs ty
  | .S _ _ _ => false

/-- `Lineartyping.wt_builtin_res`. -/
def wt_builtin_res (ty : Typ) : BuiltinRes Mreg → Bool
  | .BR r => subtype ty (mreg_type r)
  | .BR_none => true
  | .BR_splitlong hi lo =>
      wt_builtin_res .Tint hi && wt_builtin_res .Tint lo

/-- `Lineartyping.wt_instr`. -/
def wt_instr (funct : Linear.Function) : Linear.Instruction → Bool
  | .Lgetstack sl ofs ty r =>
      subtype ty (mreg_type r) && slot_valid cfg funct sl ofs ty
  | .Lsetstack _ sl ofs ty =>
      slot_valid cfg funct sl ofs ty && slot_writable sl
  | .Lop op args res =>
      match is_move_operation op args with
      | some arg => subtype (mreg_type arg) (mreg_type res)
      | none => subtype (type_of_operation op).2 (mreg_type res)
  | .Lload chunk _ _ dst => subtype (type_of_chunk chunk) (mreg_type dst)
  | .Ltailcall sig _ => decide (size_arguments cfg sig = 0)
  | .Lbuiltin ef args res =>
      wt_builtin_res (proj_sig_res (ef_sig ef)) res &&
        (params_of_builtin_args args).all (loc_valid cfg funct)
  | _ => true

/-- `Lineartyping.wt_code`. -/
def wt_code (f : Linear.Function) (c : Linear.Code) : Bool :=
  c.all (wt_instr cfg f)

/-- `Lineartyping.wt_function`. -/
def wt_function (f : Linear.Function) : Bool := wt_code cfg f f.fn_code

end Lineartyping
end LCC.ARM
