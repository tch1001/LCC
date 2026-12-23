/- ARM Mach on one stack block.

   Frames are parts of a block that exists before `main` starts. A call
   carries registers across the physical calling convention: a floating
   argument or result keeps its value if it has the type that the signature
   gives, and registers that the copies overwrite are lost. No step
   allocates or frees memory.

   This language stands between Mach, whose frames are separate blocks, and
   expanded assembly. -/
import LCC.ARM.Expanded
import LCC.ARM.FixupLocations
import LCC.ARM.FixupProof

namespace LCC.ARM

namespace Asmexpand

/-- Copies that do not move anything emit no code. -/
def Copy.real : Copy → Bool
  | .single f s => 2*f != s
  | .double f d => f != d
  | _ => true

/-- The registers overwritten on the way out. -/
def Copy.touches : Copy → Mreg → Bool
  | .single _ s, r => r == freg_param (s/2 : Nat)
  | .double _ d, r => r == freg_param d
  | .coreSingle i, r => r == ireg_param i
  | .coreDouble _ i, r => r == ireg_param i || r == ireg_param (i+1 : Nat)

end Asmexpand

namespace Flat
open Mach Asmexpand

/-! ## What survives a call -/

/-- `any`: every value. `single` and `double`: values of that type. -/
inductive Kind where
  | any | single | double | lost
  deriving DecidableEq, Repr, Inhabited

def Kind.filter : Kind → Val → Val
  | .any, v => v
  | .single, .Vsingle s => .Vsingle s
  | .double, .Vfloat d => .Vfloat d
  | _, _ => .Vundef

/-- The effect on a register of performing copies and their inverse. -/
def border (xs : List Copy) (r : Mreg) : Kind :=
  if xs.any (fun a => a.real && (a.touches r || a.mreg == r)) then
    match xs.find? (fun a => a.mreg == r) with
    | some a => if a.width = 1 then .single else .double
    | none => .lost
  else .any

def cross (xs : List Copy) (rs : regset) : regset := fun r => (border xs r).filter (rs r)

/-! ## States -/

/-- A frame records the signature of the call that waits for its result. -/
inductive Stack where
  | base (sp : Val)
  | frame (f : Block) (sp ra : Val) (sg : Signature) (c : Code) (rest : Stack)

def Stack.sp : Stack → Val
  | .base sp => sp
  | .frame _ sp .. => sp

def Stack.ra : Stack → Val
  | .base _ => Vnullptr
  | .frame _ _ ra .. => ra

inductive State where
  | State (s : Stack) (f : Block) (sp : Val) (c : Code) (rs : regset) (m : Mem)
  | Call (s : Stack) (f : Block) (rs : regset) (m : Mem)
  | Return (s : Stack) (sg : Signature) (rs : regset) (m : Mem)

/-- Instructions that stay in the function. Of its caller they only see
    the stack pointer. -/
def plain : Instruction → Bool
  | .Mcall .. | .Mtailcall .. | .Mbuiltin .. | .Mreturn => false
  | _ => true

/-- The copies for a call do not overwrite the address of the function. -/
def clear (sg : Signature) (cfg : Config) : Sum Mreg Ident → Prop
  | .inl r => ∀ a ∈ argumentCopies cfg sg, a.touches r = false
  | .inr _ => True

inductive Step (cfg : Config) (ext : ExternalCall) (ra : Function → Code → Ptrofs → Prop)
    (ge : genv) : State → Trace → State → Prop where
  | plain {s f sp i c rs m c' rs' m'} (hp : plain i = true)
      (h : ∀ below, parent_sp below = s.sp →
        Mach.Step cfg ext (Asmgen.return_address_offset cfg) ge
          (.State below f sp (i :: c) rs m) [] (.State below f sp c' rs' m')) :
      Step cfg ext ra ge (.State s f sp (i :: c) rs m) [] (.State s f sp c' rs' m')
  | call {s fb sp sg ros c rs m f f' ofs}
      (addr : find_function_ptr ge ros rs = some f')
      (find : Genv.find_funct_ptr ge fb = some (.Internal f))
      (sig : ∀ fd, Genv.find_funct_ptr ge f' = some fd → funsig fd = sg)
      (free : clear sg cfg ros) (back : ra f c ofs) :
      Step cfg ext ra ge (.State s fb sp (.Mcall sg ros :: c) rs m) []
        (.Call (.frame fb sp (.Vptr fb ofs) sg c s) f' rs m)
  | tailcall {s fb sp sg ros c rs m f f'}
      (addr : find_function_ptr ge ros rs = some f')
      (find : Genv.find_funct_ptr ge fb = some (.Internal f))
      (sig : ∀ fd, Genv.find_funct_ptr ge f' = some fd → funsig fd = sg)
      (free : clear sg cfg ros)
      (link : load_stack cfg m sp Tptr f.fn_link_ofs = some s.sp)
      (saved : load_stack cfg m sp Tptr f.fn_retaddr_ofs = some s.ra) :
      Step cfg ext ra ge (.State s fb sp (.Mtailcall sg ros :: c) rs m) [] (.Call s f' rs m)
  | builtin {s f sp rs m ef args res c vargs t vres m'} (hk : Expanded.kept ef = true)
      (ha : args.mapM (eval_builtin_arg cfg ge.symbols rs sp m) = some vargs)
      (call : ext ef (Genv.toSenv ge) vargs m t vres m') :
      Step cfg ext ra ge (.State s f sp (.Mbuiltin ef args res :: c) rs m) t
        (.State s f sp c (set_res res vres (undef_regs (destroyed_by_builtin ef) rs)) m')
  | ret {s fb sp c rs m f}
      (find : Genv.find_funct_ptr ge fb = some (.Internal f))
      (link : load_stack cfg m sp Tptr f.fn_link_ofs = some s.sp)
      (saved : load_stack cfg m sp Tptr f.fn_retaddr_ofs = some s.ra) :
      Step cfg ext ra ge (.State s fb sp (.Mreturn :: c) rs m) [] (.Return s f.fn_sig rs m)
  /-- The four words that a variadic function saves above its frame are not
      described here. -/
  | enter {s fb rs m f m₂ m₃ sp}
      (find : Genv.find_funct_ptr ge fb = some (.Internal f))
      (fixed : f.fn_sig.sig_cc.cc_vararg = none)
      (hsp : sp = Val.offset_ptr s.sp (I32.repr (-f.fn_stacksize)))
      (link : store_stack cfg m sp Tptr f.fn_link_ofs s.sp = some m₂)
      (saved : store_stack cfg m₂ sp Tptr f.fn_retaddr_ofs s.ra = some m₃) :
      Step cfg ext ra ge (.Call s fb rs m) []
        (.State s fb sp f.fn_code (undef_regs destroyed_at_function_entry
          (cross (argumentCopies cfg f.fn_sig) rs)) m₃)
  | external {s fb rs rs' m t ef args res m'}
      (find : Genv.find_funct_ptr ge fb = some (.External ef))
      (hrs : rs' = cross (argumentCopies cfg (ef_sig ef)) rs)
      (ha : extcall_arguments cfg rs' m s.sp (ef_sig ef) = some args)
      (call : ext ef (Genv.toSenv ge) args m t res m') :
      Step cfg ext ra ge (.Call s fb rs m) t
        (.Return s (ef_sig ef) (set_pair (loc_result cfg (ef_sig ef)) res
          (undef_caller_save_regs rs')) m')
  | resume {fb sp ra' sg sg' c s rs m} (same : resultCopies cfg sg' = resultCopies cfg sg) :
      Step cfg ext ra ge (.Return (.frame fb sp ra' sg c s) sg' rs m) []
        (.State s fb sp c (cross (resultCopies cfg sg) rs) m)

/-- `size` bytes of stack, as in `Expanded.start`. -/
inductive Initial (cfg : Config) (size : Int) (p : Mach.Program) : State → Prop where
  | intro {fb stk m m'} (mem : Genv.init_mem cfg p = some m) (stack : Mem.alloc m 0 size = (m',stk))
      (main : Genv.symbols (Genv.globalenv p) p.prog_main = some fb) :
      Initial cfg size p (.Call (.base (.Vptr stk (I32.repr size))) fb (Regmap.init .Vundef) m')

inductive Final (cfg : Config) : State → Int32 → Prop where
  | intro {sp sg rs m n} (direct : resultCopies cfg sg = []) (res : rs .R0 = .Vint n) :
      Final cfg (.Return (.base sp) sg rs m) n

def common_step (cfg : Config) (ext : ExternalCall) (ra : Function → Code → Ptrofs → Prop)
    (ge : genv) (s : State) (t : LCC.Trace) (s' : State) : Prop :=
  ∃ tr, Step cfg ext ra ge s tr s' ∧ Adapter.trace tr = t

def semantics (cfg : Config) (ext : ExternalCall) (ra : Function → Code → Ptrofs → Prop)
    (size : Int) (p : Mach.Program) : Smallstep.Semantics :=
  ⟨State, genv, common_step cfg ext ra, Initial cfg size p, Final cfg, Genv.globalenv p,
    Adapter.symbols p⟩

end Flat
end LCC.ARM
