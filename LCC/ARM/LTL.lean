/- CompCert backend/LTL.v for ARM: the control-flow graph of basic blocks
   over machine registers and stack slots that register allocation produces. -/
import LCC.ARM.LinearSemantics
import LCC.ARM.Transform

namespace LCC.ARM.LTL

abbrev Node := Pos

inductive Instruction : Type where
  | Lop (op : Operation) (args : List Mreg) (res : Mreg)
  | Lload (chunk : MemoryChunk) (addr : Addressing) (args : List Mreg) (dst : Mreg)
  | Lgetstack (sl : Slot) (ofs : Int) (ty : Typ) (dst : Mreg)
  | Lsetstack (src : Mreg) (sl : Slot) (ofs : Int) (ty : Typ)
  | Lstore (chunk : MemoryChunk) (addr : Addressing) (args : List Mreg) (src : Mreg)
  | Lcall (sig : Signature) (ros : Sum Mreg Ident)
  | Ltailcall (sig : Signature) (ros : Sum Mreg Ident)
  | Lbuiltin (ef : ExternalFunction) (args : List (BuiltinArg Loc)) (res : BuiltinRes Mreg)
  | Lbranch (succ : Node)
  | Lcond (cond : Condition) (args : List Mreg) (ifso ifnot : Node)
  | Ljumptable (arg : Mreg) (table : List Node)
  | Lreturn
  deriving Repr, DecidableEq

abbrev Block := List Instruction
abbrev Code := PTree.t Block

structure Function : Type where
  fn_sig : Signature
  fn_stacksize : Int
  fn_code : Code
  fn_entrypoint : Node

abbrev Fundef := LCC.Fundef Function
abbrev Program := ARM.Program Fundef Unit

def funsig : Fundef → Signature
  | .Internal f => f.fn_sig
  | .External ef => ef_sig ef

abbrev genv := Genv Fundef

inductive Stackframe : Type where
  | Stackframe (f : Function) (sp : Val) (ls : locset) (bb : Block)

inductive State : Type where
  | State (stack : List Stackframe) (f : Function) (sp : Val) (pc : Node) (ls : locset) (m : Mem)
  | Block (stack : List Stackframe) (f : Function) (sp : Val) (bb : Block) (ls : locset) (m : Mem)
  | Callstate (stack : List Stackframe) (f : Fundef) (ls : locset) (m : Mem)
  | Returnstate (stack : List Stackframe) (ls : locset) (m : Mem)

def parent_locset : List Stackframe → locset
  | [] => Locmap.init .Vundef
  | .Stackframe _ _ ls _ :: _ => ls

def find_function (ge : genv) (ros : Sum Mreg Ident) (rs : locset) : Option Fundef :=
  ge.find_callee ros fun r => rs (.R r)

/-- `LTL.step`. -/
inductive Step (cfg : Config) (ext : ExternalCall) (ge : genv) : State → Trace → State → Prop where
  | start_block (s f sp pc rs m bb) (hc : PTree.get pc f.fn_code = some bb) :
      Step cfg ext ge (.State s f sp pc rs m) [] (.Block s f sp bb rs m)
  | Lop (s f sp op args res bb rs m v)
      (ev : eval_operation cfg ge.symbols sp op (reglist rs args) (Mem.valid_pointer m) = some v) :
      Step cfg ext ge (.Block s f sp (.Lop op args res :: bb) rs m) []
        (.Block s f sp bb (Locmap.set (.R res) v (undef_regs (destroyed_by_op cfg op) rs)) m)
  | Lload (s f sp chunk addr args dst bb rs m a v)
      (ha : eval_addressing sp addr (reglist rs args) = some a)
      (ld : Memory.loadv cfg chunk m a = some v) :
      Step cfg ext ge (.Block s f sp (.Lload chunk addr args dst :: bb) rs m) []
        (.Block s f sp bb (Locmap.set (.R dst) v (undef_regs (destroyed_by_load chunk addr) rs)) m)
  | Lgetstack (s f sp sl ofs ty dst bb rs m) :
      Step cfg ext ge (.Block s f sp (.Lgetstack sl ofs ty dst :: bb) rs m) []
        (.Block s f sp bb (Locmap.set (.R dst) (rs (.S sl ofs ty))
          (undef_regs (destroyed_by_getstack sl) rs)) m)
  | Lsetstack (s f sp src sl ofs ty bb rs m) :
      Step cfg ext ge (.Block s f sp (.Lsetstack src sl ofs ty :: bb) rs m) []
        (.Block s f sp bb (Locmap.set (.S sl ofs ty) (rs (.R src))
          (undef_regs (destroyed_by_setstack ty) rs)) m)
  | Lstore (s f sp chunk addr args src bb rs m a m')
      (ha : eval_addressing sp addr (reglist rs args) = some a)
      (st : Memory.storev cfg chunk m a (rs (.R src)) = some m') :
      Step cfg ext ge (.Block s f sp (.Lstore chunk addr args src :: bb) rs m) []
        (.Block s f sp bb (undef_regs (destroyed_by_store chunk addr) rs) m')
  | Lcall (s f sp ros bb rs m fd) (hf : find_function ge ros rs = some fd) :
      Step cfg ext ge (.Block s f sp (.Lcall (funsig fd) ros :: bb) rs m) []
        (.Callstate (.Stackframe f sp rs bb :: s) fd rs m)
  | Ltailcall (s f stk ros bb rs m fd m')
      (hf : find_function ge ros (return_regs (parent_locset s) rs) = some fd)
      (free : Mem.free m stk 0 f.fn_stacksize = some m') :
      Step cfg ext ge (.Block s f (.Vptr stk I32.zero) (.Ltailcall (funsig fd) ros :: bb) rs m) []
        (.Callstate s fd (return_regs (parent_locset s) rs) m')
  | Lbuiltin (s f sp ef args res bb rs m vargs t vres m')
      (ha : args.mapM (eval_builtin_arg cfg ge.symbols rs sp m) = some vargs)
      (call : ext ef ge.toSenv vargs m t vres m') :
      Step cfg ext ge (.Block s f sp (.Lbuiltin ef args res :: bb) rs m) t
        (.Block s f sp bb (Locmap.setres res vres (undef_regs (destroyed_by_builtin ef) rs)) m')
  | Lbranch (s f sp pc bb rs m) :
      Step cfg ext ge (.Block s f sp (.Lbranch pc :: bb) rs m) [] (.State s f sp pc rs m)
  | Lcond (s f sp cond args pc₁ pc₂ bb rs m b)
      (ev : eval_condition cond (reglist rs args) (Mem.valid_pointer m) = some b) :
      Step cfg ext ge (.Block s f sp (.Lcond cond args pc₁ pc₂ :: bb) rs m) []
        (.State s f sp (if b then pc₁ else pc₂) (undef_regs (destroyed_by_cond cond) rs) m)
  | Ljumptable (s f sp arg table bb rs m n pc) (ha : rs (.R arg) = .Vint n)
      (hn : table[n.toNat]? = some pc) :
      Step cfg ext ge (.Block s f sp (.Ljumptable arg table :: bb) rs m) []
        (.State s f sp pc (undef_regs destroyed_by_jumptable rs) m)
  | Lreturn (s f stk bb rs m m') (free : Mem.free m stk 0 f.fn_stacksize = some m') :
      Step cfg ext ge (.Block s f (.Vptr stk I32.zero) (.Lreturn :: bb) rs m) []
        (.Returnstate s (return_regs (parent_locset s) rs) m')
  | function_internal (s f rs m m' stk) (al : Mem.alloc m 0 f.fn_stacksize = (m',stk)) :
      Step cfg ext ge (.Callstate s (.Internal f) rs m) []
        (.State s f (.Vptr stk I32.zero) f.fn_entrypoint
          (undef_regs destroyed_at_function_entry (call_regs rs)) m')
  | function_external (s ef t v rs m m')
      (call : ext ef ge.toSenv ((loc_arguments cfg (ef_sig ef)).map fun p => Locmap.getpair p rs)
        m t v m') :
      Step cfg ext ge (.Callstate s (.External ef) rs m) t
        (.Returnstate s (Locmap.setpair (loc_result cfg (ef_sig ef)) v (undef_caller_save_regs rs)) m')
  | return (s f sp rs₀ bb rs m) :
      Step cfg ext ge (.Returnstate (.Stackframe f sp rs₀ bb :: s) rs m) [] (.Block s f sp bb rs m)

inductive InitialState (cfg : Config) (p : Program) : State → Prop where
  | intro (b f m) (hm : Genv.init_mem cfg p = some m)
      (hs : (Genv.globalenv p).symbols p.prog_main = some b)
      (hf : (Genv.globalenv p).find_funct_ptr b = some f) (sig : funsig f = signature_main) :
      InitialState cfg p (.Callstate [] f (Locmap.init .Vundef) m)

inductive FinalState (cfg : Config) : State → Int32 → Prop where
  | intro (rs : locset) (m : Mem) (n : Int32)
      (h : Locmap.getpair (map_rpair Loc.R (loc_result cfg signature_main)) rs = .Vint n) :
      FinalState cfg (.Returnstate [] rs m) n

def common_step (cfg : Config) (ext : ExternalCall) (ge : genv) (s : State) (t : LCC.Trace)
    (s' : State) : Prop := ∃ tr, Step cfg ext ge s tr s' ∧ Adapter.trace tr = t

def semantics (cfg : Config) (ext : ExternalCall) (p : Program) : Smallstep.Semantics :=
  ⟨State,genv,common_step cfg ext,InitialState cfg p,FinalState cfg,Genv.globalenv p,Adapter.symbols p⟩

/-- `LTL.successors_block`. -/
def successors_block : Block → List Node
  | [] => []
  | .Ltailcall _ _ :: _ => []
  | .Lbranch s :: _ => [s]
  | .Lcond _ _ ifso ifnot :: _ => [ifso,ifnot]
  | .Ljumptable _ table :: _ => table
  | .Lreturn :: _ => []
  | _ :: bb => successors_block bb

end LCC.ARM.LTL

namespace LCC.ARM

theorem Linear.find_function_eq (ge : Linear.genv) (ros : Sum Mreg Ident) (rs : locset) :
    Linear.find_function ge ros rs = ge.find_callee ros fun r => rs (.R r) := by
  unfold Linear.find_function Genv.find_callee callee_block
  cases ros with
  | inr id => rfl
  | inl r =>
    cases h : rs (.R r) <;> simp only [h] <;> try rfl
    split <;> rfl

end LCC.ARM
