/- ARM32 operational semantics for register-allocated Linear. -/
import LCC.ARM.Passing
import LCC.ARM.Smallstep

namespace LCC.ARM

namespace LTL

abbrev locset := Locmap.t

/-- `LTL.call_regs`: construct the callee's entry location set. -/
def call_regs (caller : locset) : locset
  | .R r => caller (.R r)
  | .S .Local _ _ => .Vundef
  | .S .Incoming ofs ty => caller (.S .Outgoing ofs ty)
  | .S .Outgoing _ _ => .Vundef

/-- `LTL.return_regs`: merge the caller and callee location sets on return. -/
def return_regs (caller callee : locset) : locset
  | .R r => if is_callee_save r then caller (.R r) else callee (.R r)
  | .S .Outgoing _ _ => .Vundef
  | .S sl ofs ty => caller (.S sl ofs ty)

/-- `LTL.undef_caller_save_regs`: model registers and outgoing slots
    unpredictably clobbered by an external call. -/
def undef_caller_save_regs (ls : locset) : locset
  | .R r => if is_callee_save r then ls (.R r) else .Vundef
  | .S .Outgoing _ _ => .Vundef
  | .S sl ofs ty => ls (.S sl ofs ty)

/-- `LTL.reglist`. -/
def reglist (rs : locset) (rl : List Mreg) : List Val :=
  rl.map fun r => rs (.R r)

/-- `LTL.undef_regs`. -/
def undef_regs : List Mreg → locset → locset
  | [], rs => rs
  | r :: rl, rs => Locmap.set (.R r) .Vundef (undef_regs rl rs)

/-- `LTL.destroyed_by_getstack`. -/
def destroyed_by_getstack : Slot → List Mreg
  | .Incoming => [temp_for_parent_frame]
  | _ => []

end LTL

namespace Linear

abbrev locset := Locmap.t
abbrev genv := Genv Fundef

def find_function (ge : genv) (ros : Sum Mreg Ident) (rs : locset) : Option Fundef := do
  let b ← match ros with
    | .inl r =>
      match rs (.R r) with
      | .Vptr b ofs => if I32.eq ofs I32.zero then some b else none
      | _ => none
    | .inr id => ge.symbols id
  ge.find_funct_ptr b

/-- `Linear.stackframe`. -/
inductive Stackframe : Type where
  | Stackframe (f : Function) (sp : Val) (rs : locset) (c : Code)

/-- `Linear.state`. -/
inductive State : Type where
  | State (stack : List Stackframe) (f : Function) (sp : Val) (c : Code)
      (rs : locset) (m : Mem)
  | Callstate (stack : List Stackframe) (f : Fundef) (rs : locset) (m : Mem)
  | Returnstate (stack : List Stackframe) (rs : locset) (m : Mem)

/-- `Linear.parent_locset`. -/
def parent_locset : List Stackframe → locset
  | [] => Locmap.init .Vundef
  | .Stackframe _ _ rs _ :: _ => rs

/-! ## Small-step semantics -/

/-- `Linear.step`. -/
inductive Step [Passing] (cfg : Config) (ext : ExternalCall) (ge : genv) : State → Trace → State → Prop where
  | exec_Lgetstack (s f sp sl ofs ty dst c rs m rs')
      (hrs : rs' = Locmap.set (.R dst) (rs (.S sl ofs ty))
        (LTL.undef_regs (LTL.destroyed_by_getstack sl) rs)) :
      Step cfg ext ge (.State s f sp (.Lgetstack sl ofs ty dst :: c) rs m) []
        (.State s f sp c rs' m)
  | exec_Lsetstack (s f sp src sl ofs ty c rs m rs')
      (hrs : rs' = Locmap.set (.S sl ofs ty) (rs (.R src))
        (LTL.undef_regs (destroyed_by_setstack ty) rs)) :
      Step cfg ext ge (.State s f sp (.Lsetstack src sl ofs ty :: c) rs m) []
        (.State s f sp c rs' m)
  | exec_Lop (s f sp op args res c rs m v rs')
      (heval : eval_operation cfg ge.symbols sp op (LTL.reglist rs args) (Mem.valid_pointer m) = some v)
      (hrs : rs' = Locmap.set (.R res) v
        (LTL.undef_regs (destroyed_by_op cfg op) rs)) :
      Step cfg ext ge (.State s f sp (.Lop op args res :: c) rs m) []
        (.State s f sp c rs' m)
  | exec_Lload (s f sp chunk addr args dst c rs m a v rs')
      (haddr : eval_addressing sp addr (LTL.reglist rs args) = some a)
      (hload : Memory.loadv cfg chunk m a = some v)
      (hrs : rs' = Locmap.set (.R dst) v
        (LTL.undef_regs (destroyed_by_load chunk addr) rs)) :
      Step cfg ext ge (.State s f sp (.Lload chunk addr args dst :: c) rs m) []
        (.State s f sp c rs' m)
  | exec_Lstore (s f sp chunk addr args src c rs m m' a rs')
      (haddr : eval_addressing sp addr (LTL.reglist rs args) = some a)
      (hstore : Memory.storev cfg chunk m a (rs (.R src)) = some m')
      (hrs : rs' = LTL.undef_regs (destroyed_by_store chunk addr) rs) :
      Step cfg ext ge (.State s f sp (.Lstore chunk addr args src :: c) rs m) []
        (.State s f sp c rs' m')
  | exec_Lcall (s f sp sig ros c rs m fd)
      (hfind : find_function ge ros rs = some fd)
      (hsig : sig = funsig fd) :
      Step cfg ext ge (.State s f sp (.Lcall sig ros :: c) rs m) []
        (.Callstate (.Stackframe f sp rs c :: s) fd rs m)
  | exec_Ltailcall (s f stackBlock sig ros c rs m rs' fd m')
      (hrs : rs' = LTL.return_regs (parent_locset s) rs)
      (hfind : find_function ge ros rs' = some fd)
      (hsig : sig = funsig fd)
      (hfree : Mem.free m stackBlock 0 f.fn_stacksize = some m') :
      Step cfg ext ge
        (.State s f (.Vptr stackBlock I32.zero) (.Ltailcall sig ros :: c) rs m)
        [] (.Callstate s fd rs' m')
  | exec_Lbuiltin (s f sp rs m ef args res c vargs t vres rs' m')
      (hargs : args.mapM (eval_builtin_arg cfg ge.symbols rs sp m) = some vargs)
      (hext : ext ef (Genv.toSenv ge) vargs m t vres m')
      (hrs : rs' = Locmap.setres res vres
        (LTL.undef_regs (destroyed_by_builtin ef) rs)) :
      Step cfg ext ge (.State s f sp (.Lbuiltin ef args res :: c) rs m) t
        (.State s f sp c rs' m')
  | exec_Llabel (s f sp lbl c rs m) :
      Step cfg ext ge (.State s f sp (.Llabel lbl :: c) rs m) []
        (.State s f sp c rs m)
  | exec_Lgoto (s f sp lbl c rs m c')
      (hfind : find_label lbl f.fn_code = some c') :
      Step cfg ext ge (.State s f sp (.Lgoto lbl :: c) rs m) []
        (.State s f sp c' rs m)
  | exec_Lcond_true (s f sp cond args lbl c rs m rs' c')
      (heval : eval_condition cond (LTL.reglist rs args) (Mem.valid_pointer m) = some true)
      (hrs : rs' = LTL.undef_regs (destroyed_by_cond cond) rs)
      (hfind : find_label lbl f.fn_code = some c') :
      Step cfg ext ge (.State s f sp (.Lcond cond args lbl :: c) rs m) []
        (.State s f sp c' rs' m)
  | exec_Lcond_false (s f sp cond args lbl c rs m rs')
      (heval : eval_condition cond (LTL.reglist rs args) (Mem.valid_pointer m) = some false)
      (hrs : rs' = LTL.undef_regs (destroyed_by_cond cond) rs) :
      Step cfg ext ge (.State s f sp (.Lcond cond args lbl :: c) rs m) []
        (.State s f sp c rs' m)
  | exec_Ljumptable (s f sp arg table c rs m n lbl c' rs')
      (harg : rs (.R arg) = .Vint n)
      (hnth : table[n.toNat]? = some lbl)
      (hfind : find_label lbl f.fn_code = some c')
      (hrs : rs' = LTL.undef_regs destroyed_by_jumptable rs) :
      Step cfg ext ge (.State s f sp (.Ljumptable arg table :: c) rs m) []
        (.State s f sp c' rs' m)
  | exec_Lreturn (s f stackBlock c rs m m')
      (hfree : Mem.free m stackBlock 0 f.fn_stacksize = some m') :
      Step cfg ext ge (.State s f (.Vptr stackBlock I32.zero) (.Lreturn :: c) rs m) []
        (.Returnstate s (Passing.resultLocs f.fn_sig (LTL.return_regs (parent_locset s) rs)) m')
  | exec_function_internal (s f rs m rs' m' stackBlock)
      (halloc : Mem.alloc m 0 f.fn_stacksize = (m', stackBlock))
      (hrs : rs' = LTL.undef_regs destroyed_at_function_entry
        (LTL.call_regs (Passing.argLocs f.fn_sig rs))) :
      Step cfg ext ge (.Callstate s (.Internal f) rs m) []
        (.State s f (.Vptr stackBlock I32.zero) f.fn_code rs' m')
  | exec_function_external (s ef args result rs₁ rs₂ m t m')
      (hargs : args = (loc_arguments cfg (ef_sig ef)).map
        (fun p => Locmap.getpair p (Passing.argLocs (ef_sig ef) rs₁)))
      (hext : ext ef (Genv.toSenv ge) args m t result m')
      (hrs : rs₂ = Passing.resultLocs (ef_sig ef) (Locmap.setpair (loc_result cfg (ef_sig ef)) result
        (LTL.undef_caller_save_regs (Passing.argLocs (ef_sig ef) rs₁)))) :
      Step cfg ext ge (.Callstate s (.External ef) rs₁ m) t
        (.Returnstate s rs₂ m')
  | exec_return (s f sp rs₀ c rs m) :
      Step cfg ext ge (.Returnstate (.Stackframe f sp rs₀ c :: s) rs m) []
        (.State s f sp c rs m)

/-! ## Whole-Program semantics -/

/-- `Linear.initial_state`. -/
inductive InitialState (cfg : Config) (p : Program) : State → Prop where
  | initial_state_intro (b f m₀)
      (hmem : Genv.init_mem cfg p = some m₀)
      (hsymbol : (Genv.globalenv p).symbols p.prog_main = some b)
      (hfun : Genv.find_funct_ptr (Genv.globalenv p) b = some f)
      (hsig : funsig f = signature_main) :
      InitialState cfg p (.Callstate [] f (Locmap.init .Vundef) m₀)

/-- `Linear.final_state`. -/
inductive FinalState (cfg : Config) : State → Int32 → Prop where
  | final_state_intro (rs : locset) (m : Mem) (result : Int32)
      (hresult : Locmap.getpair (map_rpair Loc.R (loc_result cfg signature_main)) rs =
        .Vint result) :
      FinalState cfg (.Returnstate [] rs m) result

def common_step [Passing] (cfg : Config) (ext : ExternalCall) (ge : genv)
    (s : State) (t : LCC.Trace) (s' : State) : Prop :=
  ∃ tr, Step cfg ext ge s tr s' ∧ Adapter.trace tr = t

def semantics [Passing] (cfg : Config) (ext : ExternalCall) (p : Program) : Smallstep.Semantics :=
  ⟨State,genv,common_step cfg ext,InitialState cfg p,FinalState cfg,
    Genv.globalenv p,Adapter.symbols p⟩

end Linear
end LCC.ARM
