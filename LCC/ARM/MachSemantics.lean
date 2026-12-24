/- CompCert backend/Mach.v small steps instantiated with the ARM operations,
   register file, argument layout, symbol environment and pointer memory. -/
import LCC.ARM.AsmSemantics
import LCC.ARM.Passing

namespace LCC.ARM.Mach

abbrev genv := Genv Fundef

/-- `Mach.load_stack`. -/
def load_stack (cfg : Config) (m : Mem) (sp : Val) (ty : Typ) (ofs : Ptrofs) : Option Val :=
  Memory.loadv cfg (chunk_of_type ty) m (Val.offset_ptr sp ofs)

/-- `Mach.store_stack`. -/
def store_stack (cfg : Config) (m : Mem) (sp : Val) (ty : Typ) (ofs : Ptrofs)
    (v : Val) : Option Mem :=
  Memory.storev cfg (chunk_of_type ty) m (Val.offset_ptr sp ofs) v

namespace Regmap

abbrev t (A : Type u) := Mreg → A

def init (x : A) : t A := fun _ => x

abbrev get (r : Mreg) (m : t A) : A := m r

def set (r : Mreg) (x : A) (m : t A) : t A :=
  fun r' => if r' = r then x else m r'

@[simp] theorem gi (x : A) (r : Mreg) : get r (init x) = x := rfl

@[simp] theorem gss (r : Mreg) (x : A) (m : t A) :
    get r (set r x m) = x := by simp [set]

theorem gso (r r' : Mreg) (x : A) (m : t A) (h : r ≠ r') :
    get r (set r' x m) = get r m := by simp [set, h]

theorem gsspec (r r' : Mreg) (x : A) (m : t A) :
    get r (set r' x m) = if r = r' then x else get r m := by
  simp [set]

theorem set2 (r : Mreg) (x y : A) (m : t A) :
    set r y (set r x m) = set r y m := by
  funext r'
  by_cases h : r' = r <;> simp [set, h]

end Regmap

/-- `Mach.regset`. -/
abbrev regset := Regmap.t Val

def reglist (rs : regset) (rl : List Mreg) : List Val :=
  rl.map rs

/-- `Mach.undef_regs`. -/
def undef_regs : List Mreg → regset → regset
  | [], rs => rs
  | r :: rl, rs => Regmap.set r .Vundef (undef_regs rl rs)

/-- `Mach.undef_regs_other`. -/
theorem undef_regs_other (r : Mreg) (rl : List Mreg) (rs : regset)
    (hnot : r ∉ rl) : undef_regs rl rs r = rs r := by
  induction rl with
  | nil => rfl
  | cons a rl ih =>
      simp only [undef_regs]
      change Regmap.get r (Regmap.set a .Vundef (undef_regs rl rs)) = rs r
      rw [Regmap.gso r a .Vundef (undef_regs rl rs)]
      · exact ih (by
          intro hr
          exact hnot (List.mem_cons_of_mem a hr))
      · intro h
        subst a
        exact hnot (by simp)

/-- `Mach.undef_regs_same`. -/
theorem undef_regs_same (r : Mreg) (rl : List Mreg) (rs : regset)
    (hmem : r ∈ rl) : undef_regs rl rs r = .Vundef := by
  induction rl with
  | nil => simp at hmem
  | cons a rl ih =>
      simp only [undef_regs]
      rcases List.mem_cons.mp hmem with rfl | htail
      · exact Regmap.gss ..
      · by_cases h : r = a
        · subst a
          exact Regmap.gss ..
        · change Regmap.get r (Regmap.set a .Vundef (undef_regs rl rs)) = .Vundef
          rw [Regmap.gso r a .Vundef (undef_regs rl rs) h]
          exact ih htail

/-- `Mach.undef_caller_save_regs`. -/
def undef_caller_save_regs (rs : regset) : regset :=
  fun r => if is_callee_save r then rs r else .Vundef

/-- `Mach.set_pair`. -/
def set_pair (p : Rpair Mreg) (v : Val) (rs : regset) : regset :=
  match p with
  | .One r => Regmap.set r v rs
  | .Twolong rhi rlo =>
      Regmap.set rlo (Val.loword v) (Regmap.set rhi (Val.hiword v) rs)

/-- `Mach.set_res`. -/
def set_res : BuiltinRes Mreg → Val → regset → regset
  | .BR r, v, rs => Regmap.set r v rs
  | .BR_none, _, rs => rs
  | .BR_splitlong hi lo, v, rs =>
      set_res lo (Val.loword v) (set_res hi (Val.hiword v) rs)

/-! ## Labels -/

/-- `Mach.is_label`. -/
def is_label (lbl : Pos) : Instruction → Bool
  | .Mlabel lbl' => decide (lbl = lbl')
  | _ => false

/-- `Mach.is_label_correct`. -/
theorem is_label_correct (lbl : Pos) (instr : Instruction) :
    if is_label lbl instr then instr = .Mlabel lbl
    else instr ≠ .Mlabel lbl := by
  cases instr <;> simp [is_label, eq_comm]

/-- `Mach.find_label`. -/
def find_label (lbl : Pos) : Code → Option Code
  | [] => none
  | instr :: rest =>
      if is_label lbl instr then some rest else find_label lbl rest

/-- `Mach.find_label_tail`. -/
theorem find_label_tail (lbl : Pos) (c c' : Code)
    (hfind : find_label lbl c = some c') : c' <:+ c := by
  induction c with
  | nil => simp [find_label] at hfind
  | cons instr rest ih =>
      simp only [find_label] at hfind
      by_cases hl : is_label lbl instr
      · simp [hl] at hfind
        subst c'
        exact ⟨[instr], rfl⟩
      · simp [hl] at hfind
        rcases ih hfind with ⟨pre, hp⟩
        exact ⟨instr :: pre, by simp [hp]⟩

/-- `Mach.find_label_incl`. -/
theorem find_label_incl (lbl : Pos) (c c' : Code)
    (hfind : find_label lbl c = some c') : c' ⊆ c := by
  intro instr hmem
  rcases find_label_tail lbl c c' hfind with ⟨pre, rfl⟩
  exact List.mem_append.mpr (.inr hmem)

/-! ## Run-time states and call arguments -/

/-- `Mach.find_function_ptr`. -/
def find_function_ptr (ge : genv) (ros : Sum Mreg Ident)
    (rs : regset) : Option Block :=
  match ros with
  | .inl r =>
      match rs r with
      | .Vptr b ofs => if I32.eq ofs I32.zero then some b else none
      | _ => none
  | .inr symb => Genv.symbols ge symb


def extcall_arg (cfg : Config) (rs : regset) (m : Mem) (sp : Val) : Loc → Option Val
  | .R r => some (rs r)
  | .S .Outgoing ofs ty => load_stack cfg m sp ty (I32.repr (fe_ofs_arg + 4 * ofs))
  | _ => none

def extcall_arg_pair (cfg : Config) (rs : regset) (m : Mem) (sp : Val) : Rpair Loc → Option Val
  | .One l => extcall_arg cfg rs m sp l
  | .Twolong hi lo => do
    return Val.longofwords (← extcall_arg cfg rs m sp hi) (← extcall_arg cfg rs m sp lo)

def extcall_arguments (cfg : Config) (rs : regset) (m : Mem) (sp : Val) (sg : Signature) :=
  (loc_arguments cfg sg).mapM (extcall_arg_pair cfg rs m sp)

/-- `Mach.stackframe`. -/
inductive Stackframe : Type where
  | Stackframe (f : Block) (sp : Val) (retaddr : Val) (c : Code)

/-- `Mach.state`. -/
inductive State : Type where
  | State (stack : List Stackframe) (f : Block) (sp : Val) (c : Code)
      (rs : regset) (m : Mem)
  | Callstate (stack : List Stackframe) (f : Block) (rs : regset) (m : Mem)
  | Returnstate (stack : List Stackframe) (rs : regset) (m : Mem)

/-- The number to which `main` returns, in machine code the address behind the
    call of `main`. In CompCert it is 0. -/
class _root_.LCC.ARM.Caller where
  address : Int32

instance (priority := low) _root_.LCC.ARM.Caller.null : Caller := ⟨0⟩

/-- Parameters of the entry point and of calls. The default instance is
    CompCert's semantics. A machine whose frames share one stack block has a
    real stack pointer at the entry of the program. It may ask for an empty
    block that stands for this address, since a null pointer cannot. It may
    also ask that a call states the signature of the function it reaches. -/
class Host extends Passing where
  sp : Val
  sp_type : sp.has_type Tptr
  ra : Int32
  block : Bool
  strict : Bool

attribute [-instance] Host.toPassing

instance (priority := low) Host.default : Host := ⟨Vnullptr,trivial,0,false,false⟩

/-- The memory at entry, given the initial data. -/
def Host.boot [Host] (m : Mem) : Mem := if Host.block then (Mem.alloc m 0 0).1 else m

def Host.agrees [Host] (ge : genv) (f : Block) (sg : Signature) : Prop :=
  Host.strict = true → ∃ fd, Genv.find_funct_ptr ge f = some fd ∧ funsig fd = sg

/-- `Mach.parent_sp`. -/
def parent_sp [Host] : List Stackframe → Val
  | [] => Host.sp
  | .Stackframe _ sp _ _ :: _ => sp

/-- `Mach.parent_ra`. -/
def parent_ra [Host] : List Stackframe → Val
  | [] => .Vint Host.ra
  | .Stackframe _ _ ra _ :: _ => ra

/-! ## Small-step semantics -/

/-- `Mach.step`. -/
inductive Step [Host] (cfg : Config) (ext : ExternalCall)
    (return_address_offset : Function → Code → Ptrofs → Prop)
    (ge : genv) : State → Trace → State → Prop where
  | exec_Mlabel (s f sp lbl c rs m) :
      Step cfg ext return_address_offset ge
        (.State s f sp (.Mlabel lbl :: c) rs m) []
        (.State s f sp c rs m)
  | exec_Mgetstack (s f sp ofs ty dst c rs m v)
      (hload : load_stack cfg m sp ty ofs = some v) :
      Step cfg ext return_address_offset ge
        (.State s f sp (.Mgetstack ofs ty dst :: c) rs m) []
        (.State s f sp c (Regmap.set dst v rs) m)
  | exec_Msetstack (s f sp src ofs ty c rs m m' rs')
      (hstore : store_stack cfg m sp ty ofs (rs src) = some m')
      (hrs : rs' = undef_regs (destroyed_by_setstack ty) rs) :
      Step cfg ext return_address_offset ge
        (.State s f sp (.Msetstack src ofs ty :: c) rs m) []
        (.State s f sp c rs' m')
  | exec_Mgetparam (s fb f sp ofs ty dst c rs m v rs')
      (hfun : Genv.find_funct_ptr ge fb = some (.Internal f))
      (hlink : load_stack cfg m sp Tptr f.fn_link_ofs = some (parent_sp s))
      (hload : load_stack cfg m (parent_sp s) ty ofs = some v)
      (hrs : rs' = Regmap.set dst v
        (Regmap.set temp_for_parent_frame .Vundef rs)) :
      Step cfg ext return_address_offset ge
        (.State s fb sp (.Mgetparam ofs ty dst :: c) rs m) []
        (.State s fb sp c rs' m)
  | exec_Mop (s f sp op args res c rs m v rs')
      (heval : eval_operation cfg ge.symbols sp op (reglist rs args) (Mem.valid_pointer m) = some v)
      (hrs : rs' = Regmap.set res v (undef_regs (destroyed_by_op cfg op) rs)) :
      Step cfg ext return_address_offset ge
        (.State s f sp (.Mop op args res :: c) rs m) []
        (.State s f sp c rs' m)
  | exec_Mload (s f sp chunk addr args dst c rs m a v rs')
      (haddr : eval_addressing sp addr (reglist rs args) = some a)
      (hload : Memory.loadv cfg chunk m a = some v)
      (hrs : rs' = Regmap.set dst v
        (undef_regs (destroyed_by_load chunk addr) rs)) :
      Step cfg ext return_address_offset ge
        (.State s f sp (.Mload chunk addr args dst :: c) rs m) []
        (.State s f sp c rs' m)
  | exec_Mstore (s f sp chunk addr args src c rs m m' a rs')
      (haddr : eval_addressing sp addr (reglist rs args) = some a)
      (hstore : Memory.storev cfg chunk m a (rs src) = some m')
      (hrs : rs' = undef_regs (destroyed_by_store chunk addr) rs) :
      Step cfg ext return_address_offset ge
        (.State s f sp (.Mstore chunk addr args src :: c) rs m) []
        (.State s f sp c rs' m')
  | exec_Mcall (s fb sp sig ros c rs m f f' ra) (hsig : Host.agrees ge f' sig)
      (hfind : find_function_ptr ge ros rs = some f')
      (hfun : Genv.find_funct_ptr ge fb = some (.Internal f))
      (hra : return_address_offset f c ra) :
      Step cfg ext return_address_offset ge
        (.State s fb sp (.Mcall sig ros :: c) rs m) []
        (.Callstate (.Stackframe fb sp (.Vptr fb ra) c :: s) f' rs m)
  | exec_Mtailcall (s fb stackBlock stackOfs sig ros c rs m f f' m')
      (hsig : Host.agrees ge f' sig)
      (hfind : find_function_ptr ge ros rs = some f')
      (hfun : Genv.find_funct_ptr ge fb = some (.Internal f))
      (hlink : load_stack cfg m (.Vptr stackBlock stackOfs) Tptr f.fn_link_ofs =
        some (parent_sp s))
      (hretaddr : load_stack cfg m (.Vptr stackBlock stackOfs) Tptr
        f.fn_retaddr_ofs = some (parent_ra s))
      (hfree : Mem.free m stackBlock 0 f.fn_stacksize = some m') :
      Step cfg ext return_address_offset ge
        (.State s fb (.Vptr stackBlock stackOfs)
          (.Mtailcall sig ros :: c) rs m) []
        (.Callstate s f' rs m')
  | exec_Mbuiltin (s f sp rs m ef args res c vargs t vres rs' m')
      (hargs : args.mapM (eval_builtin_arg cfg ge.symbols rs sp m) = some vargs)
      (hext : ext ef (Genv.toSenv ge) vargs m t vres m')
      (hrs : rs' = set_res res vres
        (undef_regs (destroyed_by_builtin ef) rs)) :
      Step cfg ext return_address_offset ge
        (.State s f sp (.Mbuiltin ef args res :: c) rs m) t
        (.State s f sp c rs' m')
  | exec_Mgoto (s fb f sp lbl c rs m c')
      (hfun : Genv.find_funct_ptr ge fb = some (.Internal f))
      (hfind : find_label lbl f.fn_code = some c') :
      Step cfg ext return_address_offset ge
        (.State s fb sp (.Mgoto lbl :: c) rs m) []
        (.State s fb sp c' rs m)
  | exec_Mcond_true (s fb f sp cond args lbl c rs m c' rs')
      (heval : eval_condition cond (reglist rs args) (Mem.valid_pointer m) = some true)
      (hfun : Genv.find_funct_ptr ge fb = some (.Internal f))
      (hfind : find_label lbl f.fn_code = some c')
      (hrs : rs' = undef_regs (destroyed_by_cond cond) rs) :
      Step cfg ext return_address_offset ge
        (.State s fb sp (.Mcond cond args lbl :: c) rs m) []
        (.State s fb sp c' rs' m)
  | exec_Mcond_false (s f sp cond args lbl c rs m rs')
      (heval : eval_condition cond (reglist rs args) (Mem.valid_pointer m) = some false)
      (hrs : rs' = undef_regs (destroyed_by_cond cond) rs) :
      Step cfg ext return_address_offset ge
        (.State s f sp (.Mcond cond args lbl :: c) rs m) []
        (.State s f sp c rs' m)
  | exec_Mjumptable (s fb f sp arg table c rs m n lbl c' rs')
      (harg : rs arg = .Vint n)
      (hnth : table[n.toNat]? = some lbl)
      (hfun : Genv.find_funct_ptr ge fb = some (.Internal f))
      (hfind : find_label lbl f.fn_code = some c')
      (hrs : rs' = undef_regs destroyed_by_jumptable rs) :
      Step cfg ext return_address_offset ge
        (.State s fb sp (.Mjumptable arg table :: c) rs m) []
        (.State s fb sp c' rs' m)
  | exec_Mreturn (s fb stackBlock stackOfs c rs m f m')
      (hfun : Genv.find_funct_ptr ge fb = some (.Internal f))
      (hlink : load_stack cfg m (.Vptr stackBlock stackOfs) Tptr f.fn_link_ofs =
        some (parent_sp s))
      (hretaddr : load_stack cfg m (.Vptr stackBlock stackOfs) Tptr
        f.fn_retaddr_ofs = some (parent_ra s))
      (hfree : Mem.free m stackBlock 0 f.fn_stacksize = some m') :
      Step cfg ext return_address_offset ge
        (.State s fb (.Vptr stackBlock stackOfs) (.Mreturn :: c) rs m) []
        (.Returnstate s (Host.toPassing.resultRegs f.fn_sig rs) m')
  | exec_function_internal (s fb rs m f m₁ m₂ m₃ stackBlock rs')
      (hfun : Genv.find_funct_ptr ge fb = some (.Internal f))
      (halloc : Mem.alloc m 0 f.fn_stacksize = (m₁, stackBlock))
      (hlink : store_stack cfg m₁ (.Vptr stackBlock I32.zero) Tptr
        f.fn_link_ofs (parent_sp s) = some m₂)
      (hretaddr : store_stack cfg m₂ (.Vptr stackBlock I32.zero) Tptr
        f.fn_retaddr_ofs (parent_ra s) = some m₃)
      (hrs : rs' = undef_regs destroyed_at_function_entry (Host.toPassing.argRegs f.fn_sig rs)) :
      Step cfg ext return_address_offset ge (.Callstate s fb rs m) []
        (.State s fb (.Vptr stackBlock I32.zero) f.fn_code rs' m₃)
  | exec_function_external (s fb rs m t rs' ef args result m')
      (hfun : Genv.find_funct_ptr ge fb = some (.External ef))
      (hargs : extcall_arguments cfg (Host.toPassing.argRegs (ef_sig ef) rs) m (parent_sp s) (ef_sig ef) =
        some args)
      (hext : ext ef (Genv.toSenv ge) args m t result m')
      (hrs : rs' = Host.toPassing.resultRegs (ef_sig ef) (set_pair (loc_result cfg (ef_sig ef)) result
        (undef_caller_save_regs (Host.toPassing.argRegs (ef_sig ef) rs)))) :
      Step cfg ext return_address_offset ge (.Callstate s fb rs m) t
        (.Returnstate s rs' m')
  | exec_return (s f sp ra c rs m) :
      Step cfg ext return_address_offset ge
        (.Returnstate (.Stackframe f sp ra c :: s) rs m) []
        (.State s f sp c rs m)

/-! ## Whole-Program semantics -/

/-- `Mach.initial_state`. -/
inductive InitialState [Host] (cfg : Config) (p : Program) : State → Prop where
  | initial_state_intro (fb : Block) (m₀ : Mem)
      (hmem : Genv.init_mem cfg p = some m₀)
      (hsymbol : Genv.symbols (Genv.globalenv p) p.prog_main = some fb) :
      InitialState cfg p (.Callstate [] fb (Regmap.init .Vundef) (Host.boot m₀))

/-- `Mach.final_state`. -/
inductive FinalState (cfg : Config) : State → Int32 → Prop where
  | final_state_intro (rs : regset) (m : Mem) (r : Mreg) (retcode : Int32)
      (hloc : loc_result cfg signature_main = .One r)
      (hres : rs r = .Vint retcode) :
      FinalState cfg (.Returnstate [] rs m) retcode

/-! ## Leaf functions and well-formed states -/

/-- `Mach.is_leaf_function`. -/
def is_leaf_function (f : Function) : Bool :=
  f.fn_code.all fun instr =>
    match instr with
    | .Mcall _ _ => false
    | _ => true

/-- `Mach.wf_frame`. -/
inductive WfFrame (ge : genv) : Stackframe → Prop where
  | wf_stackframe_intro (fb : Block) (sp ra : Val) (c : Code) (f : Function)
      (hcode : Genv.find_funct_ptr ge fb = some (.Internal f))
      (hleaf : is_leaf_function f = false)
      (htail : c <:+ f.fn_code) :
      WfFrame ge (.Stackframe fb sp ra c)

/-- `Mach.wf_state`. -/
inductive WfState (ge : genv) : State → Prop where
  | wf_normal_state (s : List Stackframe) (fb : Block) (sp : Val)
      (c : Code) (rs : regset) (m : Mem) (f : Function)
      (hstack : ∀ frame ∈ s, WfFrame ge frame)
      (hcode : Genv.find_funct_ptr ge fb = some (.Internal f))
      (htail : c <:+ f.fn_code) :
      WfState ge (.State s fb sp c rs m)
  | wf_call_state (s : List Stackframe) (fb : Block) (rs : regset) (m : Mem)
      (hstack : ∀ frame ∈ s, WfFrame ge frame) :
      WfState ge (.Callstate s fb rs m)
  | wf_return_state (s : List Stackframe) (rs : regset) (m : Mem)
      (hstack : ∀ frame ∈ s, WfFrame ge frame) :
      WfState ge (.Returnstate s rs m)

private theorem suffix_drop_head {A : Type u} {x : A} {xs ys : List A}
    (h : x :: xs <:+ ys) : xs <:+ ys := by
  rcases h with ⟨pre, hp⟩
  refine ⟨pre ++ [x], ?_⟩
  simpa [List.append_assoc] using hp

private theorem mem_of_suffix {A : Type u} {x : A} {xs ys : List A}
    (h : xs <:+ ys) (hm : x ∈ xs) : x ∈ ys := by
  rcases h with ⟨pre, rfl⟩
  exact List.mem_append.mpr (.inr hm)

private theorem nonleaf_of_call_suffix (f : Function) (sig : Signature)
    (ros : Sum Mreg Ident) (c : Code)
    (htail : .Mcall sig ros :: c <:+ f.fn_code) :
    is_leaf_function f = false := by
  cases hleaf : is_leaf_function f with
  | false => rfl
  | true =>
      rw [is_leaf_function, List.all_eq_true] at hleaf
      have hm : Instruction.Mcall sig ros ∈ f.fn_code :=
        mem_of_suffix htail (by simp)
      have hbad := hleaf (.Mcall sig ros) hm
      simp at hbad

private theorem wf_normal_after
    {ge : genv} {s : List Stackframe} {fb : Block} {sp : Val}
    {instr : Instruction} {c : Code} {rs : regset} {m : Mem} {f : Function}
    (hstack : ∀ frame ∈ s, WfFrame ge frame)
    (htail : instr :: c <:+ f.fn_code)
    (hcode : Genv.find_funct_ptr ge fb = some (.Internal f)) :
    WfState ge (.State s fb sp c rs m) :=
  .wf_normal_state s fb sp c rs m f hstack hcode (suffix_drop_head htail)

private theorem wf_normal_at_label
    {ge : genv} {s : List Stackframe} {fb : Block} {sp : Val}
    {lbl : Pos} {c : Code} {rs : regset} {m : Mem} {f : Function}
    (hstack : ∀ frame ∈ s, WfFrame ge frame)
    (hfind : find_label lbl f.fn_code = some c)
    (hcode : Genv.find_funct_ptr ge fb = some (.Internal f)) :
    WfState ge (.State s fb sp c rs m) :=
  .wf_normal_state s fb sp c rs m f hstack hcode
    (find_label_tail lbl f.fn_code c hfind)

private theorem wf_normal_full
    {ge : genv} {s : List Stackframe} {fb : Block} {sp : Val}
    {rs : regset} {m : Mem} {f : Function}
    (hstack : ∀ frame ∈ s, WfFrame ge frame)
    (hcode : Genv.find_funct_ptr ge fb = some (.Internal f)) :
    WfState ge (.State s fb sp f.fn_code rs m) :=
  .wf_normal_state s fb sp f.fn_code rs m f hstack hcode ⟨[], rfl⟩

private theorem wf_push_call
    {ge : genv} {s : List Stackframe} {fb callee : Block} {sp : Val}
    {sig : Signature} {ros : Sum Mreg Ident} {c : Code} {ra : Ptrofs}
    {rs : regset} {m : Mem} {f : Function}
    (hstack : ∀ frame ∈ s, WfFrame ge frame)
    (htail : .Mcall sig ros :: c <:+ f.fn_code)
    (hcode : Genv.find_funct_ptr ge fb = some (.Internal f)) :
    WfState ge
      (.Callstate (.Stackframe fb sp (.Vptr fb ra) c :: s) callee rs m) := by
  apply WfState.wf_call_state
  intro frame hmem
  rcases List.mem_cons.mp hmem with rfl | hmem
  · exact .wf_stackframe_intro fb sp (.Vptr fb ra) c f hcode
      (nonleaf_of_call_suffix f sig ros c htail) (suffix_drop_head htail)
  · exact hstack frame hmem

private theorem wf_pop_frame
    {ge : genv} {s : List Stackframe} {fb : Block} {sp ra : Val}
    {c : Code} {rs : regset} {m : Mem}
    (hstack : ∀ frame ∈ (.Stackframe fb sp ra c :: s),
      WfFrame ge frame) :
    WfState ge (.State s fb sp c rs m) := by
  have hhead : WfFrame ge (.Stackframe fb sp ra c) := hstack _ (by simp)
  cases hhead with
  | wf_stackframe_intro _ _ _ _ f hcode _ htail =>
      exact .wf_normal_state s fb sp c rs m f
        (fun frame hmem => hstack frame (List.mem_cons_of_mem _ hmem))
        hcode htail

/-- `Mach.wf_step`. -/
theorem wf_step [Host] (cfg : Config) (ext : ExternalCall)
    (return_address_offset : Function → Code → Ptrofs → Prop)
    (ge : genv) {S₁ S₂ : State} {t : Trace}
    (hstep : Step cfg ext return_address_offset ge S₁ t S₂)
    (hwf : WfState ge S₁) : WfState ge S₂ := by
  cases hstep <;> cases hwf
  case exec_Mcall.wf_normal_state =>
    apply wf_push_call <;> assumption
  case exec_Mtailcall.wf_normal_state =>
    apply WfState.wf_call_state <;> assumption
  case exec_Mgoto.wf_normal_state =>
    apply wf_normal_at_label <;> assumption
  case exec_Mcond_true.wf_normal_state =>
    apply wf_normal_at_label <;> assumption
  case exec_Mjumptable.wf_normal_state =>
    apply wf_normal_at_label <;> assumption
  case exec_Mreturn.wf_normal_state =>
    apply WfState.wf_return_state <;> assumption
  case exec_function_internal.wf_call_state s fb rs m f m₁ m₂ m₃ stackBlock
      rs' hfun halloc hlink hretaddr hrs hstack =>
    exact .wf_normal_state s fb (.Vptr stackBlock I32.zero) f.fn_code rs' m₃
      f hstack hfun ⟨[], rfl⟩
  case exec_function_external.wf_call_state =>
    apply WfState.wf_return_state <;> assumption
  case exec_return.wf_return_state =>
    apply wf_pop_frame <;> assumption
  all_goals apply wf_normal_after <;> assumption

/-- `Mach.wf_initial`. -/
theorem wf_initial [Host] (cfg : Config) (p : Program) {S : State}
    (hinit : InitialState cfg p S) : WfState (Genv.globalenv p) S := by
  cases hinit
  exact .wf_call_state _ _ _ _ (by simp)

end LCC.ARM.Mach
