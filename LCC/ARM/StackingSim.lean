/- Simulation of Linear by ARM Mach after Stacking: states, one lemma for
   every kind of step (backend/Stackingproof.v). The return address of a
   call is the one that Asmgen predicts. -/
import LCC.ARM.StackingStacks
import LCC.ARM.CodeTail

namespace LCC.ARM.Stacking

open LCC.Separation hiding minjection alloc_parallel_rule free_parallel_rule contains hasvalue
open LCC.ARM.Separation
open LCC.Smallstep

attribute [local instance high] Mach.Host.toPassing

variable [Mach.Host] {cfg : Config} {ext : ExternalCall} {ge : Linear.genv} {te : Mach.genv}
  {ra : Mach.Function → Mach.Code → Ptrofs → Prop}

/-- Every call has a return address. -/
def Returns (ra : Mach.Function → Mach.Code → Ptrofs → Prop) : Prop :=
  ∀ {f : Mach.Function} {sg ros c}, .Mcall sg ros :: c <:+ f.fn_code → ∃ ofs, ra f c ofs

/-- Execution stands in a function whose frame is allocated. -/
structure Here (cfg : Config) (ge : Linear.genv) (te : Mach.genv) (cs : List Linear.Stackframe)
    (f : Linear.Function) (sp : Block) (ls : Linear.locset) (m : Mem) (cs' : List Mach.Stackframe)
    (fb sp' : Block) (rs : Mach.regset) (m' : Mem) (j : Meminj) (tf : Mach.Function) : Prop where
  stk : match_stacks cfg te j cs cs' f.fn_sig
  tr : transf_function cfg f = .ok tf
  find : te.find_funct_ptr fb = some (.Internal tf)
  agr : agree_regs j ls rs
  agl : agree_locs cfg f ls (Linear.parent_locset cs)
  map : j sp = some (sp',(make_env (Bounds.function_bounds cfg f)).fe_stack_data)
  mem : m' ⊨ frame cfg (Bounds.function_bounds cfg f) j sp' ls (Linear.parent_locset cs)
    (Mach.parent_sp cs') (Mach.parent_ra cs') ** minjection j m ** stack cfg j cs cs' ** globals ge j

inductive match_states (cfg : Config) (ge : Linear.genv) (te : Mach.genv) :
    Linear.State → Mach.State → Prop where
  | state (cs f sp c ls m cs' fb sp' rs m' j tf) (h : Here cfg ge te cs f sp ls m cs' fb sp' rs m' j tf)
      (tail : c <:+ f.fn_code) :
      match_states cfg ge te (.State cs f (.Vptr sp 0) c ls m)
        (.State cs' fb (.Vptr sp' 0) (transl_code (make_env (Bounds.function_bounds cfg f)) c) rs m')
  | call (cs fd ls m cs' fb rs m' j tf) (stk : match_stacks cfg te j cs cs' (Linear.funsig fd))
      (tr : transf_fundef cfg fd = .ok tf) (find : te.find_funct_ptr fb = some tf)
      (agr : agree_regs j ls rs) (mem : m' ⊨ minjection j m ** stack cfg j cs cs' ** globals ge j) :
      match_states cfg ge te (.Callstate cs fd ls m) (.Callstate cs' fb rs m')
  | ret (cs ls m cs' rs m' j sg) (stk : match_stacks cfg te j cs cs' sg) (agr : agree_regs j ls rs)
      (mem : m' ⊨ minjection j m ** stack cfg j cs cs' ** globals ge j) :
      match_states cfg ge te (.Returnstate cs ls m) (.Returnstate cs' rs m')

/-- At least one Mach transition reaches a matching state. -/
def Reaches (cfg : Config) (ext : ExternalCall)
    (ra : Mach.Function → Mach.Code → Ptrofs → Prop) (ge : Linear.genv) (te : Mach.genv)
    (t : Trace) (out : Linear.State) (s : Mach.State) : Prop :=
  ∃ s', Plus (Mach.step_of cfg ext ra) te s (Adapter.trace t) s' ∧ match_states cfg ge te out s'

theorem steps_star {s s' : Mach.State} {t : Trace}
    (h : Mach.Steps cfg ext ra te s t s') :
    Star (Mach.step_of cfg ext ra) te s (Adapter.trace t) s' := by
  induction h with
  | refl => exact .refl _
  | cons h _ ih => exact .step ⟨_,h,rfl⟩ ih (by simp [Adapter.trace,LCC.Eapp])

theorem one_step {s s' : Mach.State} {t : Trace} {out : Linear.State}
    (h : Mach.Step cfg ext ra te s t s')
    (m : match_states cfg ge te out s') : Reaches cfg ext ra ge te t out s :=
  ⟨s',plus_one _ ⟨t,h,rfl⟩,m⟩

theorem steps_then {s x s' : Mach.State} {out : Linear.State}
    (h : Mach.Steps cfg ext ra te s [] x)
    (g : Mach.Step cfg ext ra te x [] s')
    (m : match_states cfg ge te out s') : Reaches cfg ext ra ge te [] out s :=
  ⟨s',plus_right _ (steps_star h) ⟨[],g,rfl⟩ rfl,m⟩

theorem step_then {s x s' : Mach.State} {out : Linear.State}
    (g : Mach.Step cfg ext ra te s [] x)
    (h : Mach.Steps cfg ext ra te x [] s')
    (m : match_states cfg ge te out s') : Reaches cfg ext ra ge te [] out s :=
  ⟨s',.left ⟨[],g,rfl⟩ (steps_star h) rfl,m⟩

variable {cs : List Linear.Stackframe} {f : Linear.Function} {sp : Block} {ls ls' : Linear.locset}
  {m m₁ : Mem} {cs' : List Mach.Stackframe} {fb sp' : Block} {rs rs' : Mach.regset} {m' : Mem}
  {j : Meminj} {tf : Mach.Function} {c c' : Linear.Code} {i : Linear.Instruction} {v tv : Val}

/-! ## Facts about the current function -/

theorem mem_of_tail (h : i :: c <:+ f.fn_code) : i ∈ f.fn_code := h.subset (.head _)
theorem tail_of_tail (h : i :: c <:+ f.fn_code) : c <:+ f.fn_code := (List.suffix_cons i c).trans h

theorem label_tail {l : Pos} : ∀ {c c' : Linear.Code}, Linear.find_label l c = some c' → c' <:+ c
  | [],_,h => by contradiction
  | i :: c,c',h => by
    simp only [Linear.find_label] at h
    split at h
    · cases h; exact List.suffix_cons _ _
    · exact (label_tail h).trans (List.suffix_cons _ _)

namespace Here

variable (h : Here cfg ge te cs f sp ls m cs' fb sp' rs m' j tf)
include h

theorem inj : Inject j m m' := h.mem.2.1.1
theorem glob : m' ⊨ globals ge j := h.mem.2.1.2.1.2.1
theorem sym (id : Ident) (b : Block) (e : ge.symbols id = some b) : j b = some (b,0) :=
  (globals_senv h.glob).symbols id b e

omit h in
theorem within (tail : i :: c <:+ f.fn_code) :
    ∀ r ∈ Bounds.recorded i, Within (Bounds.function_bounds cfg f) r :=
  (Bounds.function_is_within_bounds cfg f _ (mem_of_tail tail)).1

/-- A change to registers only. -/
theorem regs (agr : agree_regs j ls' rs') (agl : agree_locs cfg f ls' (Linear.parent_locset cs))
    (same : ∀ sl ofs ty, ls' (.S sl ofs ty) = ls (.S sl ofs ty)) :
    Here cfg ge te cs f sp ls' m cs' fb sp' rs' m' j tf :=
  ⟨h.stk,h.tr,h.find,agr,agl,h.map,frame_regs h.mem same⟩

theorem setreg {r : Mreg} (w : Within (Bounds.function_bounds cfg f) r) (hv : Val.inject j v tv) :
    Here cfg ge te cs f sp (Locmap.set (.R r) v ls) m cs' fb sp' (Mach.Regmap.set r tv rs) m' j tf :=
  h.regs (h.agr.setreg hv) (h.agl.setreg w v)
    (fun sl ofs ty => Locmap.gso _ _ (by trivial : Loc.diff (.R r) (.S sl ofs ty)))

theorem undef (l : List Mreg) (w : ∀ r ∈ l, Within (Bounds.function_bounds cfg f) r) :
    Here cfg ge te cs f sp (LTL.undef_regs l ls) m cs' fb sp' (Mach.undef_regs l rs) m' j tf :=
  h.regs (h.agr.undef l) (h.agl.undef l w) (undef_slot l ls)

theorem setres (res : BuiltinRes Mreg) (hv : Val.inject j v tv)
    (w : ∀ r ∈ params_of_builtin_res res, Within (Bounds.function_bounds cfg f) r) :
    Here cfg ge te cs f sp (Locmap.setres res v ls) m cs' fb sp' (Mach.set_res res tv rs) m' j tf :=
  h.regs (h.agr.setres res hv) (h.agl.setres res w v) (setres_slot res v ls)

theorem label {l : Pos} (e : Linear.find_label l f.fn_code = some c) :
    Mach.find_label l tf.fn_code =
      some (transl_code (make_env (Bounds.function_bounds cfg f)) c) := by
  obtain ⟨_,_,rfl⟩ := transf_function_inv h.tr
  change Mach.find_label l (transl_body f _) = _
  rw [find_label_body,e]
  rfl

theorem code (tail : c <:+ f.fn_code) :
    transl_code (make_env (Bounds.function_bounds cfg f)) c <:+ tf.fn_code := by
  obtain ⟨_,_,rfl⟩ := transf_function_inv h.tr
  have save : ∀ (l : List Mreg) (ofs : Int) (k : Mach.Code), k <:+ save_callee_save_rec l ofs k := by
    intro l
    induction l with
    | nil => intro _ _; exact List.suffix_refl _
    | cons r l ih => intro _ _; exact (ih _ _).trans (List.suffix_cons _ _)
  have rest : ∀ (l : List Mreg) (ofs : Int) (k : Mach.Code), k <:+ restore_callee_save_rec l ofs k := by
    intro l
    induction l with
    | nil => intro _ _; exact List.suffix_refl _
    | cons r l ih => intro _ _; exact (ih _ _).trans (List.suffix_cons _ _)
  refine List.IsSuffix.trans ?_ (save _ _ _)
  obtain ⟨pre,e⟩ := tail
  rw [← e]
  clear e
  induction pre with
  | nil => exact List.suffix_refl _
  | cons i pre ih =>
    refine ih.trans ?_
    change transl_code _ (pre ++ c) <:+ transl_instr _ i (transl_code _ (pre ++ c))
    cases i
    case Lgetstack sl _ _ _ | Lsetstack _ sl _ _ =>
      cases sl <;> first | exact List.suffix_cons _ _ | exact List.suffix_refl _
    case Ltailcall | Lreturn => exact (List.suffix_cons _ _).trans (rest _ _ _)
    all_goals exact List.suffix_cons _ _

end Here

/-! ## Stack slots -/

theorem sim_getstack (h : Here cfg ge te cs f sp ls m cs' fb sp' rs m' j tf) {sl : Slot} {ofs : Int}
    {ty : Typ} {dst : Mreg} (tail : .Lgetstack sl ofs ty dst :: c <:+ f.fn_code)
    (wt : Lineartyping.wt_instr cfg f (.Lgetstack sl ofs ty dst) = true) :
    Reaches cfg ext ra ge te [] (.State cs f (.Vptr sp 0) c
        (Locmap.set (.R dst) (ls (.S sl ofs ty)) (LTL.undef_regs (LTL.destroyed_by_getstack sl) ls)) m)
      (.State cs' fb (.Vptr sp' 0) (transl_code (make_env (Bounds.function_bounds cfg f))
        (.Lgetstack sl ofs ty dst :: c)) rs m') := by
  simp only [Lineartyping.wt_instr,Bool.and_eq_true] at wt
  have bound := (Bounds.function_is_within_bounds cfg f _ (mem_of_tail tail)).2.1 sl ofs ty
    (by simp [Bounds.slots])
  have w := Here.within (cfg := cfg) tail dst (by simp [Bounds.recorded])
  cases sl
  case Incoming =>
    have arg := wt.2
    rw [Lineartyping.slot_valid,Bool.and_eq_true] at arg
    have arg := of_decide_eq_true arg.1
    obtain ⟨v,ld,iv⟩ := outgoing_arg h.stk h.mem.2.1.2.1 (incoming_slot_in_parameters cfg _ _ _ arg)
    rw [← h.agl.incoming ofs ty arg] at iv
    have link := h.mem.1.get_link
    obtain ⟨_,_,e⟩ := transf_function_inv h.tr
    have tmp := h.undef [temp_for_parent_frame] (fun r hr => within_caller _ (by
      simp only [List.mem_singleton] at hr; subst hr; decide))
    exact one_step (.exec_Mgetparam _ _ _ _ _ _ _ _ _ _ _ _ h.find (by rw [e]; exact link) ld rfl)
      (.state _ _ _ _ _ _ _ _ _ _ _ _ _ (tmp.setreg w iv) (tail_of_tail tail))
  all_goals
    obtain ⟨v,ld,iv⟩ := h.mem.1.get (SlotOk.checked wt.2 rfl bound)
    exact one_step (.exec_Mgetstack _ _ _ _ _ _ _ _ _ _ ld)
      (.state _ _ _ _ _ _ _ _ _ _ _ _ _ (h.setreg w iv) (tail_of_tail tail))

theorem sim_setstack (h : Here cfg ge te cs f sp ls m cs' fb sp' rs m' j tf) {sl : Slot} {ofs : Int}
    {ty : Typ} {src : Mreg} (tail : .Lsetstack src sl ofs ty :: c <:+ f.fn_code)
    (wt : Lineartyping.wt_instr cfg f (.Lsetstack src sl ofs ty) = true) :
    Reaches cfg ext ra ge te [] (.State cs f (.Vptr sp 0) c
        (Locmap.set (.S sl ofs ty) (ls (.R src)) (LTL.undef_regs (destroyed_by_setstack ty) ls)) m)
      (.State cs' fb (.Vptr sp' 0) (transl_code (make_env (Bounds.function_bounds cfg f))
        (.Lsetstack src sl ofs ty :: c)) rs m') := by
  simp only [Lineartyping.wt_instr,Bool.and_eq_true] at wt
  have bound := (Bounds.function_is_within_bounds cfg f _ (mem_of_tail tail)).2.1 sl ofs ty
    (by simp [Bounds.slots])
  obtain ⟨n,st,mem⟩ := frame_set h.mem (SlotOk.checked wt.1 wt.2 bound) (h.agr src)
  have next : Here cfg ge te cs f sp (Locmap.set (.S sl ofs ty) (ls (.R src)) ls) m cs' fb sp' rs n j tf :=
    ⟨h.stk,h.tr,h.find,h.agr.setslot _ _ _ _,h.agl.setslot wt.2 _ _ _,h.map,mem⟩
  have writable := wt.2
  cases sl <;> first
    | contradiction
    | exact one_step (.exec_Msetstack _ _ _ _ _ _ _ _ _ _ _ st rfl)
        (.state _ _ _ _ _ _ _ _ _ _ _ _ _ next (tail_of_tail tail))

/-! ## Operations and memory accesses -/

theorem stack_pointer (map : j sp = some (sp',(make_env (Bounds.function_bounds cfg f)).fe_stack_data)) :
    Val.inject j (.Vptr sp 0)
      (.Vptr sp' (I32.repr (make_env (Bounds.function_bounds cfg f)).fe_stack_data)) :=
  .ptr _ _ _ _ _ map (I32.add_zero_l _).symm

theorem sim_op (env : EnvMatch cfg ge te) (h : Here cfg ge te cs f sp ls m cs' fb sp' rs m' j tf)
    {op : Operation} {args : List Mreg} {res : Mreg} (tail : .Lop op args res :: c <:+ f.fn_code)
    (ev : eval_operation cfg ge.symbols (.Vptr sp 0) op (LTL.reglist ls args) (Mem.valid_pointer m) = some v) :
    Reaches cfg ext ra ge te [] (.State cs f (.Vptr sp 0) c
        (Locmap.set (.R res) v (LTL.undef_regs (destroyed_by_op cfg op) ls)) m)
      (.State cs' fb (.Vptr sp' 0) (transl_code (make_env (Bounds.function_bounds cfg f))
        (.Lop op args res :: c)) rs m') := by
  obtain ⟨w,ew,iw⟩ := eval_operation_inject h.sym h.inj (stack_pointer h.map) (agree_reglist h.agr args) ev
  rw [← eval_shift_stack_operation,← env.symbols] at ew
  have d : destroyed_by_op cfg (transl_op (make_env (Bounds.function_bounds cfg f)) op) =
      destroyed_by_op cfg op := by cases op <;> rfl
  exact one_step (.exec_Mop _ _ _ _ _ _ _ _ _ _ _ ew (by rw [d]))
    (.state _ _ _ _ _ _ _ _ _ _ _ _ _ ((h.undef _ (destroyed_op_within _ cfg op)).setreg
      (Here.within tail res (by simp [Bounds.recorded])) iw) (tail_of_tail tail))

theorem sim_load (h : Here cfg ge te cs f sp ls m cs' fb sp' rs m' j tf) {chunk : MemoryChunk}
    {addr : Addressing} {args : List Mreg} {dst : Mreg} {a : Val}
    (tail : .Lload chunk addr args dst :: c <:+ f.fn_code)
    (ha : eval_addressing (.Vptr sp 0) addr (LTL.reglist ls args) = some a)
    (ld : Memory.loadv cfg chunk m a = some v) :
    Reaches cfg ext ra ge te [] (.State cs f (.Vptr sp 0) c
        (Locmap.set (.R dst) v (LTL.undef_regs (destroyed_by_load chunk addr) ls)) m)
      (.State cs' fb (.Vptr sp' 0) (transl_code (make_env (Bounds.function_bounds cfg f))
        (.Lload chunk addr args dst :: c)) rs m') := by
  obtain ⟨b,eb,ib⟩ := eval_addressing_inject (stack_pointer h.map) (agree_reglist h.agr args) ha
  rw [← eval_shift_stack_addressing] at eb
  obtain ⟨w,lw,iw⟩ := h.inj.loadv ld ib
  obtain ⟨x,lx,le⟩ := simplify_load_correct lw
  have ix : Val.inject j v x := by
    rcases le with e|e
    · subst e; cases iw; exact .undef _
    · exact e ▸ iw
  exact one_step (.exec_Mload _ _ _ _ _ _ _ _ _ _ _ _ _ eb lx rfl)
    (.state _ _ _ _ _ _ _ _ _ _ _ _ _ (h.setreg (Here.within tail dst (by simp [Bounds.recorded])) ix)
      (tail_of_tail tail))

theorem sim_store (h : Here cfg ge te cs f sp ls m cs' fb sp' rs m' j tf) {chunk : MemoryChunk}
    {addr : Addressing} {args : List Mreg} {src : Mreg} {a : Val}
    (tail : .Lstore chunk addr args src :: c <:+ f.fn_code)
    (ha : eval_addressing (.Vptr sp 0) addr (LTL.reglist ls args) = some a)
    (st : Memory.storev cfg chunk m a (ls (.R src)) = some m₁) :
    Reaches cfg ext ra ge te [] (.State cs f (.Vptr sp 0) c
        (LTL.undef_regs (destroyed_by_store chunk addr) ls) m₁)
      (.State cs' fb (.Vptr sp' 0) (transl_code (make_env (Bounds.function_bounds cfg f))
        (.Lstore chunk addr args src :: c)) rs m') := by
  obtain ⟨b,eb,ib⟩ := eval_addressing_inject (stack_pointer h.map) (agree_reglist h.agr args) ha
  rw [← eval_shift_stack_addressing] at eb
  obtain ⟨n,sn,mem⟩ := storev_parallel_rule ((sep_swap _ _ _).1.1 _ h.mem) st ib (h.agr src)
  rw [← simplify_store_correct] at sn
  have next : Here cfg ge te cs f sp ls m₁ cs' fb sp' rs n j tf :=
    ⟨h.stk,h.tr,h.find,h.agr,h.agl,h.map,(sep_swap _ _ _).1.1 _ mem⟩
  exact one_step (.exec_Mstore _ _ _ _ _ _ _ _ _ _ _ _ _ eb sn rfl)
    (.state _ _ _ _ _ _ _ _ _ _ _ _ _ next (tail_of_tail tail))

/-! ## Control flow -/

theorem sim_goto (h : Here cfg ge te cs f sp ls m cs' fb sp' rs m' j tf) {l : Pos}
    (e : Linear.find_label l f.fn_code = some c') :
    Reaches cfg ext ra ge te [] (.State cs f (.Vptr sp 0) c' ls m)
      (.State cs' fb (.Vptr sp' 0) (transl_code (make_env (Bounds.function_bounds cfg f))
        (.Lgoto l :: c)) rs m') :=
  one_step (.exec_Mgoto _ _ _ _ _ _ _ _ _ h.find (h.label e))
    (.state _ _ _ _ _ _ _ _ _ _ _ _ _ h (label_tail e))

theorem sim_cond_true (h : Here cfg ge te cs f sp ls m cs' fb sp' rs m' j tf) {cond : Condition}
    {args : List Mreg} {l : Pos}
    (ev : eval_condition cond (LTL.reglist ls args) (Mem.valid_pointer m) = some true)
    (e : Linear.find_label l f.fn_code = some c') :
    Reaches cfg ext ra ge te [] (.State cs f (.Vptr sp 0) c' (LTL.undef_regs (destroyed_by_cond cond) ls) m)
      (.State cs' fb (.Vptr sp' 0) (transl_code (make_env (Bounds.function_bounds cfg f))
        (.Lcond cond args l :: c)) rs m') :=
  one_step (.exec_Mcond_true _ _ _ _ _ _ _ _ _ _ _ _
      (eval_condition_inject h.inj (agree_reglist h.agr args) ev) h.find (h.label e) rfl)
    (.state _ _ _ _ _ _ _ _ _ _ _ _ _ h (label_tail e))

theorem sim_cond_false (h : Here cfg ge te cs f sp ls m cs' fb sp' rs m' j tf) {cond : Condition}
    {args : List Mreg} {l : Pos} (tail : .Lcond cond args l :: c <:+ f.fn_code)
    (ev : eval_condition cond (LTL.reglist ls args) (Mem.valid_pointer m) = some false) :
    Reaches cfg ext ra ge te [] (.State cs f (.Vptr sp 0) c (LTL.undef_regs (destroyed_by_cond cond) ls) m)
      (.State cs' fb (.Vptr sp' 0) (transl_code (make_env (Bounds.function_bounds cfg f))
        (.Lcond cond args l :: c)) rs m') :=
  one_step (.exec_Mcond_false _ _ _ _ _ _ _ _ _ _
      (eval_condition_inject h.inj (agree_reglist h.agr args) ev) rfl)
    (.state _ _ _ _ _ _ _ _ _ _ _ _ _ h (tail_of_tail tail))

theorem sim_jumptable (h : Here cfg ge te cs f sp ls m cs' fb sp' rs m' j tf) {arg : Mreg}
    {table : List Pos} {n : Int32} {l : Pos} (ha : ls (.R arg) = .Vint n)
    (hn : table[n.toNat]? = some l) (e : Linear.find_label l f.fn_code = some c') :
    Reaches cfg ext ra ge te [] (.State cs f (.Vptr sp 0) c' (LTL.undef_regs destroyed_by_jumptable ls) m)
      (.State cs' fb (.Vptr sp' 0) (transl_code (make_env (Bounds.function_bounds cfg f))
        (.Ljumptable arg table :: c)) rs m') := by
  have i := h.agr arg
  rw [ha] at i
  have r : rs arg = .Vint n := by
    generalize rs arg = x at i
    cases i; rfl
  exact one_step (.exec_Mjumptable _ _ _ _ _ _ _ _ _ _ _ _ _ r hn h.find (h.label e) rfl)
    (.state _ _ _ _ _ _ _ _ _ _ _ _ _ h (label_tail e))

/-! ## Calls and returns -/

theorem agrees {fd : Linear.Fundef} {tfd : Mach.Fundef} {b : Block}
    (find : te.find_funct_ptr b = some tfd) (tr : transf_fundef cfg fd = .ok tfd) :
    Mach.Host.agrees te b (Linear.funsig fd) := fun _ => ⟨tfd,find,funsig_preserved tr⟩

theorem sim_call (RA : Returns ra) (env : EnvMatch cfg ge te) (h : Here cfg ge te cs f sp ls m cs' fb sp' rs m' j tf)
    {ros : Sum Mreg Ident} {fd : Linear.Fundef} (tail : .Lcall (Linear.funsig fd) ros :: c <:+ f.fn_code)
    (hf : Linear.find_function ge ros ls = some fd) :
    Reaches cfg ext ra ge te [] (.Callstate (.Stackframe f (.Vptr sp 0) ls c :: cs) fd ls m)
      (.State cs' fb (.Vptr sp' 0) (transl_code (make_env (Bounds.function_bounds cfg f))
        (.Lcall (Linear.funsig fd) ros :: c)) rs m') := by
  obtain ⟨b,tfd,des,find,tr⟩ := find_function_inject env h.agr h.glob hf
  obtain ⟨pos,hra⟩ := RA (h.code tail)
  refine one_step (.exec_Mcall _ _ _ _ _ _ _ _ _ _ _ (agrees find tr) des h.find hra)
    (.call _ _ _ _ _ _ _ _ j tfd ?_ tr find h.agr ?_)
  · exact .cons f sp ls c cs fb sp' (.Vptr fb pos) cs' _ tf (tail_of_tail tail) h.find h.tr h.map
      trivial h.agl (.inl (Bounds.call_area cfg f _ _ (mem_of_tail tail))) h.stk
  · have := (sep_swap _ _ _).1.1 _ h.mem
    exact (sepconj_morph_imp (massert_imp_refl _) (sep_assoc_imp₂ _ _ _)).1 _ this

theorem sim_tailcall (env : EnvMatch cfg ge te) (h : Here cfg ge te cs f sp ls m cs' fb sp' rs m' j tf)
    {ros : Sum Mreg Ident} {fd : Linear.Fundef} (zero : size_arguments cfg (Linear.funsig fd) = 0)
    (hf : Linear.find_function ge ros (LTL.return_regs (Linear.parent_locset cs) ls) = some fd)
    (free : Mem.free m sp 0 f.fn_stacksize = some m₁) :
    Reaches cfg ext ra ge te [] (.Callstate cs fd (LTL.return_regs (Linear.parent_locset cs) ls) m₁)
      (.State cs' fb (.Vptr sp' 0) (transl_code (make_env (Bounds.function_bounds cfg f))
        (.Ltailcall (Linear.funsig fd) ros :: c)) rs m') := by
  obtain ⟨rs₁,n,link,ret,free',steps,agr,mem⟩ := leave ext ra te
    h.tr h.mem h.agr h.agl h.map free
  obtain ⟨b,tfd,des,find,tr⟩ := find_function_inject env agr mem.2.1.2.1 hf
  exact steps_then (steps _ _ _) (.exec_Mtailcall _ _ _ _ _ _ _ _ _ _ _ _ (agrees find tr) des h.find link ret free')
    (.call _ _ _ _ _ _ _ _ j tfd (h.stk.resign (zero_size_arguments_tailcall_possible cfg _ zero))
      tr find agr mem)

theorem same_sig (h : transf_function cfg f = .ok tf) : tf.fn_sig = f.fn_sig := by
  have := (transf_function_inv h).2.2
  rw [this]

/-! ### The physical convention

    Both languages lose the same values. -/

theorem _root_.LCC.ARM.Val.inject.filtered {j : Meminj} (k : Kind) {v w : Val} (h : Val.inject j v w)
    (e : k.filter v = v) (ne : k.filter v ≠ .Vundef) : Val.inject j (k.filter v) (k.filter w) := by
  rw [e] at ne ⊢
  cases k
  · exact h
  · cases v <;> first | (cases h; constructor) | cases e | exact absurd rfl ne
  · cases v <;> first | (cases h; constructor) | cases e | exact absurd rfl ne
  · rw [Kind.filter_lost] at e; exact absurd e.symm ne

theorem agr_args {j : Meminj} {ls : Linear.locset} {rs : Mach.regset} (sg : Signature)
    (h : agree_regs j ls rs) :
    agree_regs j (Passing.argLocs sg ls) (Passing.argRegs sg rs) := fun r =>
  Passing.args_related (R := Val.inject j) .undef (fun k _ _ h e n => h.filtered k e n) (h r)

theorem agr_results {j : Meminj} {ls : Linear.locset} {rs : Mach.regset} (sg : Signature)
    (h : agree_regs j ls rs) :
    agree_regs j (Passing.resultLocs sg ls) (Passing.resultRegs sg rs) := fun r =>
  Passing.results_related (R := Val.inject j) .undef (fun k _ _ h e n => h.filtered k e n) (h r)

theorem sim_return (h : Here cfg ge te cs f sp ls m cs' fb sp' rs m' j tf)
    (free : Mem.free m sp 0 f.fn_stacksize = some m₁) :
    Reaches cfg ext ra ge te [] (.Returnstate cs (Passing.resultLocs f.fn_sig
        (LTL.return_regs (Linear.parent_locset cs) ls)) m₁)
      (.State cs' fb (.Vptr sp' 0) (transl_code (make_env (Bounds.function_bounds cfg f))
        (.Lreturn :: c)) rs m') := by
  obtain ⟨rs₁,n,link,ret,free',steps,agr,mem⟩ := leave ext ra te
    h.tr h.mem h.agr h.agl h.map free
  exact steps_then (steps _ _ _) (.exec_Mreturn _ _ _ _ _ _ _ _ _ h.find link ret free')
    (.ret _ _ _ _ _ _ j f.fn_sig h.stk (same_sig h.tr ▸ agr_results _ agr) mem)

theorem sim_resume {ls₀ : Linear.locset} {v : Val} {s : Mach.State}
    (cs₀ : agree_callee_save ls ls₀) (out : Lineartyping.outgoing_undef ls)
    (h : match_states cfg ge te (.Returnstate (.Stackframe f v ls₀ c :: cs) ls m) s) :
    Reaches cfg ext ra ge te [] (.State cs f v c ls m) s := by
  cases h with | ret _ _ _ cs'' rs m' j sg stk agr mem =>
  cases stk with | cons _ sp _ _ _ fb sp' ret cs' _ tf tail find tr map tret agl args rest =>
  have mem := (sepconj_morph_imp (massert_imp_refl _) (sep_assoc_imp₁ _ _ _)).1 _ mem
  have mem := (sep_swap _ _ _).1.1 _ mem
  refine one_step (.exec_return _ _ _ _ _ _ _) (.state _ _ _ _ _ _ _ _ _ _ _ j tf
    ⟨rest,tr,find,agr,agl.returned cs₀,map,?_⟩ tail)
  refine frame_exten mem (fun _ _ => id) (fun sl ofs ty n => ?_) (fun _ _ => rfl)
  cases sl with
  | Incoming => exact absurd rfl n
  | Local => exact .inr (cs₀ (.S .Local ofs ty) (by simp [callee_save_loc]))
  | Outgoing => exact .inl (out ty ofs)

/-! ## External calls -/

theorem sim_builtin (env : EnvMatch cfg ge te) (E : ExternalInjects ext)
    (h : Here cfg ge te cs f sp ls m cs' fb sp' rs m' j tf) {ef : ExternalFunction}
    {args : List (BuiltinArg Loc)} {res : BuiltinRes Mreg} {vs : List Val} {t : Trace}
    (tail : .Lbuiltin ef args res :: c <:+ f.fn_code)
    (wt : Lineartyping.wt_instr cfg f (.Lbuiltin ef args res) = true)
    (ha : args.mapM (eval_builtin_arg cfg ge.symbols ls (.Vptr sp 0) m) = some vs)
    (call : ext ef ge.toSenv vs m t v m₁) :
    Reaches cfg ext ra ge te t (.State cs f (.Vptr sp 0) c
        (Locmap.setres res v (LTL.undef_regs (destroyed_by_builtin ef) ls)) m₁)
      (.State cs' fb (.Vptr sp' 0) (transl_code (make_env (Bounds.function_bounds cfg f))
        (.Lbuiltin ef args res :: c)) rs m') := by
  simp only [Lineartyping.wt_instr,Bool.and_eq_true,List.all_eq_true] at wt
  have bounds := Bounds.function_is_within_bounds cfg f _ (mem_of_tail tail)
  obtain ⟨tvs,ht,iargs⟩ := builtin_args_inject h.sym h.inj h.mem.1 h.map h.agr
    wt.2 (fun sl ofs ty hl => bounds.2.1 sl ofs ty hl) ha
  have mem : m' ⊨ minjection j m ** globals ge j ** (frame cfg (Bounds.function_bounds cfg f) j sp' ls
      (Linear.parent_locset cs) (Mach.parent_sp cs') (Mach.parent_ra cs') ** stack cfg j cs cs') := by
    refine sep_globals.mpr ⟨h.glob,?_⟩
    have a := (sepconj_morph_imp (massert_imp_refl _) (sep_assoc_imp₂ _ _ _)).1 _
      ((sep_swap _ _ _).1.1 _ h.mem)
    exact sep_drop2 ((sepconj_morph_imp (massert_imp_refl _) (sep_comm_imp _ _)).1 _ a)
  obtain ⟨j',tv,n,call',iv,mem,up,sep⟩ := external_call_parallel_rule E call mem iargs
  rw [← env.senv] at call'
  rw [← env.symbols] at ht
  have mem : n ⊨ frame cfg (Bounds.function_bounds cfg f) j' sp' ls
      (Linear.parent_locset cs) (Mach.parent_sp cs') (Mach.parent_ra cs') **
      minjection j' m₁ ** stack cfg j' cs cs' ** globals ge j' := by
    -- move the global environment to the end, then grow the injection
    have a := (sepconj_morph_imp (massert_imp_refl _) (sep_comm_imp _ _)).1 _ mem
    have a := (sepconj_morph_imp (massert_imp_refl _) (sep_assoc_imp₁ _ _ _)).1 _ a
    have a := frame_incr ((sep_swap _ _ _).1.1 _ a) up
    have a := (sep_swap23 _ _ _ _).1.1 _ a
    have a := stack_incr up ((sep_swap _ _ _).1.1 _ a)
    exact (sep_swap23 _ _ _ _).1.1 _ ((sep_swap _ _ _).1.1 _ a)
  have here : Here cfg ge te cs f sp ls m₁ cs' fb sp' rs n j' tf :=
    ⟨h.stk.incr up,h.tr,h.find,h.agr.incr up,h.agl,up _ _ _ h.map,mem⟩
  have regs : ∀ r ∈ params_of_builtin_res res ++ destroyed_by_builtin ef,
      Within (Bounds.function_bounds cfg f) r := bounds.1
  exact one_step (.exec_Mbuiltin _ _ _ _ _ _ _ _ _ _ _ _ _ _ ht call' rfl)
    (.state _ _ _ _ _ _ _ _ _ _ _ _ _
      ((here.undef _ fun r hr => regs r (List.mem_append_right _ hr)).setres res iv
        fun r hr => regs r (List.mem_append_left _ hr)) (tail_of_tail tail))

theorem sim_external (env : EnvMatch cfg ge te) (E : ExternalInjects ext) {ef : ExternalFunction}
    {t : Trace} {s : Mach.State}
    (args : Lineartyping.agree_outgoing_arguments cfg (ef_sig ef) ls (Linear.parent_locset cs))
    (call : ext ef ge.toSenv ((loc_arguments cfg (ef_sig ef)).map fun p =>
      Locmap.getpair p (Passing.argLocs (ef_sig ef) ls)) m t v m₁)
    (h : match_states cfg ge te (.Callstate cs (.External ef) ls m) s) :
    Reaches cfg ext ra ge te t (.Returnstate cs (Passing.resultLocs (ef_sig ef)
        (Locmap.setpair (loc_result cfg (ef_sig ef)) v
          (LTL.undef_caller_save_regs (Passing.argLocs (ef_sig ef) ls)))) m₁) s := by
  cases h with | call _ _ _ _ cs' fb rs m' j tfd stk tr find agr mem =>
  cases tr
  obtain ⟨tvs,ht,iargs⟩ := extcall_arguments_inject stk mem.2.1 (agr_args _ agr) (Lineartyping.outgoing_argLocs args)
  have mem := (sepconj_morph_imp (massert_imp_refl _) (sep_comm_imp _ _)).1 _ mem
  obtain ⟨j',tv,n,call',iv,mem,up,sep⟩ := external_call_parallel_rule E call mem iargs
  rw [← env.senv] at call'
  have mem := (sepconj_morph_imp (massert_imp_refl _) (sep_comm_imp _ _)).1 _ mem
  have mem := stack_incr up ((sep_swap _ _ _).1.1 _ mem)
  exact one_step (.exec_function_external _ _ _ _ _ _ _ _ _ _ find ht call' rfl)
    (.ret _ _ _ _ _ _ j' _ (stk.incr up)
      (agr_results _ ((((agr_args _ agr).incr up).undef_caller_save).setpair _ iv)) ((sep_swap _ _ _).1.1 _ mem))

/-! ## Function entry -/

/-- The memory has at least the blocks below N. -/
def since (N : Block) : Massert where
  m_pred m := Pos.le N m.nextblock
  m_footprint _ _ := False
  m_invar _ _ h u := Pos.le_trans h u.unchanged_on_nextblock
  m_valid _ _ _ _ h := h.elim

theorem sim_function (cc : agree_callee_save ls (Linear.parent_locset cs))
    (args : Lineartyping.agree_outgoing_arguments cfg f.fn_sig ls (Linear.parent_locset cs))
    (wt : Lineartyping.wt_locset ls) (al : Mem.alloc m 0 f.fn_stacksize = (m₁,sp)) {s : Mach.State}
    (h : match_states cfg ge te (.Callstate cs (.Internal f) ls m) s) :
    Reaches cfg ext ra ge te [] (.State cs f (.Vptr sp 0) f.fn_code
      (LTL.undef_regs destroyed_at_function_entry (LTL.call_regs (Passing.argLocs f.fn_sig ls))) m₁) s := by
  cases h with | call _ _ _ _ cs' fb rs m' j tfd stk tr find agr mem =>
  simp only [transf_fundef,transf_partial_fundef] at tr
  cases e : transf_function cfg f with
  | error => simp [e] at tr
  | ok tf =>
  simp [e] at tr
  subst tr
  have glob : m' ⊨ globals ge j := mem.2.1.2.1
  have mem : m' ⊨ minjection j m ** stack cfg j cs cs' ** since m'.nextblock :=
    ⟨mem.1,⟨mem.2.1.1,Pos.le_refl _,fun _ _ _ x => x.elim⟩,
      fun b o x y => mem.2.2 b o x (y.elim .inl False.elim)⟩
  obtain ⟨j',sp',n₁,n₂,n₃,n,ha,hl,hr,steps,agr',agl,after,up,sep,new⟩ :=
    enter ext ra te e mem al (agr_args f.fn_sig agr) (Lineartyping.saved_argLocs cc)
      (Lineartyping.outgoing_argLocs args) (Lineartyping.wt_argLocs wt) stk.type_sp stk.type_ra
  have a := (sep_swap23 _ _ _ _).1.1 _ after
  have a := stack_incr up ((sep_swap _ _ _).1.1 _ a)
  have a := (sep_swap23 _ _ _ _).1.1 _ ((sep_swap _ _ _).1.1 _ a)
  have later : Pos.le m'.nextblock n.nextblock := a.2.1.2.1.2.1
  have glob' : n ⊨ globals ge j' := by
    obtain ⟨bound,le,g⟩ := globals_incr glob up sep
    exact ⟨bound,Pos.le_trans le later,g⟩
  have last : n ⊨ frame cfg (Bounds.function_bounds cfg f) j' sp'
      (LTL.undef_regs destroyed_at_function_entry (LTL.call_regs (Passing.argLocs f.fn_sig ls)))
      (Linear.parent_locset cs) (Mach.parent_sp cs') (Mach.parent_ra cs') ** minjection j' m₁ ** stack cfg j' cs cs' **
        globals ge j' :=
    ⟨a.1,⟨a.2.1.1,⟨a.2.1.2.1.1,glob',fun _ _ _ x => x.elim⟩,
      fun b o x y => a.2.1.2.2 b o x (y.elim .inl False.elim)⟩,
      fun b o x y => a.2.2 b o x (y.elim .inl fun y => .inr (y.elim .inl False.elim))⟩
  exact step_then (.exec_function_internal _ _ _ _ _ _ _ _ _ _ find ha hl hr (by rw [same_sig e])) (steps _ _)
    (.state _ _ _ _ _ _ _ _ _ _ _ j' tf ⟨stk.incr up,e,find,agr',agl,new,last⟩ (List.suffix_refl _))

end LCC.ARM.Stacking
