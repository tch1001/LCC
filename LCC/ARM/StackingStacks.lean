/- The call stacks of Linear and ARM Mach, outgoing arguments, function
   designators and builtin arguments (backend/Stackingproof.v). -/
import LCC.ARM.StackingEntry
import LCC.ARM.StackingProgram
import LCC.ARM.EvalInject

namespace LCC.ARM.Stacking

open LCC.Separation hiding minjection alloc_parallel_rule free_parallel_rule contains hasvalue
open LCC.ARM.Separation

variable [Mach.Host] {cfg : Config} {j j' : Meminj} {m m' : Mem} {P : Massert}
  {cs : List Linear.Stackframe} {cs' : List Mach.Stackframe} {sg : Signature}
  {ge : Linear.genv} {te : Mach.genv} {ls ls₀ : Linear.locset} {rs : Mach.regset}
  {f : Linear.Function} {tf : Mach.Function}

/-- All activation records below the current one. -/
def stack (cfg : Config) (j : Meminj) : List Linear.Stackframe → List Mach.Stackframe → Massert
  | [],[] => pure True
  | .Stackframe f _ ls _ :: cs, .Stackframe _ (.Vptr sp' _) _ _ :: cs' =>
      frame cfg (Bounds.function_bounds cfg f) j sp' ls (Linear.parent_locset cs)
        (Mach.parent_sp cs') (Mach.parent_ra cs') ** stack cfg j cs cs'
  | _,_ => pure False

/-- The part of the correspondence that does not depend on memory. -/
inductive match_stacks (cfg : Config) (te : Mach.genv) (j : Meminj) :
    List Linear.Stackframe → List Mach.Stackframe → Signature → Prop where
  | nil (sg : Signature) (tail : tailcall_possible cfg sg) : match_stacks cfg te j [] [] sg
  | cons (f : Linear.Function) (sp : Block) (ls : Linear.locset) (c : Linear.Code)
      (cs : List Linear.Stackframe) (fb sp' : Block) (ret : Val) (cs' : List Mach.Stackframe)
      (sg : Signature) (tf : Mach.Function) (tail : c <:+ f.fn_code)
      (find : te.find_funct_ptr fb = some (.Internal tf)) (tr : transf_function cfg f = .ok tf)
      (map : j sp = some (sp',(make_env (Bounds.function_bounds cfg f)).fe_stack_data))
      (tret : ret.has_type Tptr) (agl : agree_locs cfg f ls (Linear.parent_locset cs))
      (args : size_arguments cfg sg ≤ (Bounds.function_bounds cfg f).bound_outgoing ∨
        tailcall_possible cfg sg)
      (rest : match_stacks cfg te j cs cs' f.fn_sig) :
      match_stacks cfg te j (.Stackframe f (.Vptr sp 0) ls c :: cs)
        (.Stackframe fb (.Vptr sp' 0) ret
          (transl_code (make_env (Bounds.function_bounds cfg f)) c) :: cs') sg

theorem stack_incr (up : inject_incr j j') :
    ∀ {cs cs'} {P : Massert}, (m ⊨ stack cfg j cs cs' ** P) → m ⊨ stack cfg j' cs cs' ** P
  | [],[],_,h => h
  | [],_ :: _,_,h => h
  | _ :: _,[],_,h => h
  | .Stackframe f _ ls _ :: cs,.Stackframe _ sp' _ _ :: cs',P,h => by
    cases sp' <;> try exact h
    next sp' o =>
    have g := frame_incr ((sep_assoc_imp₁ _ _ P).1 _ h) up
    have g := stack_incr up ((sep_swap _ _ P).1.1 _ g)
    exact (sep_assoc_imp₂ _ _ P).1 _ ((sep_swap _ _ P).1.1 _ g)

theorem match_stacks.incr (h : match_stacks cfg te j cs cs' sg) (up : inject_incr j j') :
    match_stacks cfg te j' cs cs' sg := by
  induction h with
  | nil sg t => exact .nil sg t
  | cons f sp ls c cs fb sp' ret cs' sg tf tail find tr map tret agl args rest ih =>
    exact .cons f sp ls c cs fb sp' ret cs' sg tf tail find tr (up _ _ _ map) tret agl args ih

/-- A tail call to a function without stack arguments keeps the stack. -/
theorem match_stacks.resign (h : match_stacks cfg te j cs cs' sg) {sg' : Signature}
    (t : tailcall_possible cfg sg') : match_stacks cfg te j cs cs' sg' := by
  cases h with
  | nil => exact .nil sg' t
  | cons f sp ls c cs fb sp' ret cs' _ tf tail find tr map tret agl args rest =>
    exact .cons f sp ls c cs fb sp' ret cs' sg' tf tail find tr map tret agl (.inr t) rest

theorem match_stacks.type_sp (h : match_stacks cfg te j cs cs' sg) :
    (Mach.parent_sp cs').has_type Tptr := by
  cases h with
  | nil => exact Mach.Host.sp_type
  | cons => trivial

theorem match_stacks.type_ra (h : match_stacks cfg te j cs cs' sg) :
    (Mach.parent_ra cs').has_type Tptr := by
  cases h with
  | nil => trivial
  | cons => assumption

/-! ## Outgoing arguments in the caller's frame -/

theorem outgoing_arg (h : match_stacks cfg te j cs cs' sg) (mem : m ⊨ stack cfg j cs cs' ** P)
    {ofs : Int} {ty : Typ} (i : Loc.S .Outgoing ofs ty ∈ regs_of_rpairs (loc_arguments cfg sg)) :
    ∃ v, Mach.load_stack cfg m (Mach.parent_sp cs') ty (I32.repr (offset_arg ofs)) = some v ∧
      Val.inject j (Linear.parent_locset cs (.S .Outgoing ofs ty)) v := by
  cases h with
  | nil _ t => exact (t _ i).elim
  | cons f sp ls c cs fb sp' ret cs' sg tf tail find tr map tret agl args rest =>
    rcases args with args|t
    · have ac := loc_arguments_acceptable_2 cfg sg _ i
      have ok : SlotOk (Bounds.function_bounds cfg f) .Outgoing ofs ty :=
        ⟨rfl,ac.1,ac.2,Int.le_trans (loc_arguments_bounded cfg _ _ _ i) args⟩
      obtain ⟨v,ld,i⟩ := Frame.get ((sep_assoc_imp₁ _ _ P).1 _ mem).1 ok
      simp only [position] at ld
      exact ⟨v,ld,i⟩
    · exact (t _ i).elim

theorem extcall_arg_inject (h : match_stacks cfg te j cs cs' sg) (mem : m ⊨ stack cfg j cs cs' ** P)
    (agr : agree_regs j ls rs)
    (args : Lineartyping.agree_outgoing_arguments cfg sg ls (Linear.parent_locset cs)) {l : Loc}
    (i : l ∈ regs_of_rpairs (loc_arguments cfg sg)) :
    ∃ v, Mach.extcall_arg cfg rs m (Mach.parent_sp cs') l = some v ∧ Val.inject j (ls l) v := by
  have ac := loc_arguments_acceptable_2 cfg sg _ i
  cases l with
  | R r => exact ⟨_,rfl,agr r⟩
  | S sl ofs ty =>
    cases sl with
    | Local => exact ac.elim
    | Incoming => exact ac.elim
    | Outgoing => rw [args ty ofs i]; exact outgoing_arg h mem i

theorem extcall_arguments_inject (h : match_stacks cfg te j cs cs' sg)
    (mem : m ⊨ stack cfg j cs cs' ** P) (agr : agree_regs j ls rs)
    (args : Lineartyping.agree_outgoing_arguments cfg sg ls (Linear.parent_locset cs)) :
    ∃ vs, Mach.extcall_arguments cfg rs m (Mach.parent_sp cs') sg = some vs ∧
      Val.inject_list j ((loc_arguments cfg sg).map fun p => Locmap.getpair p ls) vs := by
  have aux : ∀ l : List (Rpair Loc), (∀ p ∈ l, p ∈ loc_arguments cfg sg) →
      ∃ vs, l.mapM (Mach.extcall_arg_pair cfg rs m (Mach.parent_sp cs')) = some vs ∧
        Val.inject_list j (l.map fun p => Locmap.getpair p ls) vs := by
    intro l
    induction l with
    | nil => intro _; exact ⟨[],rfl,.nil⟩
    | cons p l ih =>
      intro sub
      obtain ⟨vs,e,i⟩ := ih fun q hq => sub q (.tail _ hq)
      have part : ∀ x ∈ regs_of_rpair p, ∃ v,
          Mach.extcall_arg cfg rs m (Mach.parent_sp cs') x = some v ∧ Val.inject j (ls x) v :=
        fun x hx => extcall_arg_inject h mem agr args (in_regs_of_rpairs hx (sub p (.head _)))
      have one : ∃ v, Mach.extcall_arg_pair cfg rs m (Mach.parent_sp cs') p = some v ∧
          Val.inject j (Locmap.getpair p ls) v := by
        cases p with
        | One x => exact part x (by simp [regs_of_rpair])
        | Twolong hi lo =>
          obtain ⟨a,ha,ia⟩ := part hi (by simp [regs_of_rpair])
          obtain ⟨b,hb,ib⟩ := part lo (by simp [regs_of_rpair])
          exact ⟨_,by simp only [Mach.extcall_arg_pair,ha,hb]; rfl,ia.longofwords ib⟩
      obtain ⟨v,ev,iv⟩ := one
      exact ⟨v :: vs,by simp [List.mapM_cons,ev,e],.cons iv i⟩
  exact aux _ fun _ => id

/-! ## Function designators -/

theorem function_block (g : m ⊨ globals ge j) {b : Block} {fd : Linear.Fundef}
    (h : ge.find_funct_ptr b = some fd) : j b = some (b,0) := by
  obtain ⟨_,_,g⟩ := g
  exact g.domain b (g.defs b _ (Genv.funct_ptr_def h))

theorem find_function_inject (env : EnvMatch cfg ge te) (agr : agree_regs j ls rs)
    (g : m ⊨ globals ge j) {ros : Sum Mreg Ident} {fd : Linear.Fundef}
    (h : Linear.find_function ge ros ls = some fd) :
    ∃ b tfd, Mach.find_function_ptr te ros rs = some b ∧ te.find_funct_ptr b = some tfd ∧
      transf_fundef cfg fd = .ok tfd := by
  obtain ⟨b,hb,des⟩ := Lineartyping.find_function_inv h
  obtain ⟨tfd,find,tr⟩ := env.funcs b fd hb
  refine ⟨b,tfd,?_,find,tr⟩
  cases ros with
  | inr id => exact (congrFun env.symbols id).trans des
  | inl r =>
    have i := agr r
    dsimp only at des
    rw [des] at i
    have map := function_block g hb
    simp only [Mach.find_function_ptr]
    generalize rs r = x at i ⊢
    cases i with | ptr _ _ b' o' d map' shift =>
    rw [map] at map'; cases map'
    subst shift
    rfl

/-! ## Builtin arguments -/

/-- What a translated argument reads for a source location. -/
def argument (cfg : Config) (fe : FrameEnv) (rs : Mach.regset) (sp : Val) (m : Mem) : Loc → Val
  | .R r => rs r
  | .S .Local ofs ty =>
    (Memory.loadv cfg (chunk_of_type ty) m (Val.offset_ptr sp (I32.repr (offset_local fe ofs)))).getD .Vundef
  | _ => .Vint 0

theorem builtin_arg_eval {fe : FrameEnv} {sp : Block} {a : BuiltinArg Loc} (syms : Symbols)
    (ok : ∀ ofs ty, Loc.S .Local ofs ty ∈ params_of_builtin_arg a →
      (Memory.loadv cfg (chunk_of_type ty) m
        (Val.offset_ptr (.Vptr sp 0) (I32.repr (offset_local fe ofs)))).isSome) :
    eval_builtin_arg cfg syms rs (.Vptr sp 0) m (transl_builtin_arg fe a) =
      eval_builtin_arg cfg syms (argument cfg fe rs (.Vptr sp 0) m)
        (.Vptr sp (I32.repr fe.fe_stack_data)) m a := by
  have base : ∀ o, Val.offset_ptr (.Vptr sp 0) (I32.add o (I32.repr fe.fe_stack_data)) =
      Val.offset_ptr (.Vptr sp (I32.repr fe.fe_stack_data)) o := by
    intro o
    simp only [Val.offset_ptr]
    rw [show (0 : Ptrofs) = I32.zero from rfl,I32.add_zero_l,I32.add_commut]
  induction a with
  | BA l =>
    cases l with
    | R r => rfl
    | S sl ofs ty =>
      cases sl with
      | Local =>
        have h := ok ofs ty (by simp [params_of_builtin_arg])
        simp only [transl_builtin_arg,eval_builtin_arg,argument]
        obtain ⟨v,e⟩ := Option.isSome_iff_exists.mp h
        rw [e]; rfl
      | _ => rfl
  | BA_loadstack | BA_addrstack => simp only [transl_builtin_arg,eval_builtin_arg,base]
  | BA_splitlong a b iha ihb | BA_addptr a b iha ihb =>
    simp only [transl_builtin_arg,eval_builtin_arg]
    rw [iha fun ofs ty h => ok ofs ty (by simp [params_of_builtin_arg,h]),
      ihb fun ofs ty h => ok ofs ty (by simp [params_of_builtin_arg,h])]
  | _ => rfl

theorem builtin_args_inject {syms : Symbols} {sp sp' : Block} {parent ret : Val} {m₀ : Mem}
    {args : List (BuiltinArg Loc)} {vs : List Val}
    (sym : ∀ id b, syms id = some b → j b = some (b,0)) (mem : Inject j m₀ m)
    (fr : Frame cfg (Bounds.function_bounds cfg f) j sp' ls ls₀ parent ret m)
    (map : j sp = some (sp',(make_env (Bounds.function_bounds cfg f)).fe_stack_data))
    (agr : agree_regs j ls rs)
    (valid : ∀ l ∈ params_of_builtin_args args, Lineartyping.loc_valid cfg f l = true)
    (bound : ∀ sl ofs ty, Loc.S sl ofs ty ∈ params_of_builtin_args args →
      Bounds.slot_within_bounds (Bounds.function_bounds cfg f) sl ofs ty)
    (ev : args.mapM (eval_builtin_arg cfg syms ls (.Vptr sp 0) m₀) = some vs) :
    ∃ tvs, (args.map (transl_builtin_arg (make_env (Bounds.function_bounds cfg f)))).mapM
        (eval_builtin_arg cfg syms rs (.Vptr sp' 0) m) = some tvs ∧ Val.inject_list j vs tvs := by
  let b := Bounds.function_bounds cfg f
  have stk : Val.inject j (.Vptr sp 0) (.Vptr sp' (I32.repr (make_env b).fe_stack_data)) :=
    .ptr _ _ _ _ _ map (I32.add_zero_l _).symm
  induction args generalizing vs with
  | nil => cases ev; exact ⟨[],rfl,.nil⟩
  | cons a l ih =>
    rw [List.mapM_cons] at ev
    obtain ⟨x,hx,rest⟩ := Option.bind_eq_some_iff.mp ev
    obtain ⟨xs,hs,e⟩ := Option.bind_eq_some_iff.mp rest
    cases e
    have inl : ∀ x ∈ params_of_builtin_arg a, x ∈ params_of_builtin_args (a :: l) := by
      intro x h; exact List.mem_flatMap.mpr ⟨a,.head _,h⟩
    have inr : ∀ x ∈ params_of_builtin_args l, x ∈ params_of_builtin_args (a :: l) := by
      intro x h
      obtain ⟨y,hy,h⟩ := List.mem_flatMap.mp h
      exact List.mem_flatMap.mpr ⟨y,.tail _ hy,h⟩
    obtain ⟨ys,tys,is⟩ := ih (fun l h => valid l (inr _ h)) (fun s o t h => bound s o t (inr _ h)) hs
    have slot : ∀ ofs ty, Loc.S .Local ofs ty ∈ params_of_builtin_arg a →
        ∃ v, Memory.loadv cfg (chunk_of_type ty) m
          (Val.offset_ptr (.Vptr sp' 0) (I32.repr (offset_local (make_env b) ofs))) = some v ∧
          Val.inject j (ls (.S .Local ofs ty)) v := by
      intro ofs ty h
      obtain ⟨v,ld,i⟩ := fr.get (sl := .Local)
        (SlotOk.checked (show Lineartyping.slot_valid cfg f .Local ofs ty = true from valid _ (inl _ h))
          rfl (bound _ _ _ (inl _ h)))
      simp only [position] at ld
      exact ⟨v,ld,i⟩
    obtain ⟨y,hy,iy⟩ := eval_builtin_arg_inject
      (rs' := argument cfg (make_env b) rs (.Vptr sp' 0) m) sym mem stk (by
        intro r h
        cases r with
        | R r => exact agr r
        | S sl ofs ty =>
          have := valid _ (inl _ h)
          cases sl <;> simp only [Lineartyping.loc_valid] at this <;> try contradiction
          obtain ⟨v,e,i⟩ := slot ofs ty h
          simp only [argument,e]
          exact i) hx
    rw [← builtin_arg_eval syms fun ofs ty h => by
      obtain ⟨v,e,_⟩ := slot ofs ty h; rw [e]; rfl] at hy
    exact ⟨y :: ys,by simp only [List.map_cons,List.mapM_cons]; rw [hy,tys]; rfl,.cons iy is⟩

end LCC.ARM.Stacking
