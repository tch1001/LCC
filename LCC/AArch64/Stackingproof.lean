/- Simulation of Linear by Mach after AArch64 Stacking. Specialization
   of CompCert backend/Stackingproof.v and LCC.Backend.Stackingproof. -/
import LCC.AArch64.StackingFrames
import LCC.AArch64.StackingExternal
import LCC.AArch64.EvalInject
import LCC.AArch64.EvalProof

namespace LCC.AArch64.Stackingproof
open Bounds Separation

variable [abi : ABI] [Mach.Origin]

section Preservation

variable (prog : Linear.program) (tprog : Mach.program)
variable (TRANSF : match_prog prog tprog)
include TRANSF

private abbrev ge := Genv.globalenv prog
private abbrev tge := Genv.globalenv tprog

omit [Mach.Origin] in
/-- Global symbols are unchanged by stacking. -/
theorem symbols_preserved (id : Ident) :
    Genv.find_symbol (tge tprog) id = Genv.find_symbol (ge prog) id :=
  Genv.find_symbol_transf_partial Stacking.transf_fundef TRANSF id

omit [Mach.Origin] in
/-- The source and target symbol environments are equivalent. -/
theorem senv_preserved :
    Senv.equiv (Genv.to_senv (ge prog)) (Genv.to_senv (tge tprog)) :=
  Genv.senv_transf_partial Stacking.transf_fundef TRANSF

omit [Mach.Origin] in
/-- Lookup by value returns a translated function. -/
theorem functions_translated {v : Val} {f : Linear.fundef}
    (hfind : Genv.find_funct (ge prog) v = some f) :
    ∃ tf, Genv.find_funct (tge tprog) v = some tf ∧
      Stacking.transf_fundef f = .ok tf :=
  Genv.find_funct_transf_partial Stacking.transf_fundef TRANSF hfind

omit [Mach.Origin] in
/-- Lookup by code pointer returns a translated function. -/
theorem function_ptr_translated {b : Block} {f : Linear.fundef}
    (hfind : Genv.find_funct_ptr (ge prog) b = some f) :
    ∃ tf, Genv.find_funct_ptr (tge tprog) b = some tf ∧
      Stacking.transf_fundef f = .ok tf :=
  Genv.find_funct_ptr_transf_partial Stacking.transf_fundef TRANSF hfind

omit [Mach.Origin] in
omit TRANSF in
/-- Function signatures are preserved by the partial fundef translation. -/
theorem sig_preserved {f : Linear.fundef} {tf : Mach.fundef}
    (htrans : Stacking.transf_fundef f = .ok tf) :
    Mach.funsig tf = Linear.funsig f := by
  cases f with
  | Internal fn =>
      simp only [Stacking.transf_fundef, transf_partial_fundef] at htrans
      cases hfn : Stacking.transf_function fn with
      | error msg => simp [hfn] at htrans
      | ok tfn =>
          simp [hfn] at htrans
          subst tf
          simp only [Mach.funsig, Linear.funsig]
          rw [unfold_transf_function hfn]
  | External ef =>
      simp only [Stacking.transf_fundef, transf_partial_fundef,
        Res.ok.injEq] at htrans
      subst tf
      rfl

omit [Mach.Origin] in
omit TRANSF abi in
/-- A global environment assertion fixes every symbol address under its
memory injection. -/
theorem symbol_address_inject_self {j : Meminj} {m : Mem}
    (hglobal : (globalenv_inject (ge prog) j).m_pred m)
    (id : Ident) (ofs : Ptrofs) :
    Val.inject j
      (Senv.symbol_address (Genv.to_senv (ge prog)) id ofs)
      (Senv.symbol_address (Genv.to_senv (ge prog)) id ofs) := by
  obtain ⟨bound, _, hpres⟩ := hglobal
  cases hpres with
  | intro hdomain himage hsymbols hfunctions hvarinfos =>
      cases hs : Genv.find_symbol (ge prog) id with
      | none =>
          simp only [Senv.symbol_address, Genv.to_senv, hs]
          exact .val_inject_undef _
      | some b =>
          have hj := hdomain b (hsymbols id b hs)
          simp only [Senv.symbol_address, Genv.to_senv, hs]
          exact .inject_ptr b ofs b ofs 0 hj (by
            have hz : POfs.repr (0 : Int) = POfs.zero := rfl
            rw [hz, POfs.add_zero])

omit [Mach.Origin] in
omit TRANSF abi in
private theorem inject_ptr_source_inv {j : Meminj} {b : Block}
    {ofs : Ptrofs} {v : Val} (h : Val.inject j (.Vptr b ofs) v) :
    ∃ b' ofs' delta,
      v = .Vptr b' ofs' ∧ j b = some (b', delta) ∧
      ofs' = POfs.add ofs (POfs.repr delta) := by
  cases h with
  | inject_ptr _ _ b' ofs' delta hmap hoff =>
      exact ⟨b', ofs', delta, rfl, hmap, hoff⟩

omit [Mach.Origin] in
/-- Function designators evaluated through injected registers or preserved
symbols resolve to translated target functions. -/
theorem find_function_translated {j : Meminj} {ls : Locmap.t}
    {rs : Mach.regset} {m : Mem} {ros : Sum mreg Ident}
    {f : Linear.fundef} (hagregs : agree_regs j ls rs)
    (hglobal : (globalenv_inject (ge prog) j).m_pred m)
    (hfind : Linear.find_function (ge prog) ros ls = some f) :
    ∃ bf tf,
      Mach.find_function_ptr (tge tprog) ros rs = some bf ∧
      Genv.find_funct_ptr (tge tprog) bf = some tf ∧
      Stacking.transf_fundef f = .ok tf := by
  cases ros with
  | inr id =>
      simp only [Linear.find_function] at hfind
      cases hs : Genv.find_symbol (ge prog) id with
      | none => simp [hs] at hfind
      | some b =>
          simp only [hs] at hfind
          obtain ⟨tf, htfind, htrans⟩ :=
            function_ptr_translated prog tprog TRANSF hfind
          refine ⟨b, tf, ?_, htfind, htrans⟩
          simp only [Mach.find_function_ptr]
          rw [symbols_preserved prog tprog TRANSF id, hs]
  | inl r =>
      simp only [Linear.find_function] at hfind
      obtain ⟨b, hval⟩ := Genv.find_funct_inv hfind
      have hptr : Genv.find_funct_ptr (ge prog) b = some f := by
        rw [hval] at hfind
        simpa using hfind
      obtain ⟨tf, htfind, htrans⟩ :=
        function_ptr_translated prog tprog TRANSF hptr
      have hv := hagregs r
      rw [hval] at hv
      obtain ⟨b', ofs', delta, hrs, hmap, hoff⟩ :=
        inject_ptr_source_inv hv
      obtain ⟨bound, _, hpres⟩ := hglobal
      cases hpres with
      | intro hdomain himage hsymbols hfunctions hvarinfos =>
          have hself := hdomain b (hfunctions b f hptr)
          have hpairs : (b', delta) = (b, 0) :=
            Option.some.inj (hmap.symm.trans hself)
          have hb : b' = b := congrArg Prod.fst hpairs
          have hd : delta = 0 := congrArg Prod.snd hpairs
          subst b'
          subst delta
          have hz : POfs.repr (0 : Int) = POfs.zero := rfl
          rw [hz, POfs.add_zero] at hoff
          subst ofs'
          refine ⟨b, tf, ?_, htfind, htrans⟩
          simp [Mach.find_function_ptr, hrs, POfs.eq, I64.eq_true]

/-! ### Preservation of external-call arguments -/

omit TRANSF in
/-- Translation of one flattened external argument location. -/
theorem transl_external_argument {j : Meminj}
    {cs : List Linear.Stackframe} {cs' : List Mach.Stackframe}
    {sg : Signature} (hstack : match_stacks (tge tprog) j cs cs' sg)
    {ls : Locmap.t} {rs : Mach.regset}
    (hagregs : agree_regs j ls rs)
    (hagcallee : agree_callee_save ls (Linear.parent_locset cs))
    (hagargs : Lineartyping.agree_outgoing_arguments sg ls
      (Linear.parent_locset cs))
    {m' : Mem} (hsep : (stack_contents j cs cs').m_pred m')
    {l : loc} (hmem : l ∈ regs_of_rpairs (loc_arguments abi.kind sg)) :
    ∃ v, Mach.ExtcallArg rs m' (Mach.parent_sp cs') l v ∧
      Val.inject j (ls l) v := by
  have haccept := loc_arguments_acceptable_2 sg l hmem
  cases l with
  | R r =>
      exact ⟨rs r, .extcall_arg_reg r, hagregs r⟩
  | S sl ofs ty =>
      cases sl with
      | Local => exact haccept.elim
      | Incoming => exact haccept.elim
      | Outgoing =>
          cases hstack with
          | empty sg htail => exact (htail (.S .Outgoing ofs ty) hmem).elim
          | cons f sp ls₀ c cs fb sp' ra c' cs' sg trf htail hfind
              htrans hcode hinj htyRa haglocs hbounds hrest =>
              have hvalid : Lineartyping.slot_valid f .Outgoing ofs ty = true :=
                slot_outgoing_argument_valid f ofs ty sg hmem
              obtain ⟨v, hload, hinjv⟩ := frame_get_outgoing
                (P := stack_contents j cs cs') hsep
                (hbounds ofs ty hmem) hvalid
              refine ⟨v, ?_, ?_⟩
              · simpa [Mach.parent_sp, Stacking.offset_arg] using
                  Mach.ExtcallArg.extcall_arg_stack ofs ty v hload
              · rw [hagargs ty ofs hmem]
                exact hinjv

omit TRANSF in
/-- Translation of one ABI argument pair. -/
theorem transl_external_argument_pair {j : Meminj}
    {cs : List Linear.Stackframe} {cs' : List Mach.Stackframe}
    {sg : Signature} (hstack : match_stacks (tge tprog) j cs cs' sg)
    {ls : Locmap.t} {rs : Mach.regset}
    (hagregs : agree_regs j ls rs)
    (hagcallee : agree_callee_save ls (Linear.parent_locset cs))
    (hagargs : Lineartyping.agree_outgoing_arguments sg ls
      (Linear.parent_locset cs))
    {m' : Mem} (hsep : (stack_contents j cs cs').m_pred m')
    {p : Rpair loc} (hmem : p ∈ loc_arguments abi.kind sg) :
    ∃ v, Mach.ExtcallArgPair rs m' (Mach.parent_sp cs') p v ∧
      Val.inject j (Locmap.getpair p ls) v := by
  cases p with
  | One l =>
      obtain ⟨v, harg, hinj⟩ := transl_external_argument tprog
        hstack hagregs hagcallee hagargs hsep
        (in_regs_of_rpairs (x := l) (p := .One l)
          (by simp [regs_of_rpair]) hmem)
      exact ⟨v, .extcall_arg_one l v harg, hinj⟩
  | Twolong hi lo =>
      obtain ⟨vhi, hhi, hinjhi⟩ := transl_external_argument tprog
        hstack hagregs hagcallee hagargs hsep
        (in_regs_of_rpairs (x := hi) (p := .Twolong hi lo)
          (by simp [regs_of_rpair]) hmem)
      obtain ⟨vlo, hlo, hinjlo⟩ := transl_external_argument tprog
        hstack hagregs hagcallee hagargs hsep
        (in_regs_of_rpairs (x := lo) (p := .Twolong hi lo)
          (by simp [regs_of_rpair]) hmem)
      exact ⟨Val.longofwords vhi vlo,
        .extcall_arg_twolong hi lo vhi vlo hhi hlo,
        Val.longofwords_inject j _ _ _ _ hinjhi hinjlo⟩

omit TRANSF in
/-- Translation of a sublist of external-call argument pairs. -/
theorem transl_external_arguments_rec {j : Meminj}
    {cs : List Linear.Stackframe} {cs' : List Mach.Stackframe}
    {sg : Signature} (hstack : match_stacks (tge tprog) j cs cs' sg)
    {ls : Locmap.t} {rs : Mach.regset}
    (hagregs : agree_regs j ls rs)
    (hagcallee : agree_callee_save ls (Linear.parent_locset cs))
    (hagargs : Lineartyping.agree_outgoing_arguments sg ls
      (Linear.parent_locset cs))
    {m' : Mem} (hsep : (stack_contents j cs cs').m_pred m') :
    ∀ locs, locs ⊆ loc_arguments abi.kind sg →
      ∃ vl,
        ListForall2 (Mach.ExtcallArgPair rs m' (Mach.parent_sp cs'))
          locs vl ∧
        Val.inject_list j (locs.map (fun p => Locmap.getpair p ls)) vl := by
  intro locs hincl
  induction locs with
  | nil => exact ⟨[], .nil, .inject_list_nil⟩
  | cons p locs ih =>
      obtain ⟨v, harg, hinj⟩ := transl_external_argument_pair tprog
        hstack hagregs hagcallee hagargs hsep
        (hincl (List.mem_cons_self))
      obtain ⟨vl, hargs', hinjs⟩ := ih
        (fun q hq => hincl (List.mem_cons_of_mem p hq))
      exact ⟨v :: vl, .cons harg hargs', .inject_list_cons hinj hinjs⟩

omit TRANSF in
/-- All external-call arguments can be reconstructed in the target and are
injected images of their source values. -/
theorem transl_external_arguments {j : Meminj}
    {cs : List Linear.Stackframe} {cs' : List Mach.Stackframe}
    {sg : Signature} (hstack : match_stacks (tge tprog) j cs cs' sg)
    {ls : Locmap.t} {rs : Mach.regset}
    (hagregs : agree_regs j ls rs)
    (hagcallee : agree_callee_save ls (Linear.parent_locset cs))
    (hagargs : Lineartyping.agree_outgoing_arguments sg ls
      (Linear.parent_locset cs))
    {m' : Mem} (hsep : (stack_contents j cs cs').m_pred m') :
    ∃ vl, Mach.extcall_arguments abi.kind rs m' (Mach.parent_sp cs') sg vl ∧
      Val.inject_list j
        ((loc_arguments abi.kind sg).map (fun p => Locmap.getpair p ls)) vl := by
  exact transl_external_arguments_rec tprog hstack hagregs
    hagcallee hagargs hsep _ (fun _ h => h)

/-! ### Preservation of builtin arguments -/

omit [Mach.Origin] in
omit TRANSF in
/-- Evaluation of one builtin argument is preserved by frame translation
and memory injection. -/
theorem transl_builtin_arg_correct {f : Linear.Function}
    {tf : Mach.Function} (_htrans : Stacking.transf_function f = .ok tf)
    {j : Meminj} {m m' : Mem} {ls ls₀ : Locmap.t}
    {rs : Mach.regset} {sp sp' : Block} {parent retaddr : Val}
    (hinjsp : j sp = some
      (sp', (Stacklayout.make_env
        (Bounds.function_bounds f)).fe_stack_data))
    (hagregs : agree_regs j ls rs)
    (hsep : (sepconj
      (frame_contents f j sp' ls ls₀ parent retaddr)
      (sepconj (minjection j m)
        (globalenv_inject (ge prog) j))).m_pred m')
    {a : BuiltinArg loc} {v : Val}
    (heval : EvalBuiltinArg (Genv.to_senv (ge prog)) ls
      (.Vptr sp POfs.zero) m a v)
    (hvalid : ∀ l, l ∈ params_of_builtin_arg a →
      Lineartyping.loc_valid f l = true)
    (hbound : ∀ sl ofs ty,
      Loc.S sl ofs ty ∈ params_of_builtin_arg a →
      Bounds.slot_within_bounds (Bounds.function_bounds f) sl ofs ty) :
    ∃ v', EvalBuiltinArg (Genv.to_senv (ge prog)) rs
        (.Vptr sp' POfs.zero) m'
        (Stacking.transl_builtin_arg
          (Stacklayout.make_env (Bounds.function_bounds f)) a) v' ∧
      Val.inject j v v' := by
  let fe := Stacklayout.make_env (Bounds.function_bounds f)
  have hminj : (minjection j m).m_pred m' := sep_pick2 hsep
  have hglobal : (globalenv_inject (ge prog) j).m_pred m' :=
    sep_proj2 (sep_proj2 hsep)
  induction heval with
  | eval_BA x =>
      have hv := hvalid x (by simp [params_of_builtin_arg])
      cases x with
      | R r =>
          exact ⟨rs r, .eval_BA r, hagregs r⟩
      | S sl ofs ty =>
          cases sl with
          | Local =>
              have hb := hbound .Local ofs ty
                (by simp [params_of_builtin_arg])
              obtain ⟨v', hload, hinj⟩ := frame_get_local
                (P := sepconj (minjection j m)
                  (globalenv_inject (ge prog) j)) hsep hb hv
              refine ⟨v', ?_, hinj⟩
              simpa [Stacking.transl_builtin_arg, fe] using
                (EvalBuiltinArg.eval_BA_loadstack
                  (chunk_of_type ty)
                  (POfs.repr (Stacking.offset_local fe ofs)) v' hload)
          | Incoming =>
              simp [Lineartyping.loc_valid] at hv
          | Outgoing =>
              simp [Lineartyping.loc_valid] at hv
  | eval_BA_int n =>
      exact ⟨.Vint n, .eval_BA_int n, .inject_int n⟩
  | eval_BA_long n =>
      exact ⟨.Vlong n, .eval_BA_long n, .inject_long n⟩
  | eval_BA_float n =>
      exact ⟨.Vfloat n, .eval_BA_float n, .inject_float n⟩
  | eval_BA_single n =>
      exact ⟨.Vsingle n, .eval_BA_single n, .inject_single n⟩
  | eval_BA_loadstack chunk ofs value hload =>
      let ofs' := POfs.add ofs (POfs.repr fe.fe_stack_data)
      have haddr : Val.inject j
          (Val.offset_ptr (.Vptr sp POfs.zero) ofs)
          (Val.offset_ptr (.Vptr sp' POfs.zero) ofs') := by
        simpa only [Val.offset_ptr, ofs', POfs.add_commut POfs.zero,
          POfs.add_zero] using
          (Val.inject.inject_ptr sp ofs sp'
            (POfs.add ofs (POfs.repr fe.fe_stack_data))
            fe.fe_stack_data (by simpa [fe] using hinjsp) rfl)
      obtain ⟨value', hload', hinj⟩ :=
        loadv_parallel_rule hminj hload haddr
      refine ⟨value', ?_, hinj⟩
      simpa [Stacking.transl_builtin_arg, fe, ofs'] using
        (EvalBuiltinArg.eval_BA_loadstack chunk ofs' value' hload')
  | eval_BA_addrstack ofs =>
      let ofs' := POfs.add ofs (POfs.repr fe.fe_stack_data)
      have haddr : Val.inject j
          (Val.offset_ptr (.Vptr sp POfs.zero) ofs)
          (Val.offset_ptr (.Vptr sp' POfs.zero) ofs') := by
        simpa only [Val.offset_ptr, ofs', POfs.add_commut POfs.zero,
          POfs.add_zero] using
          (Val.inject.inject_ptr sp ofs sp'
            (POfs.add ofs (POfs.repr fe.fe_stack_data))
            fe.fe_stack_data (by simpa [fe] using hinjsp) rfl)
      exact ⟨Val.offset_ptr (.Vptr sp' POfs.zero) ofs',
        by simpa [Stacking.transl_builtin_arg, fe, ofs'] using
          (EvalBuiltinArg.eval_BA_addrstack ofs'),
        haddr⟩
  | eval_BA_loadglobal chunk id ofs value hload =>
      have haddr := symbol_address_inject_self prog hglobal id ofs
      obtain ⟨value', hload', hinj⟩ :=
        loadv_parallel_rule hminj hload haddr
      exact ⟨value',
        by simpa [Stacking.transl_builtin_arg] using
          (EvalBuiltinArg.eval_BA_loadglobal chunk id ofs value' hload'),
        hinj⟩
  | eval_BA_addrglobal id ofs =>
      exact ⟨Senv.symbol_address (Genv.to_senv (ge prog)) id ofs,
        by simpa [Stacking.transl_builtin_arg] using
          (EvalBuiltinArg.eval_BA_addrglobal id ofs),
        symbol_address_inject_self prog hglobal id ofs⟩
  | eval_BA_splitlong hi lo vhi vlo hhi hlo ihhi ihlo =>
      obtain ⟨vhi', hevalhi, hinjhi⟩ := ihhi
        (fun l hl => hvalid l (by
          simp only [params_of_builtin_arg, List.mem_append]
          exact Or.inl hl))
        (fun sl ofs ty hl => hbound sl ofs ty (by
          simp only [params_of_builtin_arg, List.mem_append]
          exact Or.inl hl))
      obtain ⟨vlo', hevallo, hinjlo⟩ := ihlo
        (fun l hl => hvalid l (by
          simp only [params_of_builtin_arg, List.mem_append]
          exact Or.inr hl))
        (fun sl ofs ty hl => hbound sl ofs ty (by
          simp only [params_of_builtin_arg, List.mem_append]
          exact Or.inr hl))
      exact ⟨Val.longofwords vhi' vlo',
        by simpa [Stacking.transl_builtin_arg, fe] using
          (EvalBuiltinArg.eval_BA_splitlong _ _ _ _ hevalhi hevallo),
        Val.longofwords_inject j _ _ _ _ hinjhi hinjlo⟩
  | eval_BA_addptr a₁ a₂ v₁ v₂ h₁ h₂ ih₁ ih₂ =>
      obtain ⟨v₁', heval₁, hinj₁⟩ := ih₁
        (fun l hl => hvalid l (by
          simp only [params_of_builtin_arg, List.mem_append]
          exact Or.inl hl))
        (fun sl ofs ty hl => hbound sl ofs ty (by
          simp only [params_of_builtin_arg, List.mem_append]
          exact Or.inl hl))
      obtain ⟨v₂', heval₂, hinj₂⟩ := ih₂
        (fun l hl => hvalid l (by
          simp only [params_of_builtin_arg, List.mem_append]
          exact Or.inr hl))
        (fun sl ofs ty hl => hbound sl ofs ty (by
          simp only [params_of_builtin_arg, List.mem_append]
          exact Or.inr hl))
      exact ⟨Val.addl v₁' v₂',
        EvalBuiltinArg.eval_BA_addptr _ _ _ _ heval₁ heval₂,
        Val.addl_inject j _ _ _ _ hinj₁ hinj₂⟩

omit [Mach.Origin] in
omit TRANSF in
/-- Evaluation of a list of builtin arguments is preserved. -/
theorem transl_builtin_args_correct {f : Linear.Function}
    {tf : Mach.Function} (htrans : Stacking.transf_function f = .ok tf)
    {j : Meminj} {m m' : Mem} {ls ls₀ : Locmap.t}
    {rs : Mach.regset} {sp sp' : Block} {parent retaddr : Val}
    (hinjsp : j sp = some
      (sp', (Stacklayout.make_env
        (Bounds.function_bounds f)).fe_stack_data))
    (hagregs : agree_regs j ls rs)
    (hsep : (sepconj
      (frame_contents f j sp' ls ls₀ parent retaddr)
      (sepconj (minjection j m)
        (globalenv_inject (ge prog) j))).m_pred m')
    {al : List (BuiltinArg loc)} {vl : List Val}
    (heval : EvalBuiltinArgs (Genv.to_senv (ge prog)) ls
      (.Vptr sp POfs.zero) m al vl)
    (hvalid : ∀ l, l ∈ params_of_builtin_args al →
      Lineartyping.loc_valid f l = true)
    (hbound : ∀ sl ofs ty,
      Loc.S sl ofs ty ∈ params_of_builtin_args al →
      Bounds.slot_within_bounds (Bounds.function_bounds f) sl ofs ty) :
    ∃ vl', EvalBuiltinArgs (Genv.to_senv (ge prog)) rs
        (.Vptr sp' POfs.zero) m'
        (al.map (Stacking.transl_builtin_arg
          (Stacklayout.make_env (Bounds.function_bounds f)))) vl' ∧
      Val.inject_list j vl vl' := by
  induction heval with
  | nil => exact ⟨[], .nil, .inject_list_nil⟩
  | @cons a v al vl heval htail ih =>
      obtain ⟨v', heval', hinj⟩ := transl_builtin_arg_correct prog htrans
        hinjsp hagregs hsep heval
        (fun l hl => hvalid l (by
          simp only [params_of_builtin_args, List.foldr_cons, List.mem_append]
          exact Or.inl hl))
        (fun sl ofs ty hl => hbound sl ofs ty (by
          simp only [params_of_builtin_args, List.foldr_cons, List.mem_append]
          exact Or.inl hl))
      obtain ⟨vl', htail', hinjs⟩ := ih
        (fun l hl => hvalid l (by
          simp only [params_of_builtin_args, List.foldr_cons, List.mem_append]
          exact Or.inr hl))
        (fun sl ofs ty hl => hbound sl ofs ty (by
          simp only [params_of_builtin_args, List.foldr_cons, List.mem_append]
          exact Or.inr hl))
      exact ⟨v' :: vl', .cons heval' htail',
        .inject_list_cons hinj hinjs⟩

/-! ### Matching execution states -/

omit TRANSF in
/-- Simulation relation between Linear states and their stacked Mach
counterparts. -/
inductive match_states : Linear.State → Mach.State → Prop where
  | state (cs : List Linear.Stackframe) (f : Linear.Function)
      (sp : Block) (c : Linear.code) (ls : Locmap.t) (m : Mem)
      (cs' : List Mach.Stackframe) (fb sp' : Block) (rs : Mach.regset)
      (m' : Mem) (j : Meminj) (tf : Mach.Function)
      (hstacks : match_stacks (tge tprog) j cs cs' f.fn_sig)
      (htrans : Stacking.transf_function f = .ok tf)
      (hfind : Genv.find_funct_ptr (tge tprog) fb = some (.Internal tf))
      (hagregs : agree_regs j ls rs)
      (haglocs : agree_locs f ls (Linear.parent_locset cs))
      (hinjsp : j sp = some
        (sp', (Stacklayout.make_env
          (Bounds.function_bounds f)).fe_stack_data))
      (htail : c <:+ f.fn_code)
      (hsep : (sepconj
        (frame_contents f j sp' ls (Linear.parent_locset cs)
          (Mach.parent_sp cs') (Mach.parent_ra cs'))
        (sepconj (stack_contents j cs cs')
          (sepconj (minjection j m)
            (globalenv_inject (ge prog) j)))).m_pred m') :
      match_states
        (.State cs f (.Vptr sp POfs.zero) c ls m)
        (.State cs' fb (.Vptr sp' POfs.zero)
          (Stacking.transl_code
            (Stacklayout.make_env (Bounds.function_bounds f)) c) rs m')
  | call (cs : List Linear.Stackframe) (f : Linear.fundef)
      (ls : Locmap.t) (m : Mem) (cs' : List Mach.Stackframe)
      (fb : Block) (rs : Mach.regset) (m' : Mem) (j : Meminj)
      (tf : Mach.fundef)
      (hstacks : match_stacks (tge tprog) j cs cs' (Linear.funsig f))
      (htrans : Stacking.transf_fundef f = .ok tf)
      (hfind : Genv.find_funct_ptr (tge tprog) fb = some tf)
      (hagregs : agree_regs j ls rs)
      (hsep : (sepconj (stack_contents j cs cs')
        (sepconj (minjection j m)
          (globalenv_inject (ge prog) j))).m_pred m') :
      match_states (.Callstate cs f ls m) (.Callstate cs' fb rs m')
  | return (cs : List Linear.Stackframe) (ls : Locmap.t) (m : Mem)
      (cs' : List Mach.Stackframe) (rs : Mach.regset) (m' : Mem)
      (j : Meminj) (sg : Signature)
      (hstacks : match_stacks (tge tprog) j cs cs' sg)
      (hagregs : agree_regs j ls rs)
      (hsep : (sepconj (stack_contents j cs cs')
        (sepconj (minjection j m)
          (globalenv_inject (ge prog) j))).m_pred m') :
      match_states (.Returnstate cs ls m) (.Returnstate cs' rs m')

omit [Mach.Origin] in
omit TRANSF abi in
private theorem inject_int_source_inv {j : Meminj} {n : Int32} {v : Val}
    (h : Val.inject j (.Vint n) v) : v = .Vint n := by
  cases h
  rfl

omit [Mach.Origin] in
omit TRANSF abi in
private theorem suffix_tail {A : Type u} {x : A} {xs ys : List A}
    (h : x :: xs <:+ ys) : xs <:+ ys := by
  rcases h with ⟨pre, hp⟩
  refine ⟨pre ++ [x], ?_⟩
  simpa [List.append_assoc] using hp

omit [Mach.Origin] in
omit TRANSF abi in
private theorem suffix_head_mem {A : Type u} {x : A} {xs ys : List A}
    (h : x :: xs <:+ ys) : x ∈ ys := by
  rcases h with ⟨pre, rfl⟩
  exact List.mem_append.mpr (.inr (List.mem_cons_self))

omit [Mach.Origin] in
omit TRANSF abi in
private theorem genv_symbol_address_inject_self {j : Meminj} {m : Mem}
    (hglobal : (globalenv_inject (ge prog) j).m_pred m)
    (id : Ident) (ofs : Ptrofs) :
    Val.inject j (Genv.symbol_address (ge prog) id ofs)
      (Genv.symbol_address (ge prog) id ofs) := by
  obtain ⟨bound, _, hpres⟩ := hglobal
  cases hpres with
  | intro hdomain himage hsymbols hfunctions hvarinfos =>
      cases hs : Genv.find_symbol (ge prog) id with
      | none =>
          simp only [Genv.symbol_address, hs]
          exact .val_inject_undef _
      | some b =>
          simp only [Genv.symbol_address, hs]
          have hj := hdomain b (hsymbols id b hs)
          exact .inject_ptr b ofs b ofs 0 hj (by
            have hz : POfs.repr (0 : Int) = POfs.zero := rfl
            rw [hz, POfs.add_zero])

omit [Mach.Origin] in
omit TRANSF abi in
private theorem eval_operation_inject_mem {j : Meminj} {m m' : Mem}
    {sp₁ sp₂ : Val} {op : Operation} {vl₁ vl₂ : List Val} {v : Val}
    (hglobal : (globalenv_inject (ge prog) j).m_pred m')
    (hmem : Mem.inject j m m') (hsp : Val.inject j sp₁ sp₂)
    (hvals : Val.inject_list j vl₁ vl₂)
    (heval : eval_operation (ge prog) sp₁ op vl₁ m = some v) :
    ∃ v', eval_operation (ge prog) sp₂ op vl₂ m' = some v' ∧
      Val.inject j v v' := by
  exact eval_operation_inject (genv_symbol_address_inject_self prog hglobal)
    hmem hsp hvals heval

omit [Mach.Origin] in
omit TRANSF abi in
private theorem eval_addressing_inject_mem {j : Meminj} {m' : Mem}
    {sp₁ sp₂ : Val} {addr : Addressing} {vl₁ vl₂ : List Val} {v : Val}
    (hglobal : (globalenv_inject (ge prog) j).m_pred m')
    (hsp : Val.inject j sp₁ sp₂)
    (hvals : Val.inject_list j vl₁ vl₂)
    (heval : eval_addressing (ge prog) sp₁ addr vl₁ = some v) :
    ∃ v', eval_addressing (ge prog) sp₂ addr vl₂ = some v' ∧
      Val.inject j v v' := by
  exact eval_addressing_inject (genv_symbol_address_inject_self prog hglobal)
    hsp hvals heval

omit [Mach.Origin] in
omit TRANSF abi in
private theorem inject_lessdef_right {j : Meminj} {v v₁ v₂ : Val}
    (hinj : Val.inject j v v₁) (hless : Val.lessdef v₁ v₂) :
    Val.inject j v v₂ := by
  cases hless with
  | lessdef_refl => exact hinj
  | lessdef_undef =>
      cases hinj
      exact .val_inject_undef _

omit TRANSF in
private theorem simulate_Llabel [ExternalCalls]
    (return_address_offset : Mach.Function → Mach.code → Ptrofs → Prop)
    {cs : List Linear.Stackframe} {f : Linear.Function} {sp : Block}
    {lbl : Linear.label} {c : Linear.code} {ls : Locmap.t} {m : Mem}
    {target : Mach.State}
    (hmatch : match_states prog tprog
      (.State cs f (.Vptr sp POfs.zero) (.Llabel lbl :: c) ls m) target) :
    ∃ target',
      Smallstep.Plus (Mach.Step abi.kind return_address_offset) (tge tprog)
        target E0 target' ∧
      match_states prog tprog (.State cs f (.Vptr sp POfs.zero) c ls m)
        target' := by
  cases hmatch with
  | state cs f sp code ls m cs' fb sp' rs m' j tf hstacks htrans hfind
      hagregs haglocs hinjsp htail hsep =>
      refine ⟨.State cs' fb (.Vptr sp' POfs.zero)
        (Stacking.transl_code
          (Stacklayout.make_env (Bounds.function_bounds f)) c) rs m', ?_, ?_⟩
      · exact Smallstep.plus_one (Mach.Step abi.kind return_address_offset)
          (.exec_Mlabel cs' fb (.Vptr sp' POfs.zero) lbl
            (Stacking.transl_code
              (Stacklayout.make_env (Bounds.function_bounds f)) c) rs m')
      · exact .state cs f sp c ls m cs' fb sp' rs m' j tf hstacks
          htrans hfind hagregs haglocs hinjsp (suffix_tail htail) hsep

omit TRANSF in
private theorem simulate_Lgoto [ExternalCalls]
    (return_address_offset : Mach.Function → Mach.code → Ptrofs → Prop)
    {cs : List Linear.Stackframe} {f : Linear.Function} {sp : Block}
    {lbl : Linear.label} {c c' : Linear.code} {ls : Locmap.t} {m : Mem}
    (hlabel : Linear.find_label lbl f.fn_code = some c')
    {target : Mach.State}
    (hmatch : match_states prog tprog
      (.State cs f (.Vptr sp POfs.zero) (.Lgoto lbl :: c) ls m) target) :
    ∃ target',
      Smallstep.Plus (Mach.Step abi.kind return_address_offset) (tge tprog)
        target E0 target' ∧
      match_states prog tprog (.State cs f (.Vptr sp POfs.zero) c' ls m)
        target' := by
  cases hmatch with
  | state cs f sp code ls m cs' fb sp' rs m' j tf hstacks htrans hfind
      hagregs haglocs hinjsp htail hsep =>
      have hlabel' := transl_find_label lbl c' htrans hlabel
      refine ⟨.State cs' fb (.Vptr sp' POfs.zero)
        (Stacking.transl_code
          (Stacklayout.make_env (Bounds.function_bounds f)) c') rs m', ?_, ?_⟩
      · exact Smallstep.plus_one (Mach.Step abi.kind return_address_offset)
          (.exec_Mgoto cs' fb tf (.Vptr sp' POfs.zero) lbl
            (Stacking.transl_code
              (Stacklayout.make_env (Bounds.function_bounds f)) c) rs m'
            (Stacking.transl_code
              (Stacklayout.make_env (Bounds.function_bounds f)) c')
            hfind hlabel')
      · exact .state cs f sp c' ls m cs' fb sp' rs m' j tf hstacks
          htrans hfind hagregs haglocs hinjsp (find_label_tail hlabel) hsep

omit TRANSF in
private theorem simulate_Lcond_true [ExternalCalls]
    (return_address_offset : Mach.Function → Mach.code → Ptrofs → Prop)
    {cs : List Linear.Stackframe} {f : Linear.Function} {sp : Block}
    {cond : Condition} {args : List mreg} {lbl : Linear.label}
    {c c' : Linear.code} {ls ls' : Locmap.t} {m : Mem}
    (heval : eval_condition cond (LTL.reglist ls args) m = some true)
    (hrs : ls' = LTL.undef_regs (destroyed_by_cond cond) ls)
    (hlabel : Linear.find_label lbl f.fn_code = some c')
    {target : Mach.State}
    (hmatch : match_states prog tprog
      (.State cs f (.Vptr sp POfs.zero) (.Lcond cond args lbl :: c) ls m)
      target) :
    ∃ target',
      Smallstep.Plus (Mach.Step abi.kind return_address_offset) (tge tprog)
        target E0 target' ∧
      match_states prog tprog (.State cs f (.Vptr sp POfs.zero) c' ls' m)
        target' := by
  subst ls'
  cases hmatch with
  | state cs f sp code ls m cs' fb sp' rs m' j tf hstacks htrans hfind
      hagregs haglocs hinjsp htail hsep =>
      let fe := Stacklayout.make_env (Bounds.function_bounds f)
      have heval' : eval_condition cond (args.map rs) m' = some true :=
        eval_condition_inject (agree_reglist args hagregs)
          (sep_pick3 hsep) heval
      have hlabel' := transl_find_label lbl c' htrans hlabel
      refine ⟨.State cs' fb (.Vptr sp' POfs.zero)
        (Stacking.transl_code fe c')
        (Mach.undef_regs (destroyed_by_cond cond) rs) m', ?_, ?_⟩
      · exact Smallstep.plus_one (Mach.Step abi.kind return_address_offset)
          (.exec_Mcond_true cs' fb tf (.Vptr sp' POfs.zero) cond args lbl
            (Stacking.transl_code fe c) rs m' (Stacking.transl_code fe c')
            (Mach.undef_regs (destroyed_by_cond cond) rs)
            heval' hfind hlabel' rfl)
      · exact .state cs f sp c' _ m cs' fb sp' _ m' j tf hstacks htrans
          hfind (agree_regs_undef_regs _ hagregs)
          (agree_locs_undef_locs _ haglocs
            (destroyed_by_cond_caller_save cond)) hinjsp
          (find_label_tail hlabel) (frame_undef_regs _ hsep)

omit TRANSF in
private theorem simulate_Lcond_false [ExternalCalls]
    (return_address_offset : Mach.Function → Mach.code → Ptrofs → Prop)
    {cs : List Linear.Stackframe} {f : Linear.Function} {sp : Block}
    {cond : Condition} {args : List mreg} {lbl : Linear.label}
    {c : Linear.code} {ls ls' : Locmap.t} {m : Mem}
    (heval : eval_condition cond (LTL.reglist ls args) m = some false)
    (hrs : ls' = LTL.undef_regs (destroyed_by_cond cond) ls)
    {target : Mach.State}
    (hmatch : match_states prog tprog
      (.State cs f (.Vptr sp POfs.zero) (.Lcond cond args lbl :: c) ls m)
      target) :
    ∃ target',
      Smallstep.Plus (Mach.Step abi.kind return_address_offset) (tge tprog)
        target E0 target' ∧
      match_states prog tprog (.State cs f (.Vptr sp POfs.zero) c ls' m)
        target' := by
  subst ls'
  cases hmatch with
  | state cs f sp code ls m cs' fb sp' rs m' j tf hstacks htrans hfind
      hagregs haglocs hinjsp htail hsep =>
      let fe := Stacklayout.make_env (Bounds.function_bounds f)
      have heval' : eval_condition cond (args.map rs) m' = some false :=
        eval_condition_inject (agree_reglist args hagregs)
          (sep_pick3 hsep) heval
      refine ⟨.State cs' fb (.Vptr sp' POfs.zero)
        (Stacking.transl_code fe c)
        (Mach.undef_regs (destroyed_by_cond cond) rs) m', ?_, ?_⟩
      · exact Smallstep.plus_one (Mach.Step abi.kind return_address_offset)
          (.exec_Mcond_false cs' fb (.Vptr sp' POfs.zero) cond args lbl
            (Stacking.transl_code fe c) rs m'
            (Mach.undef_regs (destroyed_by_cond cond) rs) heval' rfl)
      · exact .state cs f sp c _ m cs' fb sp' _ m' j tf hstacks htrans
          hfind (agree_regs_undef_regs _ hagregs)
          (agree_locs_undef_locs _ haglocs
            (destroyed_by_cond_caller_save cond)) hinjsp
          (suffix_tail htail) (frame_undef_regs _ hsep)

omit TRANSF in
private theorem simulate_Ljumptable [ExternalCalls]
    (return_address_offset : Mach.Function → Mach.code → Ptrofs → Prop)
    {cs : List Linear.Stackframe} {f : Linear.Function} {sp : Block}
    {arg : mreg} {table : List Linear.label} {c c' : Linear.code}
    {ls ls' : Locmap.t} {m : Mem} {n : Int32} {lbl : Linear.label}
    (harg : ls (.R arg) = .Vint n)
    (hnth : list_nth_z table (I32.unsigned n) = some lbl)
    (hlabel : Linear.find_label lbl f.fn_code = some c')
    (hrs : ls' = LTL.undef_regs destroyed_by_jumptable ls)
    {target : Mach.State}
    (hmatch : match_states prog tprog
      (.State cs f (.Vptr sp POfs.zero) (.Ljumptable arg table :: c) ls m)
      target) :
    ∃ target',
      Smallstep.Plus (Mach.Step abi.kind return_address_offset) (tge tprog)
        target E0 target' ∧
      match_states prog tprog (.State cs f (.Vptr sp POfs.zero) c' ls' m)
        target' := by
  subst ls'
  cases hmatch with
  | state cs f sp code ls m cs' fb sp' rs m' j tf hstacks htrans hfind
      hagregs haglocs hinjsp htail hsep =>
      let fe := Stacklayout.make_env (Bounds.function_bounds f)
      have htargetArg : rs arg = .Vint n := by
        have hinj := hagregs arg
        rw [harg] at hinj
        exact inject_int_source_inv hinj
      have hlabel' := transl_find_label lbl c' htrans hlabel
      refine ⟨.State cs' fb (.Vptr sp' POfs.zero)
        (Stacking.transl_code fe c')
        (Mach.undef_regs destroyed_by_jumptable rs) m', ?_, ?_⟩
      · exact Smallstep.plus_one (Mach.Step abi.kind return_address_offset)
          (.exec_Mjumptable cs' fb tf (.Vptr sp' POfs.zero) arg table
            (Stacking.transl_code fe c) rs m' n lbl
            (Stacking.transl_code fe c')
            (Mach.undef_regs destroyed_by_jumptable rs) htargetArg hnth
            hfind hlabel' rfl)
      · exact .state cs f sp c' _ m cs' fb sp' _ m' j tf hstacks htrans
          hfind (agree_regs_undef_regs _ hagregs)
          (agree_locs_undef_locs _ haglocs
            destroyed_by_jumptable_caller_save) hinjsp
          (find_label_tail hlabel) (frame_undef_regs _ hsep)

omit TRANSF in
private theorem simulate_Lgetstack_local [ExternalCalls]
    (return_address_offset : Mach.Function → Mach.code → Ptrofs → Prop)
    {cs : List Linear.Stackframe} {f : Linear.Function} {sp : Block}
    {ofs : Int} {ty : Typ} {dst : mreg} {c : Linear.code}
    {ls ls' : Locmap.t} {m : Mem}
    (hrs : ls' = Locmap.set (.R dst) (ls (.S .Local ofs ty))
      (LTL.undef_regs (LTL.destroyed_by_getstack .Local) ls))
    (hwt : Lineartyping.wt_state
      (.State cs f (.Vptr sp POfs.zero)
        (.Lgetstack .Local ofs ty dst :: c) ls m))
    {target : Mach.State}
    (hmatch : match_states prog tprog
      (.State cs f (.Vptr sp POfs.zero)
        (.Lgetstack .Local ofs ty dst :: c) ls m) target) :
    ∃ target',
      Smallstep.Plus (Mach.Step abi.kind return_address_offset) (tge tprog)
        target E0 target' ∧
      match_states prog tprog (.State cs f (.Vptr sp POfs.zero) c ls' m)
        target' := by
  simp only [LTL.destroyed_by_getstack, LTL.undef_regs] at hrs
  subst ls'
  cases hmatch with
  | state cs f sp code ls m cs' fb sp' rs m' j tf hstacks htrans hfind
      hagregs haglocs hinjsp htail hsep =>
      let fe := Stacklayout.make_env (Bounds.function_bounds f)
      have hbounds := Bounds.function_is_within_bounds f
        (.Lgetstack .Local ofs ty dst) (suffix_head_mem htail)
      have hvalid := Lineartyping.wt_state_getstack hwt
      obtain ⟨v, hload, hinj⟩ := frame_get_local hsep hbounds.1 hvalid
      refine ⟨.State cs' fb (.Vptr sp' POfs.zero)
        (Stacking.transl_code fe c) (Mach.Regmap.set dst v rs) m', ?_, ?_⟩
      · exact Smallstep.plus_one (Mach.Step abi.kind return_address_offset)
          (.exec_Mgetstack cs' fb (.Vptr sp' POfs.zero)
            (POfs.repr (Stacking.offset_local fe ofs)) ty dst
            (Stacking.transl_code fe c) rs m' v (by simpa [fe] using hload))
      · exact .state cs f sp c _ m cs' fb sp' _ m' j tf hstacks htrans
          hfind (agree_regs_set_reg hagregs hinj)
          (agree_locs_set_reg haglocs hbounds.2) hinjsp
          (suffix_tail htail) (frame_set_reg hsep)

omit TRANSF in
private theorem simulate_Lgetstack_outgoing [ExternalCalls]
    (return_address_offset : Mach.Function → Mach.code → Ptrofs → Prop)
    {cs : List Linear.Stackframe} {f : Linear.Function} {sp : Block}
    {ofs : Int} {ty : Typ} {dst : mreg} {c : Linear.code}
    {ls ls' : Locmap.t} {m : Mem}
    (hrs : ls' = Locmap.set (.R dst) (ls (.S .Outgoing ofs ty))
      (LTL.undef_regs (LTL.destroyed_by_getstack .Outgoing) ls))
    (hwt : Lineartyping.wt_state
      (.State cs f (.Vptr sp POfs.zero)
        (.Lgetstack .Outgoing ofs ty dst :: c) ls m))
    {target : Mach.State}
    (hmatch : match_states prog tprog
      (.State cs f (.Vptr sp POfs.zero)
        (.Lgetstack .Outgoing ofs ty dst :: c) ls m) target) :
    ∃ target',
      Smallstep.Plus (Mach.Step abi.kind return_address_offset) (tge tprog)
        target E0 target' ∧
      match_states prog tprog (.State cs f (.Vptr sp POfs.zero) c ls' m)
        target' := by
  simp only [LTL.destroyed_by_getstack, LTL.undef_regs] at hrs
  subst ls'
  cases hmatch with
  | state cs f sp code ls m cs' fb sp' rs m' j tf hstacks htrans hfind
      hagregs haglocs hinjsp htail hsep =>
      let fe := Stacklayout.make_env (Bounds.function_bounds f)
      have hbounds := Bounds.function_is_within_bounds f
        (.Lgetstack .Outgoing ofs ty dst) (suffix_head_mem htail)
      have hvalid := Lineartyping.wt_state_getstack hwt
      obtain ⟨v, hload, hinj⟩ := frame_get_outgoing hsep hbounds.1 hvalid
      refine ⟨.State cs' fb (.Vptr sp' POfs.zero)
        (Stacking.transl_code fe c) (Mach.Regmap.set dst v rs) m', ?_, ?_⟩
      · exact Smallstep.plus_one (Mach.Step abi.kind return_address_offset)
          (.exec_Mgetstack cs' fb (.Vptr sp' POfs.zero)
            (POfs.repr (Stacking.offset_arg ofs)) ty dst
            (Stacking.transl_code fe c) rs m' v hload)
      · exact .state cs f sp c _ m cs' fb sp' _ m' j tf hstacks htrans
          hfind (agree_regs_set_reg hagregs hinj)
          (agree_locs_set_reg haglocs hbounds.2) hinjsp
          (suffix_tail htail) (frame_set_reg hsep)

omit TRANSF in
private theorem simulate_Lgetstack_incoming [ExternalCalls]
    (return_address_offset : Mach.Function → Mach.code → Ptrofs → Prop)
    {cs : List Linear.Stackframe} {f : Linear.Function} {sp : Block}
    {ofs : Int} {ty : Typ} {dst : mreg} {c : Linear.code}
    {ls ls' : Locmap.t} {m : Mem}
    (hrs : ls' = Locmap.set (.R dst) (ls (.S .Incoming ofs ty))
      (LTL.undef_regs (LTL.destroyed_by_getstack .Incoming) ls))
    (hwt : Lineartyping.wt_state
      (.State cs f (.Vptr sp POfs.zero)
        (.Lgetstack .Incoming ofs ty dst :: c) ls m))
    {target : Mach.State}
    (hmatch : match_states prog tprog
      (.State cs f (.Vptr sp POfs.zero)
        (.Lgetstack .Incoming ofs ty dst :: c) ls m) target) :
    ∃ target',
      Smallstep.Plus (Mach.Step abi.kind return_address_offset) (tge tprog)
        target E0 target' ∧
      match_states prog tprog (.State cs f (.Vptr sp POfs.zero) c ls' m)
        target' := by
  simp only [LTL.destroyed_by_getstack, LTL.undef_regs] at hrs
  subst ls'
  cases hmatch with
  | state cs f sp code ls m cs' fb sp' rs m' j tf hstacks htrans hfind
      hagregs haglocs hinjsp htail hsep =>
      let fe := Stacklayout.make_env (Bounds.function_bounds f)
      have hbounds := Bounds.function_is_within_bounds f
        (.Lgetstack .Incoming ofs ty dst) (suffix_head_mem htail)
      have hvalid := Lineartyping.wt_state_getstack hwt
      have hparam : Loc.S .Incoming ofs ty ∈
          regs_of_rpairs (loc_parameters f.fn_sig) := by
        simp only [Lineartyping.slot_valid, Bool.and_eq_true,
          decide_eq_true_eq] at hvalid
        exact hvalid.1
      have hout := incoming_slot_in_parameters ofs ty f.fn_sig hparam
      cases hstacks with
      | empty sg hpossible => exact (hpossible (.S .Outgoing ofs ty) hout).elim
      | cons caller csp cls cc rest cfb csp' cra cc' rest' sg ctrf
          hcallerTail hcallerFind hcallerTrans hcallerCode hcallerInj
          hcallerRa hcallerLocs hcallerArgs hrest =>
          have hstackRel : match_stacks (tge tprog) j
              (.Stackframe caller (.Vptr csp POfs.zero) cls cc :: rest)
              (.Stackframe cfb (.Vptr csp' POfs.zero) cra cc' :: rest')
              f.fn_sig :=
            .cons caller csp cls cc rest cfb csp' cra cc' rest'
              f.fn_sig ctrf
              hcallerTail hcallerFind hcallerTrans hcallerCode hcallerInj
              hcallerRa hcallerLocs hcallerArgs hrest
          have hstackPred : (stack_contents j
              (.Stackframe caller (.Vptr csp POfs.zero) cls cc :: rest)
              (.Stackframe cfb (.Vptr csp' POfs.zero) cra cc' :: rest')).m_pred m' :=
            sep_proj1 (sep_proj2 hsep)
          have hcallerPred : (frame_contents caller j csp' cls
              (Linear.parent_locset rest) (Mach.parent_sp rest')
              (Mach.parent_ra rest')).m_pred m' := by
            exact sep_proj1 (by simpa [stack_contents] using hstackPred)
          have hcallerSep : (sepconj
              (frame_contents caller j csp' cls
                (Linear.parent_locset rest) (Mach.parent_sp rest')
                (Mach.parent_ra rest'))
              (pure True)).m_pred m' :=
            ⟨hcallerPred, True.intro, fun _ _ _ hfalse => hfalse.elim⟩
          obtain ⟨v, hload, hinjCaller⟩ := frame_get_outgoing hcallerSep
            (hcallerArgs ofs ty hout)
            (slot_outgoing_argument_valid caller ofs ty f.fn_sig hout)
          have hinjCurrent : Val.inject j (ls (.S .Incoming ofs ty)) v := by
            rw [haglocs.agree_incoming ofs ty hparam]
            exact hinjCaller
          have hlink := frame_get_parent hsep
          have hagregs' : agree_regs j
              (Locmap.set (.R dst) (ls (.S .Incoming ofs ty))
                (Locmap.set (.R temp_for_parent_frame) .Vundef ls))
              (Mach.Regmap.set dst v
                (Mach.Regmap.set temp_for_parent_frame .Vundef rs)) :=
            agree_regs_set_reg
              (agree_regs_set_reg hagregs (.val_inject_undef _)) hinjCurrent
          refine ⟨.State
            (.Stackframe cfb (.Vptr csp' POfs.zero) cra cc' :: rest')
            fb (.Vptr sp' POfs.zero) (Stacking.transl_code fe c)
            (Mach.Regmap.set dst v
              (Mach.Regmap.set temp_for_parent_frame .Vundef rs)) m', ?_, ?_⟩
          · exact Smallstep.plus_one (Mach.Step abi.kind return_address_offset)
              (.exec_Mgetparam
                (.Stackframe cfb (.Vptr csp' POfs.zero) cra cc' :: rest')
                fb tf (.Vptr sp' POfs.zero)
                (POfs.repr (Stacking.offset_arg ofs)) ty dst
                (Stacking.transl_code fe c) rs m' v
                (Mach.Regmap.set dst v
                  (Mach.Regmap.set temp_for_parent_frame .Vundef rs))
                hfind (by simpa [fe, unfold_transf_function htrans] using hlink)
                (by simpa [Mach.parent_sp] using hload) rfl)
          · exact .state
              (.Stackframe caller (.Vptr csp POfs.zero) cls cc :: rest)
              f sp c _ m
              (.Stackframe cfb (.Vptr csp' POfs.zero) cra cc' :: rest')
              fb sp' _ m' j tf hstackRel htrans hfind hagregs'
              (agree_locs_set_reg
                (agree_locs_undef_locs [temp_for_parent_frame]
                  haglocs (by rfl)) hbounds.2)
              hinjsp (suffix_tail htail)
              (frame_set_reg
                (frame_undef_regs [temp_for_parent_frame] hsep))

omit TRANSF in
private theorem simulate_Lsetstack_local [ExternalCalls]
    (return_address_offset : Mach.Function → Mach.code → Ptrofs → Prop)
    {cs : List Linear.Stackframe} {f : Linear.Function} {sp : Block}
    {src : mreg} {ofs : Int} {ty : Typ} {c : Linear.code}
    {ls ls' : Locmap.t} {m : Mem}
    (hrs : ls' = Locmap.set (.S .Local ofs ty) (ls (.R src))
      (LTL.undef_regs (destroyed_by_setstack ty) ls))
    (hwt : Lineartyping.wt_state
      (.State cs f (.Vptr sp POfs.zero)
        (.Lsetstack src .Local ofs ty :: c) ls m))
    {target : Mach.State}
    (hmatch : match_states prog tprog
      (.State cs f (.Vptr sp POfs.zero)
        (.Lsetstack src .Local ofs ty :: c) ls m) target) :
    ∃ target',
      Smallstep.Plus (Mach.Step abi.kind return_address_offset) (tge tprog)
        target E0 target' ∧
      match_states prog tprog (.State cs f (.Vptr sp POfs.zero) c ls' m)
        target' := by
  subst ls'
  cases hmatch with
  | state cs f sp code ls m cs' fb sp' rs m' j tf hstacks htrans hfind
      hagregs haglocs hinjsp htail hsep =>
      let fe := Stacklayout.make_env (Bounds.function_bounds f)
      have hbound := Bounds.function_is_within_bounds f
        (.Lsetstack src .Local ofs ty) (suffix_head_mem htail)
      have htyped := Lineartyping.wt_state_setstack hwt
      have hframe := frame_undef_regs (destroyed_by_setstack ty) hsep
      obtain ⟨m'', hstore, hsep'⟩ := frame_set_local hframe hbound
        htyped.1 (hagregs src)
      refine ⟨.State cs' fb (.Vptr sp' POfs.zero)
        (Stacking.transl_code fe c)
        (Mach.undef_regs (destroyed_by_setstack ty) rs) m'', ?_, ?_⟩
      · exact Smallstep.plus_one (Mach.Step abi.kind return_address_offset)
          (.exec_Msetstack cs' fb (.Vptr sp' POfs.zero) src
            (POfs.repr (Stacking.offset_local fe ofs)) ty
            (Stacking.transl_code fe c) rs m' m''
            (Mach.undef_regs (destroyed_by_setstack ty) rs)
            (by simpa [fe] using hstore) rfl)
      · exact .state cs f sp c _ m cs' fb sp' _ m'' j tf hstacks htrans
          hfind
          (agree_regs_set_slot
            (agree_regs_undef_regs (destroyed_by_setstack ty) hagregs))
          (agree_locs_set_slot
            (agree_locs_undef_locs (destroyed_by_setstack ty) haglocs
              (destroyed_by_setstack_caller_save ty)) htyped.2)
          hinjsp (suffix_tail htail) hsep'

omit TRANSF in
private theorem simulate_Lsetstack_outgoing [ExternalCalls]
    (return_address_offset : Mach.Function → Mach.code → Ptrofs → Prop)
    {cs : List Linear.Stackframe} {f : Linear.Function} {sp : Block}
    {src : mreg} {ofs : Int} {ty : Typ} {c : Linear.code}
    {ls ls' : Locmap.t} {m : Mem}
    (hrs : ls' = Locmap.set (.S .Outgoing ofs ty) (ls (.R src))
      (LTL.undef_regs (destroyed_by_setstack ty) ls))
    (hwt : Lineartyping.wt_state
      (.State cs f (.Vptr sp POfs.zero)
        (.Lsetstack src .Outgoing ofs ty :: c) ls m))
    {target : Mach.State}
    (hmatch : match_states prog tprog
      (.State cs f (.Vptr sp POfs.zero)
        (.Lsetstack src .Outgoing ofs ty :: c) ls m) target) :
    ∃ target',
      Smallstep.Plus (Mach.Step abi.kind return_address_offset) (tge tprog)
        target E0 target' ∧
      match_states prog tprog (.State cs f (.Vptr sp POfs.zero) c ls' m)
        target' := by
  subst ls'
  cases hmatch with
  | state cs f sp code ls m cs' fb sp' rs m' j tf hstacks htrans hfind
      hagregs haglocs hinjsp htail hsep =>
      let fe := Stacklayout.make_env (Bounds.function_bounds f)
      have hbound := Bounds.function_is_within_bounds f
        (.Lsetstack src .Outgoing ofs ty) (suffix_head_mem htail)
      have htyped := Lineartyping.wt_state_setstack hwt
      have hframe := frame_undef_regs (destroyed_by_setstack ty) hsep
      obtain ⟨m'', hstore, hsep'⟩ := frame_set_outgoing hframe hbound
        htyped.1 (hagregs src)
      refine ⟨.State cs' fb (.Vptr sp' POfs.zero)
        (Stacking.transl_code fe c)
        (Mach.undef_regs (destroyed_by_setstack ty) rs) m'', ?_, ?_⟩
      · exact Smallstep.plus_one (Mach.Step abi.kind return_address_offset)
          (.exec_Msetstack cs' fb (.Vptr sp' POfs.zero) src
            (POfs.repr (Stacking.offset_arg ofs)) ty
            (Stacking.transl_code fe c) rs m' m''
            (Mach.undef_regs (destroyed_by_setstack ty) rs) hstore rfl)
      · exact .state cs f sp c _ m cs' fb sp' _ m'' j tf hstacks htrans
          hfind
          (agree_regs_set_slot
            (agree_regs_undef_regs (destroyed_by_setstack ty) hagregs))
          (agree_locs_set_slot
            (agree_locs_undef_locs (destroyed_by_setstack ty) haglocs
              (destroyed_by_setstack_caller_save ty)) htyped.2)
          hinjsp (suffix_tail htail) hsep'

private theorem simulate_Lop [ExternalCalls]
    (return_address_offset : Mach.Function → Mach.code → Ptrofs → Prop)
    {cs : List Linear.Stackframe} {f : Linear.Function} {sp : Block}
    {op : Operation} {args : List mreg} {res : mreg} {c : Linear.code}
    {ls ls' : Locmap.t} {m : Mem} {v : Val}
    (heval : eval_operation (ge prog) (.Vptr sp POfs.zero) op
      (LTL.reglist ls args) m = some v)
    (hrs : ls' = Locmap.set (.R res) v
      (LTL.undef_regs (destroyed_by_op op) ls))
    {target : Mach.State}
    (hmatch : match_states prog tprog
      (.State cs f (.Vptr sp POfs.zero) (.Lop op args res :: c) ls m)
      target) :
    ∃ target',
      Smallstep.Plus (Mach.Step abi.kind return_address_offset) (tge tprog)
        target E0 target' ∧
      match_states prog tprog (.State cs f (.Vptr sp POfs.zero) c ls' m)
        target' := by
  subst ls'
  cases hmatch with
  | state cs f sp code ls m cs' fb sp' rs m' j tf hstacks htrans hfind
      hagregs haglocs hinjsp htail hsep =>
      let fe := Stacklayout.make_env (Bounds.function_bounds f)
      have hbound := Bounds.function_is_within_bounds f (.Lop op args res)
        (suffix_head_mem htail)
      have hspinj : Val.inject j (.Vptr sp POfs.zero)
          (.Vptr sp' (POfs.repr fe.fe_stack_data)) := by
        exact .inject_ptr sp POfs.zero sp' (POfs.repr fe.fe_stack_data)
          fe.fe_stack_data (by simpa [fe] using hinjsp) (by
            rw [POfs.add_commut POfs.zero, POfs.add_zero])
      obtain ⟨v', heval', hinjv⟩ := eval_operation_inject_mem prog
        (sep_proj2 (sep_proj2 (sep_proj2 hsep))) (sep_pick3 hsep) hspinj
        (agree_reglist args hagregs) heval
      have hevalShift : eval_operation (ge prog) (.Vptr sp' POfs.zero)
          (Stacking.transl_op fe op) (args.map rs) m' = some v' := by
        rw [Stacking.transl_op, eval_shift_stack_operation]
        exact heval'
      have hevalTarget : eval_operation (tge tprog) (.Vptr sp' POfs.zero)
          (Stacking.transl_op fe op) (args.map rs) m' = some v' := by
        rw [eval_operation_preserved (ge prog) (tge tprog)
          (symbols_preserved prog tprog TRANSF)]
        exact hevalShift
      let destroyed := destroyed_by_op op
      have hdestroy : destroyed_by_op (Stacking.transl_op fe op) = destroyed :=
        transl_destroyed_by_op op fe
      refine ⟨.State cs' fb (.Vptr sp' POfs.zero)
        (Stacking.transl_code fe c)
        (Mach.Regmap.set res v' (Mach.undef_regs destroyed rs)) m', ?_, ?_⟩
      · exact Smallstep.plus_one (Mach.Step abi.kind return_address_offset)
          (.exec_Mop cs' fb (.Vptr sp' POfs.zero) (Stacking.transl_op fe op)
            args res (Stacking.transl_code fe c) rs m' v'
            (Mach.Regmap.set res v' (Mach.undef_regs destroyed rs))
            hevalTarget (by rw [hdestroy]))
      · exact .state cs f sp c _ m cs' fb sp' _ m' j tf hstacks htrans
          hfind
          (agree_regs_set_reg (agree_regs_undef_regs destroyed hagregs) hinjv)
          (agree_locs_set_reg
            (agree_locs_undef_locs destroyed haglocs
              (destroyed_by_op_caller_save op)) hbound)
          hinjsp (suffix_tail htail)
          (frame_set_reg (frame_undef_regs destroyed hsep))

private theorem simulate_Lload [ExternalCalls]
    (return_address_offset : Mach.Function → Mach.code → Ptrofs → Prop)
    {cs : List Linear.Stackframe} {f : Linear.Function} {sp : Block}
    {chunk : MemoryChunk} {addr : Addressing} {args : List mreg}
    {dst : mreg} {c : Linear.code} {ls ls' : Locmap.t} {m : Mem}
    {a v : Val}
    (haddr : eval_addressing (ge prog) (.Vptr sp POfs.zero) addr
      (LTL.reglist ls args) = some a)
    (hload : Mem.loadv chunk m a = some v)
    (hrs : ls' = Locmap.set (.R dst) v
      (LTL.undef_regs (destroyed_by_load chunk addr) ls))
    {target : Mach.State}
    (hmatch : match_states prog tprog
      (.State cs f (.Vptr sp POfs.zero)
        (.Lload chunk addr args dst :: c) ls m) target) :
    ∃ target',
      Smallstep.Plus (Mach.Step abi.kind return_address_offset) (tge tprog)
        target E0 target' ∧
      match_states prog tprog (.State cs f (.Vptr sp POfs.zero) c ls' m)
        target' := by
  subst ls'
  cases hmatch with
  | state cs f sp code ls m cs' fb sp' rs m' j tf hstacks htrans hfind
      hagregs haglocs hinjsp htail hsep =>
      let fe := Stacklayout.make_env (Bounds.function_bounds f)
      have hbound := Bounds.function_is_within_bounds f
        (.Lload chunk addr args dst) (suffix_head_mem htail)
      have hspinj : Val.inject j (.Vptr sp POfs.zero)
          (.Vptr sp' (POfs.repr fe.fe_stack_data)) := by
        exact .inject_ptr sp POfs.zero sp' (POfs.repr fe.fe_stack_data)
          fe.fe_stack_data (by simpa [fe] using hinjsp) (by
            rw [POfs.add_commut POfs.zero, POfs.add_zero])
      obtain ⟨a', haddr', hinja⟩ := eval_addressing_inject_mem prog
        (sep_proj2 (sep_proj2 (sep_proj2 hsep))) hspinj
        (agree_reglist args hagregs) haddr
      have haddrShift : eval_addressing (ge prog) (.Vptr sp' POfs.zero)
          (Stacking.transl_addr fe addr) (args.map rs) = some a' := by
        rw [Stacking.transl_addr, eval_shift_stack_addressing]
        exact haddr'
      have haddrTarget : eval_addressing (tge tprog) (.Vptr sp' POfs.zero)
          (Stacking.transl_addr fe addr) (args.map rs) = some a' := by
        rw [eval_addressing_preserved (ge prog) (tge tprog)
          (symbols_preserved prog tprog TRANSF)]
        exact haddrShift
      obtain ⟨v', hload', hinjv⟩ :=
        loadv_parallel_rule (sep_pick3 hsep) hload hinja
      obtain ⟨v'', hload'', hless⟩ := simplify_load_correct chunk m' a' v' hload'
      have hinjv'' := inject_lessdef_right hinjv hless
      let destroyed := destroyed_by_load chunk addr
      have hdestroy : destroyed_by_load (Stacking.simplify_load chunk)
          (Stacking.transl_addr fe addr) = destroyed := by
        rw [simplify_load_destroyed, transl_destroyed_by_load]
      refine ⟨.State cs' fb (.Vptr sp' POfs.zero)
        (Stacking.transl_code fe c)
        (Mach.Regmap.set dst v'' (Mach.undef_regs destroyed rs)) m', ?_, ?_⟩
      · exact Smallstep.plus_one (Mach.Step abi.kind return_address_offset)
          (.exec_Mload cs' fb (.Vptr sp' POfs.zero)
            (Stacking.simplify_load chunk) (Stacking.transl_addr fe addr)
            args dst (Stacking.transl_code fe c) rs m' a' v''
            (Mach.Regmap.set dst v'' (Mach.undef_regs destroyed rs))
            haddrTarget hload'' (by rw [hdestroy]))
      · exact .state cs f sp c _ m cs' fb sp' _ m' j tf hstacks htrans
          hfind
          (agree_regs_set_reg (agree_regs_undef_regs destroyed hagregs) hinjv'')
          (agree_locs_set_reg
            (agree_locs_undef_locs destroyed haglocs
              (destroyed_by_load_caller_save chunk addr)) hbound)
          hinjsp (suffix_tail htail)
          (frame_set_reg (frame_undef_regs destroyed hsep))

private theorem simulate_Lstore [ExternalCalls]
    (return_address_offset : Mach.Function → Mach.code → Ptrofs → Prop)
    {cs : List Linear.Stackframe} {f : Linear.Function} {sp : Block}
    {chunk : MemoryChunk} {addr : Addressing} {args : List mreg}
    {src : mreg} {c : Linear.code} {ls ls' : Locmap.t} {m m₁ : Mem}
    {a : Val}
    (haddr : eval_addressing (ge prog) (.Vptr sp POfs.zero) addr
      (LTL.reglist ls args) = some a)
    (hstore : Mem.storev chunk m a (ls (.R src)) = some m₁)
    (hrs : ls' = LTL.undef_regs (destroyed_by_store chunk addr) ls)
    {target : Mach.State}
    (hmatch : match_states prog tprog
      (.State cs f (.Vptr sp POfs.zero)
        (.Lstore chunk addr args src :: c) ls m) target) :
    ∃ target',
      Smallstep.Plus (Mach.Step abi.kind return_address_offset) (tge tprog)
        target E0 target' ∧
      match_states prog tprog (.State cs f (.Vptr sp POfs.zero) c ls' m₁)
        target' := by
  subst ls'
  cases hmatch with
  | state cs f sp code ls m cs' fb sp' rs m' j tf hstacks htrans hfind
      hagregs haglocs hinjsp htail hsep =>
      let fe := Stacklayout.make_env (Bounds.function_bounds f)
      have hspinj : Val.inject j (.Vptr sp POfs.zero)
          (.Vptr sp' (POfs.repr fe.fe_stack_data)) := by
        exact .inject_ptr sp POfs.zero sp' (POfs.repr fe.fe_stack_data)
          fe.fe_stack_data (by simpa [fe] using hinjsp) (by
            rw [POfs.add_commut POfs.zero, POfs.add_zero])
      obtain ⟨a', haddr', hinja⟩ := eval_addressing_inject_mem prog
        (sep_proj2 (sep_proj2 (sep_proj2 hsep))) hspinj
        (agree_reglist args hagregs) haddr
      have haddrShift : eval_addressing (ge prog) (.Vptr sp' POfs.zero)
          (Stacking.transl_addr fe addr) (args.map rs) = some a' := by
        rw [Stacking.transl_addr, eval_shift_stack_addressing]
        exact haddr'
      have haddrTarget : eval_addressing (tge tprog) (.Vptr sp' POfs.zero)
          (Stacking.transl_addr fe addr) (args.map rs) = some a' := by
        rw [eval_addressing_preserved (ge prog) (tge tprog)
          (symbols_preserved prog tprog TRANSF)]
        exact haddrShift
      let frameA := frame_contents f j sp' ls (Linear.parent_locset cs)
        (Mach.parent_sp cs') (Mach.parent_ra cs')
      have hswap := (sep_swap3 frameA (stack_contents j cs cs')
        (minjection j m) (globalenv_inject (ge prog) j)).1.1 m' hsep
      obtain ⟨m₁', hstore', hsepSwap⟩ := storev_parallel_rule hswap hstore
        hinja (hagregs src)
      have hsep' := (sep_swap3 (minjection j m₁) (stack_contents j cs cs')
        frameA (globalenv_inject (ge prog) j)).1.1 m₁' hsepSwap
      let destroyed := destroyed_by_store chunk addr
      have htargetStore : Mem.storev (Stacking.simplify_store chunk) m' a'
          (rs src) = some m₁' := simplify_store_correct chunk m' a' (rs src)
            m₁' hstore'
      have hdestroy : destroyed_by_store (Stacking.simplify_store chunk)
          (Stacking.transl_addr fe addr) = destroyed := by
        rw [simplify_store_destroyed, transl_destroyed_by_store]
      refine ⟨.State cs' fb (.Vptr sp' POfs.zero)
        (Stacking.transl_code fe c) (Mach.undef_regs destroyed rs) m₁', ?_, ?_⟩
      · exact Smallstep.plus_one (Mach.Step abi.kind return_address_offset)
          (.exec_Mstore cs' fb (.Vptr sp' POfs.zero)
            (Stacking.simplify_store chunk) (Stacking.transl_addr fe addr)
            args src (Stacking.transl_code fe c) rs m' m₁' a'
            (Mach.undef_regs destroyed rs) haddrTarget htargetStore
            (by rw [hdestroy]))
      · exact .state cs f sp c _ m₁ cs' fb sp' _ m₁' j tf hstacks htrans
          hfind (agree_regs_undef_regs destroyed hagregs)
          (agree_locs_undef_locs destroyed haglocs
            (destroyed_by_store_caller_save chunk addr)) hinjsp
          (suffix_tail htail) (frame_undef_regs destroyed hsep')

private theorem simulate_Lcall [ExternalCalls]
    (return_address_offset : Mach.Function → Mach.code → Ptrofs → Prop)
    (hraExists : ∀ f sg ros c,
      (.Mcall sg ros :: c) <:+ f.fn_code →
      ∃ ra, return_address_offset f c ra)
    {cs : List Linear.Stackframe} {f : Linear.Function} {sp : Block}
    {sig : Signature} {ros : Sum mreg Ident} {c : Linear.code}
    {ls : Locmap.t} {m : Mem} {fd : Linear.fundef}
    (hfun : Linear.find_function (ge prog) ros ls = some fd)
    (hsig : sig = Linear.funsig fd)
    {target : Mach.State}
    (hmatch : match_states prog tprog
      (.State cs f (.Vptr sp POfs.zero) (.Lcall sig ros :: c) ls m)
      target) :
    ∃ target',
      Smallstep.Plus (Mach.Step abi.kind return_address_offset) (tge tprog)
        target E0 target' ∧
      match_states prog tprog
        (.Callstate (.Stackframe f (.Vptr sp POfs.zero) ls c :: cs) fd ls m)
        target' := by
  cases hmatch with
  | state cs f sp code ls m cs' fb sp' rs m' j tf hstacks htrans hfind
      hagregs haglocs hinjsp htail hsep =>
      let fe := Stacklayout.make_env (Bounds.function_bounds f)
      obtain ⟨targetFb, targetFd, hros, htargetFind, hfdTrans⟩ :=
        find_function_translated prog tprog TRANSF hagregs
          (sep_proj2 (sep_proj2 (sep_proj2 hsep))) hfun
      have hsuffix : (.Mcall sig ros :: Stacking.transl_code fe c) <:+
          tf.fn_code := by
        simpa [transl_code_eq, Stacking.transl_instr, fe] using
          (is_tail_transf_function htrans htail)
      obtain ⟨ra, hra⟩ := hraExists tf sig ros
        (Stacking.transl_code fe c) hsuffix
      have hcallBound := Bounds.function_is_within_bounds f (.Lcall sig ros)
        (suffix_head_mem htail)
      have hargs : ∀ ofs ty,
          Loc.S .Outgoing ofs ty ∈
            regs_of_rpairs (loc_arguments abi.kind (Linear.funsig fd)) →
          Bounds.slot_within_bounds (Bounds.function_bounds f)
            .Outgoing ofs ty := by
        intro ofs ty hmem
        rw [← hsig] at hmem
        exact Int.le_trans (loc_arguments_bounded sig ofs ty hmem) hcallBound
      have hstack' : match_stacks (tge tprog) j
          (.Stackframe f (.Vptr sp POfs.zero) ls c :: cs)
          (.Stackframe fb (.Vptr sp' POfs.zero) (.Vptr fb ra)
            (Stacking.transl_code fe c) :: cs')
          (Linear.funsig fd) :=
        .cons f sp ls c cs fb sp' (.Vptr fb ra)
          (Stacking.transl_code fe c) cs' (Linear.funsig fd) tf
          (suffix_tail htail) hfind htrans rfl (by simpa [fe] using hinjsp)
          (Val.Vptr_has_type fb ra) haglocs hargs hstacks
      refine ⟨.Callstate
        (.Stackframe fb (.Vptr sp' POfs.zero) (.Vptr fb ra)
          (Stacking.transl_code fe c) :: cs') targetFb rs m', ?_, ?_⟩
      · exact Smallstep.plus_one (Mach.Step abi.kind return_address_offset)
          (.exec_Mcall cs' fb (.Vptr sp' POfs.zero) sig ros
            (Stacking.transl_code fe c) rs m' tf targetFb ra
            hros hfind hra)
      · exact .call
          (.Stackframe f (.Vptr sp POfs.zero) ls c :: cs) fd ls m
          (.Stackframe fb (.Vptr sp' POfs.zero) (.Vptr fb ra)
            (Stacking.transl_code fe c) :: cs')
          targetFb rs m' j targetFd hstack' hfdTrans htargetFind hagregs
          (by
            apply m_pred_morph_imp
              (sep_assoc_imp₂
                (frame_contents f j sp' ls (Linear.parent_locset cs)
                  (Mach.parent_sp cs') (Mach.parent_ra cs'))
                (stack_contents j cs cs')
                (sepconj (minjection j m) (globalenv_inject (ge prog) j)))
            exact hsep)

omit TRANSF in
private theorem simulate_Lreturn [ExternalCalls]
    (return_address_offset : Mach.Function → Mach.code → Ptrofs → Prop)
    {cs : List Linear.Stackframe} {f : Linear.Function} {sp : Block}
    {c : Linear.code} {ls : Locmap.t} {m m₁ : Mem}
    (hfree : Mem.free m sp 0 f.fn_stacksize = some m₁)
    {target : Mach.State}
    (hmatch : match_states prog tprog
      (.State cs f (.Vptr sp POfs.zero) (.Lreturn :: c) ls m) target) :
    ∃ target',
      Smallstep.Plus (Mach.Step abi.kind return_address_offset) (tge tprog)
        target E0 target' ∧
      match_states prog tprog
        (.Returnstate cs (LTL.return_regs (Linear.parent_locset cs) ls) m₁)
        target' := by
  cases hmatch with
  | state cs f sp code ls m cs' fb sp' rs m' j tf hstacks htrans hfind
      hagregs haglocs hinjsp htail hsep =>
      let fe := Stacklayout.make_env (Bounds.function_bounds f)
      let frameA := frame_contents f j sp' ls (Linear.parent_locset cs)
        (Mach.parent_sp cs') (Mach.parent_ra cs')
      have hsepEp := (sep_swap23 frameA (stack_contents j cs cs')
        (minjection j m) (globalenv_inject (ge prog) j)).1.1 m' hsep
      obtain ⟨rs₁, m₁', hlink, hra, hfree', hrestore, hagregs', hcallee,
          hsep'⟩ := function_epilogue_correct return_address_offset
        (tge tprog) htrans hsepEp hagregs haglocs hinjsp hfree
      have hstep : Mach.Step abi.kind return_address_offset (tge tprog)
          (.State cs' fb (.Vptr sp' POfs.zero)
            (.Mreturn :: Stacking.transl_code fe c) rs₁ m') E0
          (.Returnstate cs' rs₁ m₁') :=
        .exec_Mreturn cs' fb sp' POfs.zero (Stacking.transl_code fe c)
          rs₁ m' tf m₁' hfind hlink hra hfree'
      have hplus : Smallstep.Plus (Mach.Step abi.kind return_address_offset)
          (tge tprog)
          (.State cs' fb (.Vptr sp' POfs.zero)
            (Stacking.restore_callee_save fe
              (.Mreturn :: Stacking.transl_code fe c)) rs m')
          E0 (.Returnstate cs' rs₁ m₁') := by
        apply Smallstep.plus_right (Mach.Step abi.kind return_address_offset) hrestore hstep
        simp
      have hsepFinal : (sepconj (stack_contents j cs cs')
          (sepconj (minjection j m₁) (globalenv_inject (ge prog) j))).m_pred
          m₁' :=
        (sep_swap (minjection j m₁) (stack_contents j cs cs')
          (globalenv_inject (ge prog) j)).1.1 m₁' hsep'
      exact ⟨.Returnstate cs' rs₁ m₁', hplus,
        .return cs _ m₁ cs' rs₁ m₁' j f.fn_sig hstacks hagregs'
          hsepFinal⟩

private theorem simulate_Ltailcall [ExternalCalls]
    (return_address_offset : Mach.Function → Mach.code → Ptrofs → Prop)
    {cs : List Linear.Stackframe} {f : Linear.Function} {sp : Block}
    {sig : Signature} {ros : Sum mreg Ident} {c : Linear.code}
    {ls ls' : Locmap.t} {m m₁ : Mem} {fd : Linear.fundef}
    (hrs : ls' = LTL.return_regs (Linear.parent_locset cs) ls)
    (hfun : Linear.find_function (ge prog) ros ls' = some fd)
    (hsig : sig = Linear.funsig fd)
    (hfree : Mem.free m sp 0 f.fn_stacksize = some m₁)
    (hwt : Lineartyping.wt_state
      (.State cs f (.Vptr sp POfs.zero) (.Ltailcall sig ros :: c) ls m))
    {target : Mach.State}
    (hmatch : match_states prog tprog
      (.State cs f (.Vptr sp POfs.zero) (.Ltailcall sig ros :: c) ls m)
      target) :
    ∃ target',
      Smallstep.Plus (Mach.Step abi.kind return_address_offset) (tge tprog)
        target E0 target' ∧
      match_states prog tprog (.Callstate cs fd ls' m₁) target' := by
  subst ls'
  cases hmatch with
  | state cs f sp code ls m cs' fb sp' rs m' j tf hstacks htrans hfind
      hagregs haglocs hinjsp htail hsep =>
      let fe := Stacklayout.make_env (Bounds.function_bounds f)
      let returnedLs := LTL.return_regs (Linear.parent_locset cs) ls
      let frameA := frame_contents f j sp' ls (Linear.parent_locset cs)
        (Mach.parent_sp cs') (Mach.parent_ra cs')
      have hsepEp := (sep_swap23 frameA (stack_contents j cs cs')
        (minjection j m) (globalenv_inject (ge prog) j)).1.1 m' hsep
      obtain ⟨rs₁, m₁', hlink, hra, hfree', hrestore, hagregs', hcallee,
          hsep'⟩ := function_epilogue_correct return_address_offset
        (tge tprog) htrans hsepEp hagregs haglocs hinjsp hfree
      obtain ⟨targetFb, targetFd, hros, htargetFind, hfdTrans⟩ :=
        find_function_translated prog tprog TRANSF hagregs'
          (sep_proj2 (sep_proj2 hsep')) hfun
      have hstep : Mach.Step abi.kind return_address_offset (tge tprog)
          (.State cs' fb (.Vptr sp' POfs.zero)
            (.Mtailcall sig ros :: Stacking.transl_code fe c) rs₁ m') E0
          (.Callstate cs' targetFb rs₁ m₁') :=
        .exec_Mtailcall cs' fb sp' POfs.zero sig ros
          (Stacking.transl_code fe c) rs₁ m' tf targetFb m₁'
          hros hfind hlink hra hfree'
      have hplus : Smallstep.Plus (Mach.Step abi.kind return_address_offset)
          (tge tprog)
          (.State cs' fb (.Vptr sp' POfs.zero)
            (Stacking.restore_callee_save fe
              (.Mtailcall sig ros :: Stacking.transl_code fe c)) rs m')
          E0 (.Callstate cs' targetFb rs₁ m₁') := by
        apply Smallstep.plus_right (Mach.Step abi.kind return_address_offset) hrestore hstep
        simp
      have hpossible : tailcall_possible (Linear.funsig fd) := by
        rw [← hsig]
        exact zero_size_arguments_tailcall_possible sig
          (Lineartyping.wt_state_tailcall hwt)
      have hstacks' := match_stacks_change_sig hstacks hpossible
      have hsepFinal : (sepconj (stack_contents j cs cs')
          (sepconj (minjection j m₁) (globalenv_inject (ge prog) j))).m_pred
          m₁' :=
        (sep_swap (minjection j m₁) (stack_contents j cs cs')
          (globalenv_inject (ge prog) j)).1.1 m₁' hsep'
      exact ⟨.Callstate cs' targetFb rs₁ m₁', hplus,
        .call cs fd returnedLs m₁ cs' targetFb rs₁ m₁' j targetFd
          hstacks' hfdTrans htargetFind hagregs' hsepFinal⟩

private theorem simulate_Lbuiltin [ExternalCalls]
    (return_address_offset : Mach.Function → Mach.code → Ptrofs → Prop)
    {cs : List Linear.Stackframe} {f : Linear.Function} {sp : Block}
    {ef : ExternalFunction} {args : List (BuiltinArg loc)}
    {res : BuiltinRes mreg} {c : Linear.code} {ls ls' : Locmap.t}
    {m m₁ : Mem} {vargs : List Val} {t : Trace} {vres : Val}
    (hargs : EvalBuiltinArgs (Genv.to_senv (ge prog)) ls
      (.Vptr sp POfs.zero) m args vargs)
    (hext : external_call ef (Genv.to_senv (ge prog)) vargs m t vres m₁)
    (hrs : ls' = Locmap.setres res vres
      (LTL.undef_regs (destroyed_by_builtin ef) ls))
    (hwt : Lineartyping.wt_state
      (.State cs f (.Vptr sp POfs.zero) (.Lbuiltin ef args res :: c) ls m))
    {target : Mach.State}
    (hmatch : match_states prog tprog
      (.State cs f (.Vptr sp POfs.zero) (.Lbuiltin ef args res :: c) ls m)
      target) :
    ∃ target',
      Smallstep.Plus (Mach.Step abi.kind return_address_offset) (tge tprog)
        target t target' ∧
      match_states prog tprog (.State cs f (.Vptr sp POfs.zero) c ls' m₁)
        target' := by
  subst ls'
  cases hmatch with
  | state cs f sp code ls m cs' fb sp' rs m' j tf hstacks htrans hfind
      hagregs haglocs hinjsp htail hsep =>
      let fe := Stacklayout.make_env (Bounds.function_bounds f)
      let frameA := frame_contents f j sp' ls (Linear.parent_locset cs)
        (Mach.parent_sp cs') (Mach.parent_ra cs')
      let stackA := stack_contents j cs cs'
      let minjA := minjection j m
      let globalA := globalenv_inject (ge prog) j
      have hbounds := Bounds.function_is_within_bounds f
        (.Lbuiltin ef args res) (suffix_head_mem htail)
      have hvalidAll := Lineartyping.wt_state_builtin hwt
      have hvalid : ∀ l, l ∈ params_of_builtin_args args →
          Lineartyping.loc_valid f l = true := by
        exact List.all_eq_true.mp hvalidAll
      have hsepArgs : (sepconj frameA
          (sepconj minjA globalA)).m_pred m' := by
        have hswap := (sep_swap frameA stackA
          (sepconj minjA globalA)).1.1 m' hsep
        exact sep_proj2 hswap
      obtain ⟨vargs', hargs', hinjargs⟩ := transl_builtin_args_correct
        prog htrans hinjsp hagregs hsepArgs hargs hvalid hbounds.2
      have hargsTarget : EvalBuiltinArgs (Genv.to_senv (tge tprog)) rs
          (.Vptr sp' POfs.zero) m'
          (args.map (Stacking.transl_builtin_arg fe)) vargs' := by
        apply eval_builtin_args_preserved
          (symbols_preserved prog tprog TRANSF)
        simpa [fe] using hargs'
      have hsepAssoc : (sepconj (sepconj frameA stackA)
          (sepconj minjA globalA)).m_pred m' :=
        m_pred_morph_imp
          (sep_assoc_imp₂ frameA stackA (sepconj minjA globalA)) hsep
      have hsepComm : (sepconj (sepconj minjA globalA)
          (sepconj frameA stackA)).m_pred m' :=
        (sep_comm (sepconj frameA stackA)
          (sepconj minjA globalA)).1.1 m' hsepAssoc
      have hsepCall : (sepconj minjA
          (sepconj globalA (sepconj frameA stackA))).m_pred m' :=
        m_pred_morph_imp
          (sep_assoc_imp₁ minjA globalA (sepconj frameA stackA)) hsepComm
      obtain ⟨j', vres', m₁', hext', hinjres, hsepCall', hincr,
          hseparated⟩ := external_call_parallel hext hsepCall hinjargs
      have hextTarget : external_call ef (Genv.to_senv (tge tprog))
          vargs' m' t vres' m₁' :=
        (external_call_spec ef).ec_symbols_preserved _ _ _ _ _ _ _
          (senv_preserved prog tprog TRANSF) hext'
      let destroyed := destroyed_by_builtin ef
      let targetRs := Mach.set_res res vres' (Mach.undef_regs destroyed rs)
      have hagregs' : agree_regs j'
          (Locmap.setres res vres (LTL.undef_regs destroyed ls)) targetRs := by
        exact agree_regs_set_res
          (agree_regs_undef_regs destroyed
            (agree_regs_inject_incr hagregs hincr)) hinjres
      have haglocs' : agree_locs f
          (Locmap.setres res vres (LTL.undef_regs destroyed ls))
          (Linear.parent_locset cs) := by
        apply agree_locs_set_res
          (agree_locs_undef_regs destroyed haglocs ?_)
        · intro r hr
          exact hbounds.1 r (Or.inl hr)
        · intro r hr
          exact hbounds.1 r (Or.inr hr)
      have hsepPair : (sepconj
          (sepconj (minjection j' m₁) (globalenv_inject (ge prog) j'))
          (sepconj frameA stackA)).m_pred m₁' :=
        m_pred_morph_imp
          (sep_assoc_imp₂ (minjection j' m₁) (globalenv_inject (ge prog) j')
            (sepconj frameA stackA)) hsepCall'
      have hsepPair' : (sepconj (sepconj frameA stackA)
          (sepconj (minjection j' m₁) (globalenv_inject (ge prog) j'))).m_pred
          m₁' :=
        (sep_comm
          (sepconj (minjection j' m₁) (globalenv_inject (ge prog) j'))
          (sepconj frameA stackA)).1.1 m₁' hsepPair
      have hsepOrdered : (sepconj frameA
          (sepconj stackA
            (sepconj (minjection j' m₁)
              (globalenv_inject (ge prog) j')))).m_pred m₁' :=
        m_pred_morph_imp
          (sep_assoc_imp₁ frameA stackA
            (sepconj (minjection j' m₁) (globalenv_inject (ge prog) j')))
          hsepPair'
      have hsepFrameIncr := frame_contents_incr hsepOrdered hincr
      have hsepFrameUndef := frame_undef_regs destroyed hsepFrameIncr
      have hsepFrameRes := frame_set_res res vres hsepFrameUndef
      have hsepSwap := (sep_swap
        (frame_contents f j' sp'
          (Locmap.setres res vres (LTL.undef_regs destroyed ls))
          (Linear.parent_locset cs) (Mach.parent_sp cs') (Mach.parent_ra cs'))
        stackA
        (sepconj (minjection j' m₁) (globalenv_inject (ge prog) j'))).1.1
          m₁' hsepFrameRes
      have hsepStack := stack_contents_change_meminj hincr hsepSwap
      have hsepFinal := (sep_swap (stack_contents j' cs cs')
        (frame_contents f j' sp'
          (Locmap.setres res vres (LTL.undef_regs destroyed ls))
          (Linear.parent_locset cs) (Mach.parent_sp cs') (Mach.parent_ra cs'))
        (sepconj (minjection j' m₁) (globalenv_inject (ge prog) j'))).1.1
          m₁' hsepStack
      refine ⟨.State cs' fb (.Vptr sp' POfs.zero)
        (Stacking.transl_code fe c) targetRs m₁', ?_, ?_⟩
      · exact Smallstep.plus_one (Mach.Step abi.kind return_address_offset)
          (.exec_Mbuiltin cs' fb (.Vptr sp' POfs.zero) rs m' ef
            (args.map (Stacking.transl_builtin_arg fe)) res
            (Stacking.transl_code fe c) vargs' t vres' targetRs m₁'
            hargsTarget hextTarget rfl)
      · exact .state cs f sp c _ m₁ cs' fb sp' targetRs m₁' j' tf
          (match_stacks_change_meminj hincr hstacks) htrans hfind hagregs'
          haglocs' (hincr sp sp' _ hinjsp) (suffix_tail htail) hsepFinal

omit TRANSF in
private theorem simulate_function_internal [ExternalCalls]
    (return_address_offset : Mach.Function → Mach.code → Ptrofs → Prop)
    {cs : List Linear.Stackframe} {f : Linear.Function} {ls ls' : Locmap.t}
    {m m₁ : Mem} {sp : Block}
    (halloc : Mem.alloc m 0 f.fn_stacksize = (m₁, sp))
    (hrs : ls' = LTL.undef_regs destroyed_at_function_entry
      (LTL.call_regs ls))
    (hwt : Lineartyping.wt_state (.Callstate cs (.Internal f) ls m))
    {target : Mach.State}
    (hmatch : match_states prog tprog (.Callstate cs (.Internal f) ls m)
      target) :
    ∃ target',
      Smallstep.Plus (Mach.Step abi.kind return_address_offset) (tge tprog)
        target E0 target' ∧
      match_states prog tprog
        (.State cs f (.Vptr sp POfs.zero) f.fn_code ls' m₁) target' := by
  subst ls'
  cases hmatch with
  | call cs fd ls m cs' fb rs m' j targetFd hstacks htrans hfind
      hagregs hsep =>
      simp only [Stacking.transf_fundef, transf_partial_fundef] at htrans
      cases htf : Stacking.transf_function f with
      | error msg => simp [htf] at htrans
      | ok tf =>
          simp [htf] at htrans
          subst targetFd
          let fe := Stacklayout.make_env (Bounds.function_bounds f)
          let stackA := stack_contents j cs cs'
          have hwtagree := Lineartyping.wt_callstate_agree hwt
          have hsepComm : (sepconj
              (sepconj (minjection j m) (globalenv_inject (ge prog) j))
              stackA).m_pred m' :=
            (sep_comm stackA
              (sepconj (minjection j m) (globalenv_inject (ge prog) j))).1.1
              m' hsep
          have hsepPrologue : (sepconj (minjection j m)
              (sepconj (globalenv_inject (ge prog) j) stackA)).m_pred m' :=
            m_pred_morph_imp
              (sep_assoc_imp₁ (minjection j m) (globalenv_inject (ge prog) j)
                stackA) hsepComm
          obtain ⟨j', rs', m₁', sp', m₂', m₃', m₄', halloc', hlink,
              hra, hsave, hagregs', haglocs', hsep', hinjsp, hincr⟩ :=
            function_prologue_correct return_address_offset (ge prog)
              (tge tprog) htf hagregs hwtagree.1 hwtagree.2
              (Lineartyping.wt_callstate_wt_regs hwt) rfl rfl halloc
              (match_stacks_type_sp hstacks) (match_stacks_type_retaddr hstacks)
              hsepPrologue
          have htfShape := unfold_transf_function htf
          have hentry : Mach.Step abi.kind return_address_offset (tge tprog)
              (.Callstate cs' fb rs m') E0
              (.State cs' fb (.Vptr sp' POfs.zero) tf.fn_code
                (Mach.undef_regs destroyed_at_function_entry rs) m₃') :=
            .exec_function_internal cs' fb rs m' tf m₁' m₂' m₃' sp'
              (Mach.undef_regs destroyed_at_function_entry rs) hfind halloc'
              hlink hra rfl
          have hsave' : Smallstep.Star (Mach.Step abi.kind return_address_offset)
              (tge tprog)
              (.State cs' fb (.Vptr sp' POfs.zero) tf.fn_code
                (Mach.undef_regs destroyed_at_function_entry rs) m₃') E0
              (.State cs' fb (.Vptr sp' POfs.zero)
                (Stacking.transl_code fe f.fn_code) rs' m₄') := by
            rw [htfShape]
            simpa [Stacking.transl_body, Stacking.save_callee_save, fe] using hsave
          have hplus : Smallstep.Plus (Mach.Step abi.kind return_address_offset)
              (tge tprog) (.Callstate cs' fb rs m') E0
              (.State cs' fb (.Vptr sp' POfs.zero)
                (Stacking.transl_code fe f.fn_code) rs' m₄') :=
            .left hentry hsave' (by simp)
          have hsepGlobalSwap : (sepconj
              (frame_contents f j' sp'
                (LTL.undef_regs destroyed_at_function_entry (LTL.call_regs ls))
                (Linear.parent_locset cs) (Mach.parent_sp cs')
                (Mach.parent_ra cs'))
              (sepconj (minjection j' m₁)
                (sepconj stackA (globalenv_inject (ge prog) j')))).m_pred m₄' := by
            apply m_pred_morph_imp
              (sepconj_morph_imp (massert_imp_refl _)
                (sepconj_morph_imp (massert_imp_refl _)
                  (sep_comm (globalenv_inject (ge prog) j') stackA).1))
            exact hsep'
          have hsepStackFront : (sepconj
              (frame_contents f j' sp'
                (LTL.undef_regs destroyed_at_function_entry (LTL.call_regs ls))
                (Linear.parent_locset cs) (Mach.parent_sp cs')
                (Mach.parent_ra cs'))
              (sepconj stackA
                (sepconj (minjection j' m₁)
                  (globalenv_inject (ge prog) j')))).m_pred m₄' := by
            apply m_pred_morph_imp
              (sepconj_morph_imp (massert_imp_refl _)
                (sep_swap (minjection j' m₁) stackA
                  (globalenv_inject (ge prog) j')).1)
            exact hsepGlobalSwap
          have hsepOuterSwap := (sep_swap
            (frame_contents f j' sp'
              (LTL.undef_regs destroyed_at_function_entry (LTL.call_regs ls))
              (Linear.parent_locset cs) (Mach.parent_sp cs')
              (Mach.parent_ra cs'))
            stackA
            (sepconj (minjection j' m₁) (globalenv_inject (ge prog) j'))).1.1
              m₄' hsepStackFront
          have hsepStackNew := stack_contents_change_meminj hincr hsepOuterSwap
          have hsepFinal := (sep_swap (stack_contents j' cs cs')
            (frame_contents f j' sp'
              (LTL.undef_regs destroyed_at_function_entry (LTL.call_regs ls))
              (Linear.parent_locset cs) (Mach.parent_sp cs')
              (Mach.parent_ra cs'))
            (sepconj (minjection j' m₁) (globalenv_inject (ge prog) j'))).1.1
              m₄' hsepStackNew
          exact ⟨.State cs' fb (.Vptr sp' POfs.zero)
              (Stacking.transl_code fe f.fn_code) rs' m₄', hplus,
            .state cs f sp f.fn_code _ m₁ cs' fb sp' rs' m₄' j' tf
              (match_stacks_change_meminj hincr hstacks) htf hfind hagregs'
              haglocs' hinjsp (List.suffix_refl _) hsepFinal⟩

private theorem simulate_function_external [ExternalCalls]
    (return_address_offset : Mach.Function → Mach.code → Ptrofs → Prop)
    {cs : List Linear.Stackframe} {ef : ExternalFunction}
    {args : List Val} {result : Val} {ls ls' : Locmap.t}
    {m m₁ : Mem} {t : Trace}
    (hargs : args = (loc_arguments abi.kind (ef_sig ef)).map
      (fun p => Locmap.getpair p ls))
    (hext : external_call ef (Genv.to_senv (ge prog)) args m t result m₁)
    (hrs : ls' = Locmap.setpair (loc_result (ef_sig ef)) result
      (LTL.undef_caller_save_regs ls))
    (hwt : Lineartyping.wt_state (.Callstate cs (.External ef) ls m))
    {target : Mach.State}
    (hmatch : match_states prog tprog (.Callstate cs (.External ef) ls m)
      target) :
    ∃ target',
      Smallstep.Plus (Mach.Step abi.kind return_address_offset) (tge tprog)
        target t target' ∧
      match_states prog tprog (.Returnstate cs ls' m₁) target' := by
  subst ls'
  subst args
  cases hmatch with
  | call cs fd ls m cs' fb rs m' j targetFd hstacks htrans hfind
      hagregs hsep =>
      simp only [Stacking.transf_fundef, transf_partial_fundef] at htrans
      have hfd : (.External ef : Mach.fundef) = targetFd := Res.ok.inj htrans
      subst targetFd
      let stackA := stack_contents j cs cs'
      have hwtagree := Lineartyping.wt_callstate_agree hwt
      obtain ⟨targetArgs, htargetArgs, hinjargs⟩ :=
        transl_external_arguments tprog hstacks hagregs hwtagree.1 hwtagree.2
          (sep_proj1 hsep)
      have hsepComm : (sepconj
          (sepconj (minjection j m) (globalenv_inject (ge prog) j))
          stackA).m_pred m' :=
        (sep_comm stackA
          (sepconj (minjection j m) (globalenv_inject (ge prog) j))).1.1
            m' hsep
      have hsepCall : (sepconj (minjection j m)
          (sepconj (globalenv_inject (ge prog) j) stackA)).m_pred m' :=
        m_pred_morph_imp
          (sep_assoc_imp₁ (minjection j m) (globalenv_inject (ge prog) j)
            stackA) hsepComm
      obtain ⟨j', targetResult, m₁', hext', hinjResult, hsep', hincr,
          hseparated⟩ := external_call_parallel hext hsepCall hinjargs
      have hextTarget : external_call ef (Genv.to_senv (tge tprog))
          targetArgs m' t targetResult m₁' :=
        (external_call_spec ef).ec_symbols_preserved _ _ _ _ _ _ _
          (senv_preserved prog tprog TRANSF) hext'
      let targetRs := Mach.set_pair (loc_result (ef_sig ef)) targetResult
        (Mach.undef_caller_save_regs rs)
      have hagregs' : agree_regs j'
          (Locmap.setpair (loc_result (ef_sig ef)) result
            (LTL.undef_caller_save_regs ls)) targetRs :=
        agree_regs_set_pair
          (agree_regs_undef_caller_save_regs
            (agree_regs_inject_incr hagregs hincr)) hinjResult
      have hsepPair : (sepconj
          (sepconj (minjection j' m₁) (globalenv_inject (ge prog) j'))
          stackA).m_pred m₁' :=
        m_pred_morph_imp
          (sep_assoc_imp₂ (minjection j' m₁) (globalenv_inject (ge prog) j')
            stackA) hsep'
      have hsepStack : (sepconj stackA
          (sepconj (minjection j' m₁) (globalenv_inject (ge prog) j'))).m_pred
          m₁' :=
        (sep_comm
          (sepconj (minjection j' m₁) (globalenv_inject (ge prog) j'))
          stackA).1.1 m₁' hsepPair
      have hsepFinal := stack_contents_change_meminj hincr hsepStack
      refine ⟨.Returnstate cs' targetRs m₁', ?_, ?_⟩
      · exact Smallstep.plus_one (Mach.Step abi.kind return_address_offset)
          (.exec_function_external cs' fb rs m' t targetRs ef targetArgs
            targetResult m₁' hfind htargetArgs hextTarget rfl)
      · exact .return cs _ m₁ cs' targetRs m₁' j' (ef_sig ef)
          (match_stacks_change_meminj hincr hstacks) hagregs' hsepFinal

omit TRANSF in
private theorem simulate_return [ExternalCalls]
    (return_address_offset : Mach.Function → Mach.code → Ptrofs → Prop)
    {cs : List Linear.Stackframe} {f : Linear.Function} {sp : Block}
    {ls₀ ls : Locmap.t} {c : Linear.code} {m : Mem}
    (hwt : Lineartyping.wt_state
      (.Returnstate (.Stackframe f (.Vptr sp POfs.zero) ls₀ c :: cs) ls m))
    {target : Mach.State}
    (hmatch : match_states prog tprog
      (.Returnstate (.Stackframe f (.Vptr sp POfs.zero) ls₀ c :: cs) ls m)
      target) :
    ∃ target',
      Smallstep.Plus (Mach.Step abi.kind return_address_offset) (tge tprog)
        target E0 target' ∧
      match_states prog tprog
        (.State cs f (.Vptr sp POfs.zero) c ls m) target' := by
  cases hmatch with
  | «return» sourceCs sourceLs sourceM targetCs rs targetM j sg hstacks
      hagregs hsep =>
      cases hstacks with
      | cons f sp ls₀ c cs fb sp' ra targetCode cs' sg tf htail hfind
          htrans hcode hinjsp htyRa haglocs hargs hstacks =>
          have hwtagree := Lineartyping.wt_returnstate_agree hwt
          have haglocs' : agree_locs f ls (Linear.parent_locset cs) :=
            agree_locs_return haglocs hwtagree.1
          simp only [stack_contents] at hsep
          have hsepOrdered := m_pred_morph_imp
            (sep_assoc_imp₁
              (frame_contents f j sp' ls₀ (Linear.parent_locset cs)
                (Mach.parent_sp cs') (Mach.parent_ra cs'))
              (stack_contents j cs cs')
              (sepconj (minjection j m) (globalenv_inject (ge prog) j))) hsep
          have hsep' := frame_contents_exten
            (ls' := ls) (ls₀' := Linear.parent_locset cs)
            (fun ofs ty => by
              apply Val.lessdef_same
              exact hwtagree.1 (.S .Local ofs ty) (by
                simp [callee_save_loc]))
            (fun ofs ty => by
              rw [hwtagree.2 ty ofs]
              exact .lessdef_undef _)
            (fun _ _ => rfl) hsepOrdered
          subst targetCode
          refine ⟨.State cs' fb (.Vptr sp' POfs.zero)
            (Stacking.transl_code
              (Stacklayout.make_env (Bounds.function_bounds f)) c) rs targetM,
            ?_, ?_⟩
          · exact Smallstep.plus_one (Mach.Step abi.kind return_address_offset)
              (.exec_return cs' fb (.Vptr sp' POfs.zero) ra
                (Stacking.transl_code
                  (Stacklayout.make_env (Bounds.function_bounds f)) c)
                rs targetM)
          · exact .state cs f sp c ls m cs' fb sp' rs targetM j tf hstacks
              htrans hfind hagregs haglocs' hinjsp htail hsep'

omit TRANSF in
private theorem matched_state_stack_pointer
    {cs : List Linear.Stackframe} {f : Linear.Function} {sp : Val}
    {c : Linear.code} {ls : Locmap.t} {m : Mem} {target : Mach.State}
    (hmatch : match_states prog tprog (.State cs f sp c ls m) target) :
    ∃ b, sp = .Vptr b POfs.zero := by
  cases hmatch
  exact ⟨_, rfl⟩

omit TRANSF in
private theorem matched_return_head_stack_pointer
    {cs : List Linear.Stackframe} {f : Linear.Function} {sp : Val}
    {ls₀ ls : Locmap.t} {c : Linear.code} {m : Mem} {target : Mach.State}
    (hmatch : match_states prog tprog
      (.Returnstate (.Stackframe f sp ls₀ c :: cs) ls m) target) :
    ∃ b, sp = .Vptr b POfs.zero := by
  cases hmatch with
  | «return» _ _ _ _ _ _ _ _ hstacks _ _ =>
      cases hstacks
      exact ⟨_, rfl⟩

/-- Every well-typed Linear transition is simulated by a nonempty sequence
of Mach transitions. -/
theorem transf_step_correct [ExternalCalls]
    (return_address_offset : Mach.Function → Mach.code → Ptrofs → Prop)
    (return_address_offset_exists : ∀ f sg ros c,
      (.Mcall sg ros :: c) <:+ f.fn_code →
      ∃ ofs, return_address_offset f c ofs)
    {s₁ s₂ : Linear.State} {t : Trace}
    (hstep : Linear.Step (ge prog) s₁ t s₂)
    (hwt : Lineartyping.wt_state s₁)
    {target : Mach.State} (hmatch : match_states prog tprog s₁ target) :
    ∃ target',
      Smallstep.Plus (Mach.Step abi.kind return_address_offset) (tge tprog)
        target t target' ∧
      match_states prog tprog s₂ target' := by
  cases hstep with
  | exec_Lgetstack cs f sp sl ofs ty dst c ls m ls' hrs =>
      obtain ⟨spBlock, rfl⟩ := matched_state_stack_pointer prog tprog hmatch
      cases sl with
      | Local =>
          exact simulate_Lgetstack_local (prog := prog) (tprog := tprog)
            return_address_offset hrs hwt hmatch
      | Incoming =>
          exact simulate_Lgetstack_incoming (prog := prog) (tprog := tprog)
            return_address_offset hrs hwt hmatch
      | Outgoing =>
          exact simulate_Lgetstack_outgoing (prog := prog) (tprog := tprog)
            return_address_offset hrs hwt hmatch
  | exec_Lsetstack cs f sp src sl ofs ty c ls m ls' hrs =>
      obtain ⟨spBlock, rfl⟩ := matched_state_stack_pointer prog tprog hmatch
      cases sl with
      | Local =>
          exact simulate_Lsetstack_local (prog := prog) (tprog := tprog)
            return_address_offset hrs hwt hmatch
      | Incoming =>
          have hwritable := (Lineartyping.wt_state_setstack hwt).2
          simp [Lineartyping.slot_writable] at hwritable
      | Outgoing =>
          exact simulate_Lsetstack_outgoing (prog := prog) (tprog := tprog)
            return_address_offset hrs hwt hmatch
  | exec_Lop cs f sp op args res c ls m v ls' heval hrs =>
      obtain ⟨spBlock, rfl⟩ := matched_state_stack_pointer prog tprog hmatch
      exact simulate_Lop (prog := prog) (tprog := tprog) TRANSF
        return_address_offset heval hrs hmatch
  | exec_Lload cs f sp chunk addr args dst c ls m a v ls' haddr hload hrs =>
      obtain ⟨spBlock, rfl⟩ := matched_state_stack_pointer prog tprog hmatch
      exact simulate_Lload (prog := prog) (tprog := tprog) TRANSF
        return_address_offset haddr hload hrs hmatch
  | exec_Lstore cs f sp chunk addr args src c ls m m₁ a ls' haddr hstore
      hrs =>
      obtain ⟨spBlock, rfl⟩ := matched_state_stack_pointer prog tprog hmatch
      exact simulate_Lstore (prog := prog) (tprog := tprog) TRANSF
        return_address_offset haddr hstore hrs hmatch
  | exec_Lcall cs f sp sig ros c ls m fd hfind hsig =>
      obtain ⟨spBlock, rfl⟩ := matched_state_stack_pointer prog tprog hmatch
      exact simulate_Lcall (prog := prog) (tprog := tprog) TRANSF
        return_address_offset return_address_offset_exists hfind hsig hmatch
  | exec_Ltailcall cs f sp sig ros c ls m ls' fd m₁ hrs hfind hsig hfree =>
      exact simulate_Ltailcall (prog := prog) (tprog := tprog) TRANSF
        return_address_offset hrs hfind hsig hfree hwt hmatch
  | exec_Lbuiltin cs f sp ls m ef args res c vargs t vres ls' m₁ hargs
      hext hrs =>
      obtain ⟨spBlock, rfl⟩ := matched_state_stack_pointer prog tprog hmatch
      exact simulate_Lbuiltin (prog := prog) (tprog := tprog) TRANSF
        return_address_offset hargs hext hrs hwt hmatch
  | exec_Llabel cs f sp lbl c ls m =>
      obtain ⟨spBlock, rfl⟩ := matched_state_stack_pointer prog tprog hmatch
      exact simulate_Llabel (prog := prog) (tprog := tprog)
        return_address_offset hmatch
  | exec_Lgoto cs f sp lbl c ls m c' hlabel =>
      obtain ⟨spBlock, rfl⟩ := matched_state_stack_pointer prog tprog hmatch
      exact simulate_Lgoto (prog := prog) (tprog := tprog)
        return_address_offset hlabel hmatch
  | exec_Lcond_true cs f sp cond args lbl c ls m ls' c' heval hrs hlabel =>
      obtain ⟨spBlock, rfl⟩ := matched_state_stack_pointer prog tprog hmatch
      exact simulate_Lcond_true (prog := prog) (tprog := tprog)
        return_address_offset heval hrs hlabel hmatch
  | exec_Lcond_false cs f sp cond args lbl c ls m ls' heval hrs =>
      obtain ⟨spBlock, rfl⟩ := matched_state_stack_pointer prog tprog hmatch
      exact simulate_Lcond_false (prog := prog) (tprog := tprog)
        return_address_offset heval hrs hmatch
  | exec_Ljumptable cs f sp arg table c ls m n lbl c' ls' harg hnth hlabel
      hrs =>
      obtain ⟨spBlock, rfl⟩ := matched_state_stack_pointer prog tprog hmatch
      exact simulate_Ljumptable (prog := prog) (tprog := tprog)
        return_address_offset harg hnth hlabel hrs hmatch
  | exec_Lreturn cs f sp c ls m m₁ hfree =>
      exact simulate_Lreturn (prog := prog) (tprog := tprog)
        return_address_offset hfree hmatch
  | exec_function_internal cs f ls m ls' m₁ sp halloc hrs =>
      exact simulate_function_internal (prog := prog) (tprog := tprog)
        return_address_offset halloc hrs hwt hmatch
  | exec_function_external cs ef args result ls ls' m t m₁ hargs hext hrs =>
      exact simulate_function_external (prog := prog) (tprog := tprog) TRANSF
        return_address_offset hargs hext hrs hwt hmatch
  | exec_return cs f sp ls₀ c ls m =>
      obtain ⟨spBlock, rfl⟩ :=
        matched_return_head_stack_pointer prog tprog hmatch
      exact simulate_return (prog := prog) (tprog := tprog)
        return_address_offset hwt hmatch

omit TRANSF in
/-- Matching final source states are final target states with the same exit
code. -/
theorem transf_final_states {st₁ : Linear.State} {st₂ : Mach.State}
    {result : Int32} (hmatch : match_states prog tprog st₁ st₂)
    (hfinal : Linear.FinalState st₁ result) :
    Mach.FinalState st₂ result := by
  cases hfinal with
  | final_state_intro ls m result hresult =>
      cases hmatch with
      | «return» cs ls m cs' rs m' j sg hstacks hagregs hsep =>
          cases hstacks with
          | empty sg htail =>
              have hloc : loc_result signature_main = .One .R0 := rfl
              have hsource : ls (.R .R0) = .Vint result := by
                simpa [hloc, Locmap.getpair, map_rpair] using hresult
              have hinj := hagregs .R0
              rw [hsource] at hinj
              exact .final_state_intro rs m' .R0 result hloc
                (inject_int_source_inv hinj)

omit [Mach.Origin] in
/-- Every source fundef in a successfully matched program passes the Linear
type checker. -/
theorem wt_prog : Lineartyping.wt_program prog := by
  intro id fd hmem
  obtain ⟨entry, hentryMem, hrel⟩ := ListForall2.in_left TRANSF.1 hmem
  obtain ⟨id', gd⟩ := entry
  rcases hrel with ⟨hid, hglob⟩
  simp only at hid
  subst id'
  cases hglob with
  | fun_def hlink htrans =>
      cases fd with
      | External ef => trivial
      | Internal f =>
          simp only [Stacking.transf_fundef, transf_partial_fundef] at htrans
          cases htf : Stacking.transf_function f with
          | error msg => simp [htf] at htrans
          | ok tf => exact transf_function_well_typed htf

/-- Initial Linear states have matching initial Mach states. -/
theorem transf_initial_states {st₁ : Linear.State}
    (hinit : Linear.InitialState prog st₁) :
    ∃ st₂, Mach.InitialState tprog st₂ ∧
      match_states prog tprog st₁ st₂ := by
  cases hinit with
  | initial_state_intro b f m₀ hmem hsymbol hfun hsig =>
      obtain ⟨tf, hfun', htrans⟩ :=
        function_ptr_translated prog tprog TRANSF hfun
      let j := Mem.flat_inj m₀.nextblock
      let initLs := Locmap.init (.Vundef : Val)
      let initRs := Mach.Regmap.init (.Vundef : Val)
      have htail : tailcall_possible (Linear.funsig f) := by
        rw [hsig]
        intro l hl
        rw [loc_arguments_main abi.kind] at hl
        simp [regs_of_rpairs] at hl
      have hminj : (minjection j m₀).m_pred m₀ := by
        exact Genv.initmem_inject prog hmem
      have hglobal : (globalenv_inject (ge prog) j).m_pred m₀ := by
        refine ⟨m₀.nextblock, Pos.le_refl _, ?_⟩
        apply GlobalenvPreserved.intro
        · intro block hvalid
          simp [j, Mem.flat_inj, hvalid]
        · intro b₁ b₂ delta hmap hvalid
          unfold j Mem.flat_inj at hmap
          by_cases hb₁ : Pos.lt b₁ m₀.nextblock
          · simp [hb₁] at hmap
            exact hmap.1
          · simp [hb₁] at hmap
        · intro id block hfind
          exact Genv.find_symbol_not_fresh prog hmem hfind
        · intro block fd hfind
          exact Genv.find_funct_ptr_not_fresh prog hmem hfind
        · intro block gv hfind
          exact Genv.find_var_info_not_fresh prog hmem hfind
      have hrest : (sepconj (minjection j m₀)
          (globalenv_inject (ge prog) j)).m_pred m₀ :=
        ⟨hminj, hglobal, fun _ _ _ hfalse => hfalse.elim⟩
      have hsep : (sepconj (stack_contents j [] [])
          (sepconj (minjection j m₀)
            (globalenv_inject (ge prog) j))).m_pred m₀ := by
        change (sepconj (pure True)
          (sepconj (minjection j m₀)
            (globalenv_inject (ge prog) j))).m_pred m₀
        exact ⟨True.intro, hrest, fun _ _ hfalse _ => hfalse.elim⟩
      refine ⟨Mach.State.Callstate [] b initRs m₀, ?_, ?_⟩
      · apply Mach.InitialState.initial_state_intro b m₀
        · exact Genv.init_mem_transf_partial Stacking.transf_fundef TRANSF hmem
        · rw [match_program_main TRANSF,
            symbols_preserved prog tprog TRANSF]
          exact hsymbol
      · apply match_states.call [] f initLs m₀ [] b initRs m₀ j tf
        · exact .empty (Linear.funsig f) htail
        · exact htrans
        · exact hfun'
        · intro r
          exact .val_inject_undef _
        · exact hsep

/-- Semantic preservation of the complete stacking pass. -/
theorem transf_program_correct [ExternalCalls]
    (return_address_offset : Mach.Function → Mach.code → Ptrofs → Prop)
    (return_address_offset_exists : ∀ f sg ros c,
      (.Mcall sg ros :: c) <:+ f.fn_code →
      ∃ ofs, return_address_offset f c ofs) :
    Smallstep.ForwardSimulation (Linear.semantics prog)
      (Mach.semantics abi.kind return_address_offset tprog) := by
  let ms : Linear.State → Mach.State → Prop :=
    fun source target =>
      Lineartyping.wt_state source ∧ match_states prog tprog source target
  apply Smallstep.forward_simulation_plus
    (L₁ := Linear.semantics prog)
    (L₂ := Mach.semantics abi.kind return_address_offset tprog)
    (senv_preserved prog tprog TRANSF).2.1 ms
  · intro source hinit
    obtain ⟨target, hinitTarget, hmatch⟩ :=
      transf_initial_states prog tprog TRANSF hinit
    exact ⟨target, hinitTarget,
      Lineartyping.wt_initial_state prog (wt_prog prog tprog TRANSF) hinit,
      hmatch⟩
  · intro source target result hms hfinal
    exact transf_final_states prog tprog hms.2 hfinal
  · intro source trace source' hstep target hms
    obtain ⟨target', hplus, hmatch'⟩ :=
      transf_step_correct prog tprog TRANSF return_address_offset
        return_address_offset_exists hstep hms.1 hms.2
    exact ⟨target', hplus,
      Lineartyping.step_type_preservation prog (wt_prog prog tprog TRANSF)
        hstep hms.1,
      hmatch'⟩

end Preservation

end LCC.AArch64.Stackingproof
