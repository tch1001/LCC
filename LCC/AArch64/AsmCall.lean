/-
  The return-address relation from backend/Asmgenproof0.v, AArch64
  function calls and partial memory agreement across stack frames.
-/
import LCC.AArch64.AsmFrames
import LCC.AArch64.AsmRegister

namespace LCC.AArch64.Asmgen
open Asm Smallstep

def return_address_offset (syms : Symbols) (f : Mach.Function)
    (c : Mach.code) (ofs : Ptrofs) : Prop :=
  ∀ tf tc, transf_function syms f = .ok tf → transl_code syms f c false = .ok tc →
    ∃ pre, tf.fn_code = pre ++ tc ∧ POfs.unsigned ofs = list_length_z pre

theorem return_address_unique {syms : Symbols} {f : Mach.Function} {c : Mach.code}
    {tf : Asm.Function} {tc : Code} {ra ra' : Ptrofs}
    (hf : transf_function syms f = .ok tf) (hc : transl_code syms f c false = .ok tc)
    (h : return_address_offset syms f c ra) (h' : return_address_offset syms f c ra') :
    ra = ra' := by
  obtain ⟨p, hp, e⟩ := h tf tc hf hc
  obtain ⟨p', hp', e'⟩ := h' tf tc hf hc
  have same := List.append_cancel_right (hp.symm.trans hp')
  subst p'
  exact (I64.repr_unsigned ra).symm.trans
    ((congrArg POfs.repr (e.trans e'.symm)).trans (I64.repr_unsigned ra'))

theorem function_translation {syms : Symbols} {p : Mach.program} {tp : Asm.Program}
    {fb : Block} {f : Mach.Function} {tf : Asm.Function} (tr : match_prog syms p tp)
    (fn : LCC.Genv.find_funct_ptr (LCC.Genv.globalenv p) fb = some (.Internal f))
    (target : LCC.Genv.find_funct_ptr (LCC.Genv.globalenv tp) fb = some (.Internal tf)) :
    transf_function syms f = .ok tf := by
  obtain ⟨tf', ht, code⟩ := functions_translated tr fn
  rw [target] at ht
  cases ht
  unfold transf_fundef transf_partial_fundef at code
  cases h : transf_function syms f <;> simp only [h, Res.bind_def, Res.bind, Res.pure_def] at code
  · cases code
    rfl
  · contradiction

/-- At each translated call site an offset really exists. Any offset
    satisfying the relation has to be this one. -/
theorem call_site {syms : Symbols} {p : Mach.program} {tp : Asm.Program}
    {fb : Block} {f : Mach.Function} {c : Mach.code} {rs : Regset} {i : Instruction} {k : Code}
    (tr : match_prog syms p tp)
    (fn : LCC.Genv.find_funct_ptr (LCC.Genv.globalenv p) fb = some (.Internal f))
    (tail : transl_code syms f c false = .ok k)
    (loc : Located (LCC.Genv.globalenv tp) rs (i :: k)) (pc : InBlock rs fb) :
    ∃ ra, (∀ ofs, return_address_offset syms f c ofs ↔ ofs = ra) ∧
      Val.offset_ptr (rs .PC) POfs.one = .Vptr fb ra ∧
      ∀ t : Regset, t .PC = .Vptr fb ra → Located (LCC.Genv.globalenv tp) t k := by
  obtain ⟨b, tf, pre, lookup, bound, shape, here⟩ := loc.next (rs' := nextinstr rs) rfl
  obtain ⟨o, ho⟩ := same_block_next (rs := rs) (rs' := nextinstr rs) rfl fb pc
  have hb : b = fb := (Val.Vptr.inj (here.symm.trans ho)).1
  subst b
  have trans := function_translation tr fn lookup
  let ra := POfs.repr (list_length_z pre)
  have hra : return_address_offset syms f c ra := by
    intro tf' k' hf hk
    rw [trans] at hf
    rw [tail] at hk
    cases hf
    cases hk
    refine ⟨pre, shape, I64.unsigned_repr _ (by simp [list_length_z]) ?_⟩
    rw [shape] at bound
    simp only [list_length_z, List.length_append] at *
    change _ ≤ POfs.max_unsigned
    omega
  exact ⟨ra, fun _ => ⟨fun h => return_address_unique trans tail h hra,
    fun h => h.symm ▸ hra⟩, here, fun _ h => ⟨fb, tf, pre, lookup, bound, shape, h⟩⟩

private theorem indirect_target {ge : Mach.genv} {r : Mreg} {ir : Ireg}
    {ms : Mach.regset} {rs : Regset} {fb : Block}
    (hr : ireg_of r = .ok ir) (agree : Agree ms rs)
    (find : Mach.find_function_ptr ge (.inl r) ms = some fb) :
    rs (.IR ir) = .Vptr fb POfs.zero := by
  have le := agree r
  rw [ireg_of_eq hr] at le
  simp only [Mach.find_function_ptr] at find
  cases hx : ms r <;> rw [hx] at find le <;> try contradiction
  dsimp only at find
  split at find
  next he =>
    cases find
    have ho := I64.same_if_eq _ _ he
    subst_vars
    have read := (show ∀ {v : Val} {b : Block}, Val.lessdef (.Vptr b POfs.zero) v →
        v = .Vptr b POfs.zero from fun {_ _} hv => by cases hv; rfl) le
    exact read
  next => contradiction

theorem transl_call_inv {syms : Symbols} {f : Mach.Function} {before : Bool}
    {sg : Signature} {ros : Sum Mreg Ident} {k ac : Code}
    (h : transl_instr syms f (.Mcall sg ros) before k = .ok ac) :
    ∃ i, ac = i :: k ∧ (∀ l, i ≠ .Plabel l) ∧
      ∀ (ge : Mach.genv) (tge : Asm.Genv) (rel : Relocation)
        (ms : Mach.regset) (rs : Regset) (fb : Block),
        (∀ id, LCC.Genv.find_symbol tge id = LCC.Genv.find_symbol ge id) →
        Agree ms rs → Mach.find_function_ptr ge ros ms = some fb →
        ∀ tf m, exec_instr rel tge tf i rs m =
          .Next (Asm.set (Asm.set rs (.IR .X30) (Val.offset_ptr (rs .PC) POfs.one))
            .PC (.Vptr fb POfs.zero)) m := by
  cases ros with
  | inr id =>
    change Res.ok (.Pbl id sg :: k) = .ok ac at h
    cases h
    refine ⟨_, rfl, by simp, ?_⟩
    intro ge tge rel ms rs fb sym agree find tf m
    change LCC.Genv.find_symbol ge id = some fb at find
    have addr : LCC.Genv.symbol_address tge id 0 = .Vptr fb POfs.zero := by
      rw [LCC.Genv.symbol_address, sym, find]
      rfl
    rw [← addr]
    rfl
  | inl r =>
    change Res.bind (ireg_of r) (fun a => .ok (.Pblr a sg :: k)) = .ok ac at h
    cases hr : ireg_of r <;> simp only [hr, Res.bind] at h <;> try contradiction
    cases h
    refine ⟨_, rfl, by simp, ?_⟩
    intro ge tge rel ms rs fb sym agree find tf m
    rw [← indirect_target hr agree find]
    rfl

theorem transl_tailcall_inv {syms : Symbols} {f : Mach.Function} {before : Bool}
    {sg : Signature} {ros : Sum Mreg Ident} {k ac : Code}
    (h : transl_instr syms f (.Mtailcall sg ros) before k = .ok ac) :
    ∃ i, ac = make_epilogue f (i :: k) ∧ (∀ l, i ≠ .Plabel l) ∧
      ∀ (ge : Mach.genv) (tge : Asm.Genv) (rel : Relocation)
        (ms : Mach.regset) (rs : Regset) (fb : Block),
        (∀ id, LCC.Genv.find_symbol tge id = LCC.Genv.find_symbol ge id) →
        Agree ms rs → Mach.find_function_ptr ge ros ms = some fb →
        ∀ tf m, exec_instr rel tge tf i rs m =
          .Next (Asm.set rs .PC (.Vptr fb POfs.zero)) m := by
  cases ros with
  | inr id =>
    change Res.ok (make_epilogue f (.Pbs id sg :: k)) = .ok ac at h
    cases h
    refine ⟨_, rfl, by simp, ?_⟩
    intro ge tge rel ms rs fb sym agree find tf m
    change LCC.Genv.find_symbol ge id = some fb at find
    have addr : LCC.Genv.symbol_address tge id 0 = .Vptr fb POfs.zero := by
      rw [LCC.Genv.symbol_address, sym, find]
      rfl
    rw [← addr]
    rfl
  | inl r =>
    change Res.bind (ireg_of r) (fun a => .ok (make_epilogue f (.Pbr a sg :: k))) = .ok ac at h
    cases hr : ireg_of r <;> simp only [hr, Res.bind] at h <;> try contradiction
    cases h
    refine ⟨_, rfl, by simp, ?_⟩
    intro ge tge rel ms rs fb sym agree find tf m
    rw [← indirect_target hr agree find]
    rfl

theorem enter_extends [ExternalCalls] (abi : Archi.AbiKind) (rel : Relocation)
    {ge : Asm.Genv} {ms : Mach.regset} {rs : Regset} {stack : List Mach.Stackframe}
    {m tm m₁ m₂ m₃ : Mem} {b : Block} {sz : Int} {link ra : Ptrofs} {k : Code}
    (loc : Located ge rs (.Pallocframe sz link ra :: .Pcfi_rel_offset (POfs.to_int ra) :: k))
    (sp : rs .SP = Mach.parent_sp stack) (lr : rs (.IR .X30) = Mach.parent_ra stack)
    (agree : Agree ms rs) (ext : Mem.«extends» m tm)
    (alloc : Mem.alloc m 0 sz = (m₁, b))
    (saveSP : Mach.store_stack m₁ (.Vptr b POfs.zero) Tptr link (Mach.parent_sp stack) = some m₂)
    (saveRA : Mach.store_stack m₂ (.Vptr b POfs.zero) Tptr ra (Mach.parent_ra stack) = some m₃) :
    ∃ t tm', Plus (Step abi rel) ge (.State rs tm) E0 (.State t tm') ∧ Located ge t k ∧
      t .SP = .Vptr b POfs.zero ∧ t (.IR .X15) = Mach.parent_sp stack ∧ SameBlock rs t ∧
      Agree (Mach.undef_regs destroyed_at_function_entry ms) t ∧ Mem.«extends» m₃ tm' := by
  rw [← sp] at saveSP
  rw [← lr] at saveRA
  obtain ⟨t₁, ha, ext₁⟩ := Mem.alloc_extends ext alloc (Int.le_refl _) (Int.le_refl _)
  obtain ⟨t₂, hs, ext₂⟩ := Mem.storev_extends ext₁ saveSP (.lessdef_refl _) (.lessdef_refl _)
  obtain ⟨t₃, hr, ext₃⟩ := Mem.storev_extends ext₂ saveRA (.lessdef_refl _) (.lessdef_refl _)
  obtain ⟨t, steps, next, tsp, parent, same, kept⟩ := prologue_steps abi rel loc ha hs hr
  refine ⟨t, t₃, steps, next, tsp, parent.trans sp, same, ?_, ext₃⟩
  intro r
  by_cases he : r = .R15
  · simp only [destroyed_at_function_entry, Mach.undef_regs, Mach.Regmap.set, he, if_true]
    exact .lessdef_undef _
  · rw [kept _ he]
    simpa [destroyed_at_function_entry, Mach.undef_regs, Mach.Regmap.set, he] using agree r

theorem load_defined_extends {m tm : Mem} {sp v : Val} {ofs : Ptrofs} (ext : Mem.«extends» m tm)
    (load : Mach.load_stack m sp Tptr ofs = some v) (defined : v ≠ .Vundef) :
    Mach.load_stack tm sp Tptr ofs = some v := by
  obtain ⟨v', load', le⟩ := Mem.loadv_extends ext load (.lessdef_refl _)
  cases le
  · exact load'
  · contradiction


private theorem external_arg {ms : Mach.regset} {rs : Regset} {m tm : Mem}
    {l : Loc} {v : Val} (agree : Agree ms rs) (ext : Mem.«extends» m tm)
    (arg : Mach.ExtcallArg ms m (rs .SP) l v) :
    ∃ w, ExtcallArg rs tm l w ∧ Val.lessdef v w := by
  cases arg with
  | extcall_arg_reg r => exact ⟨_, .extcall_arg_reg r, agree r⟩
  | extcall_arg_stack ofs ty v load =>
    obtain ⟨w, h, le⟩ := Mem.loadv_extends ext load (.lessdef_refl _)
    exact ⟨w, .extcall_arg_stack ofs ty w h, le⟩

private theorem external_pair {ms : Mach.regset} {rs : Regset} {m tm : Mem}
    {l : Rpair Loc} {v : Val} (agree : Agree ms rs) (ext : Mem.«extends» m tm)
    (arg : Mach.ExtcallArgPair ms m (rs .SP) l v) :
    ∃ w, ExtcallArgPair rs tm l w ∧ Val.lessdef v w := by
  cases arg with
  | extcall_arg_one l v h =>
    obtain ⟨w, arg, le⟩ := external_arg agree ext h
    exact ⟨w, .extcall_arg_one _ _ arg, le⟩
  | extcall_arg_twolong hi lo u v hu hv =>
    obtain ⟨u', arg₁, le₁⟩ := external_arg agree ext hu
    obtain ⟨v', arg₂, le₂⟩ := external_arg agree ext hv
    exact ⟨_, .extcall_arg_twolong _ _ _ _ arg₁ arg₂, Val.longofwords_lessdef _ _ _ _ le₁ le₂⟩

theorem external_arguments {abi : Archi.AbiKind} {sg : Signature} {ms : Mach.regset}
    {rs : Regset} {m tm : Mem} {args : List Val} (agree : Agree ms rs)
    (ext : Mem.«extends» m tm) (h : Mach.extcall_arguments abi ms m (rs .SP) sg args) :
    ∃ args', extcall_arguments abi rs tm sg args' ∧ Val.lessdef_list args args' := by
  unfold extcall_arguments Mach.extcall_arguments at *
  generalize loc_arguments abi sg = locs at *
  induction h with
  | nil => exact ⟨[], .nil, .lessdef_list_nil⟩
  | cons h _ ih =>
    obtain ⟨w, arg, le⟩ := external_pair agree ext h
    obtain ⟨ws, args, les⟩ := ih
    exact ⟨w :: ws, .cons arg args, .lessdef_list_cons le les⟩

theorem external_result (sg : Signature) {ms : Mach.regset} {rs : Regset} {v w : Val}
    (agree : Agree ms rs) (le : Val.lessdef v w) :
    let t := Asm.set (set_pair (loc_external_result sg) w (undef_caller_save_regs rs))
      .PC (rs (.IR .X30))
    t .PC = rs (.IR .X30) ∧ t .SP = rs .SP ∧
      Agree (Mach.set_pair (loc_result sg) v (Mach.undef_caller_save_regs ms)) t := by
  obtain ⟨dst, hdst⟩ := loc_result_one sg
  simp only [loc_external_result, hdst, map_rpair, set_pair, Mach.set_pair]
  refine ⟨rfl, ?_, ?_⟩
  · simp [Asm.set, Ne.symm (preg_not_reserved dst).2.2.2.1]
    rfl
  · intro r
    by_cases he : r = dst
    · subst r
      simpa [Asm.set, Mach.Regmap.set, (preg_not_reserved dst).2.2.2.2] using le
    · have ne : preg_of r ≠ preg_of dst := fun eq => he (preg_of_injective eq)
      simp only [Asm.set, Mach.Regmap.set, if_neg he, if_neg ne,
        if_neg (preg_not_reserved r).2.2.2.2, undef_caller_save_regs_preg,
        Mach.undef_caller_save_regs]
      split
      · exact agree r
      · exact .lessdef_refl _

theorem external_step [ExternalCalls] (abi : Archi.AbiKind) (rel : Relocation)
    {syms : Symbols} {p : Mach.program} {tp : Asm.Program} {fb : Block}
    {ef : ExternalFunction} {m tm m' : Mem} {ms : Mach.regset} {rs : Regset}
    {args : List Val} {result : Val} {trace : Trace} (tr : match_prog syms p tp)
    (fn : LCC.Genv.find_funct_ptr (LCC.Genv.globalenv p) fb = some (.External ef))
    (pc : rs .PC = .Vptr fb POfs.zero) (agree : Agree ms rs) (ext : Mem.«extends» m tm)
    (arg : Mach.extcall_arguments abi ms m (rs .SP) (ef_sig ef) args)
    (call : external_call ef (LCC.Genv.to_senv (LCC.Genv.globalenv p)) args m trace result m') :
    ∃ t tm', Step abi rel (LCC.Genv.globalenv tp) (.State rs tm) trace (.State t tm') ∧
      t .PC = rs (.IR .X30) ∧ t .SP = rs .SP ∧
      Agree (Mach.set_pair (loc_result (ef_sig ef)) result (Mach.undef_caller_save_regs ms)) t ∧
      Mem.«extends» m' tm' := by
  obtain ⟨tf, lookup, ht⟩ := functions_translated tr fn
  change Res.ok (LCC.Fundef.External ef) = Res.ok tf at ht
  cases ht
  obtain ⟨args', actual, le⟩ := external_arguments agree ext arg
  obtain ⟨v, tm', call', hv, ext', _⟩ :=
    (external_call_spec ef).ec_mem_extends _ _ _ _ _ _ _ _ call ext le
  have h := (external_call_spec ef).ec_symbols_preserved _ _ _ _ _ _ _ (senv_preserved tr) call'
  obtain ⟨tpc, tsp, result⟩ := external_result (ef_sig ef) agree hv
  exact ⟨_, tm', .exec_step_external _ _ _ _ _ _ _ _ _ pc lookup actual h rfl,
    tpc, tsp, result, ext'⟩

end LCC.AArch64.Asmgen
