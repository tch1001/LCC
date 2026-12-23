/- Registers, arguments and callees of Mach under a memory injection. -/
import LCC.AArch64.ExpandInstr

namespace LCC.AArch64.Expand
open Asm Asmgen Smallstep

variable {j j' : Meminj} {ms ms' : Mach.regset} {rs t : Regset} {m tm : Mem}

def Related (j : Meminj) (ms ms' : Mach.regset) : Prop := ∀ r, Val.inject j (ms r) (ms' r)

theorem Related.through (h : Related j ms ms') (a : Agree ms' t) : Related j ms (t ∘ preg_of) :=
  fun r => Mem.val_inject_lessdef_compose (h r) (a r)

theorem Related.same (h : Related j ms (rs ∘ preg_of)) (k : ∀ r, t (preg_of r) = rs (preg_of r)) :
    Related j ms (t ∘ preg_of) := fun r => by
  change Val.inject j (ms r) (t (preg_of r))
  rw [k r]
  exact h r

theorem Related.incr (h : Related j ms ms') (i : inject_incr j j') : Related j' ms ms' :=
  fun r => val_inject_incr _ _ _ _ i (h r)

theorem Related.set (h : Related j ms ms') {v w : Val} (hv : Val.inject j v w) (d : Mreg) :
    Related j (Mach.Regmap.set d v ms) (Mach.Regmap.set d w ms') := by
  intro r
  simp only [Mach.Regmap.set]
  split
  · exact hv
  · exact h r

theorem Related.undef (h : Related j ms ms') (l : List Mreg) :
    Related j (Mach.undef_regs l ms) (Mach.undef_regs l ms') := by
  induction l with
  | nil => exact h
  | cons a l ih => exact ih.set (.val_inject_undef _) a

/-- Registers that the source forgets may keep any value in the target. -/
theorem Related.forget (h : Related j ms ms') (l : List Mreg) : Related j (Mach.undef_regs l ms) ms' := by
  induction l with
  | nil => exact h
  | cons a l ih =>
    intro r
    simp only [Mach.undef_regs, Mach.Regmap.set]
    split
    · exact .val_inject_undef _
    · exact ih r

theorem Related.args (h : Related j ms ms') (l : List Mreg) :
    Val.inject_list j (Mach.reglist ms l) (Mach.reglist ms' l) := by
  induction l with
  | nil => exact .inject_list_nil
  | cons a l ih => exact .inject_list_cons (h a) ih

theorem Related.set_res (res : BuiltinRes Mreg) {v w : Val} (h : Related j ms ms')
    (hv : Val.inject j v w) : Related j (Mach.set_res res v ms) (Mach.set_res res w ms') := by
  induction res generalizing v w ms ms' with
  | BR_none => exact h
  | BR d => exact h.set hv d
  | BR_splitlong _ _ hi lo => exact lo (hi h (Val.hiword_inject _ _ _ hv)) (Val.loword_inject _ _ _ hv)

theorem Related.returned (sg : Signature) {v w : Val} (h : Related j ms ms') (hv : Val.inject j v w) :
    Related j (Mach.set_pair (loc_result sg) v (Mach.undef_caller_save_regs ms))
      (Mach.set_pair (loc_result sg) w (Mach.undef_caller_save_regs ms')) := by
  obtain ⟨d, hd⟩ := loc_result_one sg
  rw [hd]
  refine Related.set (fun r => ?_) hv d
  simp only [Mach.undef_caller_save_regs]
  split
  · exact h r
  · exact .val_inject_undef _

theorem inject_lessdef_list {xs ys zs : List Val} (h : Val.inject_list j xs ys)
    (l : Val.lessdef_list ys zs) : Val.inject_list j xs zs := by
  induction h generalizing zs with
  | inject_list_nil => cases l; exact .inject_list_nil
  | inject_list_cons hx _ ih =>
    cases l with
    | lessdef_list_cons hy t => exact .inject_list_cons (Mem.val_inject_lessdef_compose hx hy) (ih t)

/-! ## Symbols -/

variable {F V : Type} {pge : LCC.Genv.T F V}

theorem symbol_inject (g : ∀ b, Pos.lt b pge.genv_next → j b = some (b, 0)) (id : Ident) (o : Ptrofs) :
    Val.inject j (LCC.Genv.symbol_address pge id o) (LCC.Genv.symbol_address pge id o) := by
  unfold LCC.Genv.symbol_address
  split
  · rename_i b hb
    exact .inject_ptr _ _ _ _ _ (g _ (pge.genv_symb_range hb)) (I64.add_zero _).symm
  · exact .val_inject_undef _

/-! ## Builtin arguments -/

theorem builtin_arg_inject {A : Type} {e e' : A → Val} {sp sp' : Val} {a : BuiltinArg A} {v : Val}
    (h : EvalBuiltinArg (LCC.Genv.to_senv pge) e sp m a v)
    (g : ∀ b, Pos.lt b pge.genv_next → j b = some (b, 0)) (hs : Val.inject j sp sp')
    (he : ∀ x, Val.inject j (e x) (e' x)) (hm : Mem.inject j m tm) :
    ∃ w, EvalBuiltinArg (LCC.Genv.to_senv pge) e' sp' tm a w ∧ Val.inject j v w := by
  have sym : ∀ id o, Val.inject j (Senv.symbol_address (LCC.Genv.to_senv pge) id o)
      (Senv.symbol_address (LCC.Genv.to_senv pge) id o) := symbol_inject g
  induction h with
  | eval_BA x => exact ⟨_, .eval_BA x, he x⟩
  | eval_BA_int n => exact ⟨_, .eval_BA_int n, .inject_int n⟩
  | eval_BA_long n => exact ⟨_, .eval_BA_long n, .inject_long n⟩
  | eval_BA_float n => exact ⟨_, .eval_BA_float n, .inject_float n⟩
  | eval_BA_single n => exact ⟨_, .eval_BA_single n, .inject_single n⟩
  | eval_BA_loadstack chunk o v h =>
    obtain ⟨w, h', hw⟩ := Mem.loadv_inject hm h (Val.offset_ptr_inject j _ _ o hs)
    exact ⟨w, .eval_BA_loadstack chunk o w h', hw⟩
  | eval_BA_addrstack o => exact ⟨_, .eval_BA_addrstack o, Val.offset_ptr_inject j _ _ o hs⟩
  | eval_BA_loadglobal chunk id o v h =>
    obtain ⟨w, h', hw⟩ := Mem.loadv_inject hm h (sym id o)
    exact ⟨w, .eval_BA_loadglobal chunk id o w h', hw⟩
  | eval_BA_addrglobal id o => exact ⟨_, .eval_BA_addrglobal id o, sym id o⟩
  | eval_BA_splitlong _ _ _ _ _ _ hi lo =>
    obtain ⟨_, h₁, i₁⟩ := hi
    obtain ⟨_, h₂, i₂⟩ := lo
    exact ⟨_, .eval_BA_splitlong _ _ _ _ h₁ h₂, Val.longofwords_inject j _ _ _ _ i₁ i₂⟩
  | eval_BA_addptr _ _ _ _ _ _ l r =>
    obtain ⟨_, h₁, i₁⟩ := l
    obtain ⟨_, h₂, i₂⟩ := r
    exact ⟨_, .eval_BA_addptr _ _ _ _ h₁ h₂, Val.addl_inject j _ _ _ _ i₁ i₂⟩

theorem builtin_args_inject {A : Type} {e e' : A → Val} {sp sp' : Val} {l : List (BuiltinArg A)}
    {vs : List Val} (h : EvalBuiltinArgs (LCC.Genv.to_senv pge) e sp m l vs)
    (g : ∀ b, Pos.lt b pge.genv_next → j b = some (b, 0)) (hs : Val.inject j sp sp')
    (he : ∀ x, Val.inject j (e x) (e' x)) (hm : Mem.inject j m tm) :
    ∃ ws, EvalBuiltinArgs (LCC.Genv.to_senv pge) e' sp' tm l ws ∧ Val.inject_list j vs ws := by
  induction h with
  | nil => exact ⟨[], .nil, .inject_list_nil⟩
  | cons h _ ih =>
    obtain ⟨w, h', hw⟩ := builtin_arg_inject h g hs he hm
    obtain ⟨ws, t, hws⟩ := ih
    exact ⟨w :: ws, .cons h' t, .inject_list_cons hw hws⟩

/-! ## Arguments of external functions -/

private theorem external_arg {sp : Val} {l : Loc} {v : Val} (h : Related j ms (rs ∘ preg_of))
    (hs : Val.inject j sp (rs .SP)) (hm : Mem.inject j m tm) (arg : Mach.ExtcallArg ms m sp l v) :
    ∃ w, ExtcallArg rs tm l w ∧ Val.inject j v w := by
  cases arg with
  | extcall_arg_reg r => exact ⟨_, .extcall_arg_reg r, h r⟩
  | extcall_arg_stack o ty v load =>
    obtain ⟨w, load', hw⟩ := Mem.loadv_inject hm load (Val.offset_ptr_inject j _ _ _ hs)
    exact ⟨w, .extcall_arg_stack o ty w load', hw⟩

theorem external_args_inject {abi : Archi.AbiKind} {sg : Signature} {sp : Val} {vs : List Val}
    (h : Related j ms (rs ∘ preg_of)) (hs : Val.inject j sp (rs .SP)) (hm : Mem.inject j m tm)
    (args : Mach.extcall_arguments abi ms m sp sg vs) :
    ∃ ws, extcall_arguments abi rs tm sg ws ∧ Val.inject_list j vs ws := by
  unfold extcall_arguments Mach.extcall_arguments at *
  generalize loc_arguments abi sg = locs at *
  induction args with
  | nil => exact ⟨[], .nil, .inject_list_nil⟩
  | cons arg _ ih =>
    obtain ⟨ws, args, hws⟩ := ih
    cases arg with
    | extcall_arg_one l v a =>
      obtain ⟨w, a', hw⟩ := external_arg h hs hm a
      exact ⟨w :: ws, .cons (.extcall_arg_one _ _ a') args, .inject_list_cons hw hws⟩
    | extcall_arg_twolong hi lo u v a b =>
      obtain ⟨u', a', hu⟩ := external_arg h hs hm a
      obtain ⟨v', b', hv⟩ := external_arg h hs hm b
      exact ⟨_, .cons (.extcall_arg_twolong _ _ _ _ a' b') args,
        .inject_list_cons (Val.longofwords_inject j _ _ _ _ hu hv) hws⟩

/-! ## Callees -/

private theorem callee {ge : Mach.genv} {ros : Sum Mreg Ident} {fb : Block}
    (h : Related j ms (rs ∘ preg_of)) (g : ∀ b, Pos.lt b ge.genv_next → j b = some (b, 0))
    (find : Mach.find_function_ptr ge ros ms = some fb) :
    match ros with
    | .inl r => Val.inject j (.Vptr fb POfs.zero) (rs (preg_of r))
    | .inr id => Val.inject j (.Vptr fb POfs.zero) (LCC.Genv.symbol_address ge id POfs.zero) := by
  cases ros with
  | inl r =>
    have hr : Val.inject j (ms r) (rs (preg_of r)) := h r
    simp only [Mach.find_function_ptr] at find
    split at find
    · rename_i b o e
      split at find
      · rename_i ho
        cases find
        rw [e, I64.same_if_eq _ _ ho] at hr
        exact hr
      · contradiction
    · contradiction
  | inr id =>
    change LCC.Genv.find_symbol ge id = some fb at find
    have := symbol_inject g id POfs.zero
    simp only [LCC.Genv.symbol_address, find] at this ⊢
    exact this

/-- A call sets the return address and jumps. The callee need not be the
    address of a function: the source gets stuck later if it is not. -/
theorem call_shape {syms : Symbols} {f : Mach.Function} {before : Bool} {sg : Signature}
    {ros : Sum Mreg Ident} {k ac : Code} (h : transl_instr syms f (.Mcall sg ros) before k = .ok ac)
    (rel : Relocation) (ge : Genv) :
    ∃ i, ac = i :: k ∧ single i = true ∧ Expanded.usesSP i = false ∧ 0 < byteSize i ∧
      ∀ (pge : Mach.genv) (j : Meminj) (ms : Mach.regset) (rs : Regset) (fb : Block),
        (∀ id, LCC.Genv.find_symbol ge id = LCC.Genv.find_symbol pge id) →
        (∀ b, Pos.lt b pge.genv_next → j b = some (b, 0)) → Related j ms (rs ∘ preg_of) →
        Mach.find_function_ptr pge ros ms = some fb →
        ∃ pc, Val.inject j (.Vptr fb POfs.zero) pc ∧ ∀ f m, Expanded.exec rel ge f i rs m =
          .Next (Asm.set (Asm.set rs (.IR .X30) (Expanded.returnAddress f (rs .PC))) .PC
            (Expanded.enter ge pc)) m := by
  cases ros with
  | inr id =>
    cases h
    refine ⟨_, rfl, rfl, rfl, Nat.zero_lt_succ 3, fun pge j ms rs fb sym g regs find => ⟨_, callee regs g find, fun _ _ => ?_⟩⟩
    have : LCC.Genv.symbol_address pge id POfs.zero = LCC.Genv.symbol_address ge id 0 := by
      simp only [LCC.Genv.symbol_address, sym]
      rfl
    rw [this]
    rfl
  | inl r =>
    change Res.bind (ireg_of r) (fun a => .ok (.Pblr a sg :: k)) = .ok ac at h
    cases hr : ireg_of r <;> simp only [hr, Res.bind] at h <;> try contradiction
    cases h
    refine ⟨_, rfl, rfl, rfl, Nat.zero_lt_succ 3, fun pge j ms rs fb sym g regs find => ⟨_, callee regs g find, fun _ _ => ?_⟩⟩
    rw [ireg_of_eq hr]
    rfl

theorem tailcall_shape {syms : Symbols} {f : Mach.Function} {before : Bool} {sg : Signature}
    {ros : Sum Mreg Ident} {k ac : Code}
    (h : transl_instr syms f (.Mtailcall sg ros) before k = .ok ac) (rel : Relocation) (ge : Genv) :
    ∃ i, ac = make_epilogue f (i :: k) ∧ single i = true ∧ Expanded.usesSP i = false ∧
      ∀ (pge : Mach.genv) (j : Meminj) (ms : Mach.regset) (rs : Regset) (fb : Block),
        (∀ id, LCC.Genv.find_symbol ge id = LCC.Genv.find_symbol pge id) →
        (∀ b, Pos.lt b pge.genv_next → j b = some (b, 0)) → Related j ms (rs ∘ preg_of) →
        Mach.find_function_ptr pge ros ms = some fb →
        ∃ pc, Val.inject j (.Vptr fb POfs.zero) pc ∧ ∀ f m, Expanded.exec rel ge f i rs m =
          .Next (Asm.set rs .PC (Expanded.enter ge pc)) m := by
  cases ros with
  | inr id =>
    cases h
    refine ⟨_, rfl, rfl, rfl, fun pge j ms rs fb sym g regs find => ⟨_, callee regs g find, fun _ _ => ?_⟩⟩
    have : LCC.Genv.symbol_address pge id POfs.zero = LCC.Genv.symbol_address ge id 0 := by
      simp only [LCC.Genv.symbol_address, sym]
      rfl
    rw [this]
    rfl
  | inl r =>
    change Res.bind (ireg_of r) (fun a => .ok (make_epilogue f (.Pbr a sg :: k))) = .ok ac at h
    cases hr : ireg_of r <;> simp only [hr, Res.bind] at h <;> try contradiction
    cases h
    refine ⟨_, rfl, rfl, rfl, fun pge j ms rs fb sym g regs find => ⟨_, callee regs g find, fun _ _ => ?_⟩⟩
    rw [ireg_of_eq hr]
    rfl

end LCC.AArch64.Expand
