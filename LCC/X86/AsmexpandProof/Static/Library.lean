/-
  Calls of external functions. The function sees neither the free part of the
  stack nor the return address of `main`, and the source has not seen this
  return address either.
-/
import LCC.X86.AsmexpandProof.Static.Entry

namespace LCC.AsmexpandProof.Static
open Asm Asmgen Asmgenproof Smallstep Ireg

attribute [local instance] origin

/-- `F` gives external functions the meaning that they have in the source. -/
structure Allowed [ExternalCalls] (F : Open.Meaning) : Prop where
  known : ∀ {name sg ge vs m t v m'}, ExternalCalls.external_functions_sem name sg ge vs m t v m' →
    F name sg vs m = some (v, t) ∧ m' = m ∧ Val.has_type_list vs (proj_sig_args sg) ∧ Open.number v = true
  /-- The result does not depend on bytes without which there is a result. -/
  same : ∀ {name sg vs m b lost v t v' t'}, F name sg vs (forget b lost m) = some (v, t) →
    F name sg vs m = some (v', t') → v' = v

variable {j : Meminj} {m tm : Mem}

/-- Bytes may be lost in the target if they are lost in the source too. -/
theorem forget_inject (h : Mem.inject j m tm) {b stk : Block} {lost lost' : Int → Bool}
    (both : ∀ b₁ d x, j b₁ = some (stk, d) → Mem.perm m b₁ x .Max .Nonempty → lost' (x + d) = true →
      b₁ = b ∧ lost x = true) : Mem.inject j (forget b lost m) (forget stk lost' tm) := by
  refine ⟨⟨h.mi_inj.mi_perm, h.mi_inj.mi_align, fun b₁ x b₂ d hj hp => ?_⟩, h.mi_freeblocks,
    h.mi_mappedblocks, h.mi_no_overlap, h.mi_representable, h.mi_perm_inv⟩
  have hp : Mem.perm m b₁ x .Cur .Readable := hp
  rw [forget_get, forget_get]
  split
  · exact .undef _
  · next keep =>
    rw [if_neg]
    · exact h.mi_inj.mi_memval b₁ x b₂ d hj hp
    · rintro ⟨rfl, l⟩
      exact keep (both b₁ d x hj (Mem.perm_cur_max _ _ _ _ (Mem.perm_implies _ _ _ _ _ _ hp (by constructor))) l)

variable {p : Mach.program} {xp : Asm.program} {stk : Block} {N q : Int} {s : List Mach.Stackframe}

/-- The frame of `main`, if it has been entered. -/
theorem Stack.outer (h : Stack p xp stk N j m tm s q) : (s = [] ∧ q = N) ∨
    ∃ fb f b ra c δ v, .Stackframe fb (.Vptr b POfs.zero) ra c ∈ s ∧
      Genv.find_funct_ptr (Genv.globalenv p) fb = some (.Internal f) ∧ Frame stk j m tm f b δ N v := by
  induction h with
  | nil => exact .inl ⟨rfl, rfl⟩
  | push _ fn _ frame _ _ ih =>
    refine .inr ?_
    rcases ih with ⟨rfl, rfl⟩ | ⟨fb, f, b, ra, c, δ, v, hm, hf, fr⟩
    · exact ⟨_, _, _, _, _, _, _, .head _, fn, frame⟩
    · exact ⟨fb, f, b, ra, c, δ, v, .tail _ hm, hf, fr⟩

/-- What the source of an external call may lose so that the target can lose
    everything that is hidden. -/
theorem hidden_source {bound : Block} (stack : Stack p xp stk stackSize j m tm s q)
    (shared : Shared bound stk stackSize j m tm) (free : ∀ x, 0 ≤ x → x < q → Spare j m tm stk x) :
    ∃ b lost, Mem.unchanged_on (fun b x => ¬Mach.return_slot (Genv.globalenv p) s b x) m (forget b lost m) ∧
      Mem.inject j (forget b lost m) (forget stk (Open.hidden (q - 8)) tm) := by
  have reach : ∀ b₁ d x, j b₁ = some (stk, d) → Mem.perm m b₁ x .Max .Nonempty → q ≤ x + d ∧ x + d < stackSize := by
    intro b₁ d x hj hp
    have r := shared.range _ _ _ (Mem.perm_inject hj shared.inj hp)
    refine ⟨Int.not_lt.mp fun lt => (free (x + d) r.1 lt).2 b₁ d hj ?_, r.2⟩
    rwa [Int.add_sub_cancel]
  have hide : ∀ {x}, Open.hidden (q - 8) x = true → x < q ∨ stackSize - 8 ≤ x := by
    intro x h
    have := of_decide_eq_true h
    omega
  rcases stack.outer with ⟨rfl, rfl⟩ | ⟨fb, f, b, ra, c, δ, v, hm, hf, fr⟩
  · refine ⟨stk, fun _ => false, ⟨Pos.le_refl _, fun _ _ _ _ _ _ => Iff.rfl, fun b x _ _ => ?_⟩,
      forget_inject shared.inj fun b₁ d x hj hp h => ?_⟩
    · rw [forget_get, if_neg (by simp)]
    · have := reach _ _ _ hj hp
      omega
  · obtain ⟨s8, al8, _, hra, _⟩ := frameOk_spec fr.layout
    have size := fr.size
    refine ⟨b, fun x => decide (f.fn_stacksize - 8 ≤ x ∧ x < f.fn_stacksize),
      ⟨Pos.le_refl _, fun _ _ _ _ _ _ => Iff.rfl, fun b' x hn _ => ?_⟩, forget_inject shared.inj fun b₁ d x hj hp h => ?_⟩
    · rw [forget_get, if_neg]
      rintro ⟨rfl, l⟩
      have l := of_decide_eq_true l
      exact hn ⟨fb, f, ra, c, hm, hf, by omega, by rw [pointer_size]; omega⟩
    · have r := reach _ _ _ hj hp
      have top : stackSize - 8 ≤ x + d := by
        have := hide h
        omega
      by_cases odd : f.fn_stacksize % 16 = 0
      · have own := fr.own (x + d - δ) (by omega) (by omega)
        by_cases e : b₁ = b
        · subst e
          cases fr.map.symm.trans hj
          exact ⟨rfl, decide_eq_true (by omega)⟩
        · rcases shared.inj.mi_no_overlap b₁ stk d b stk δ x (x + d - δ) e hj fr.map hp
            (Mem.perm_cur_max _ _ _ _ (Mem.perm_implies _ _ _ _ _ _ own (by constructor))) with h | h
          · exact absurd rfl h
          · omega
      · exact absurd (by rwa [Int.add_sub_cancel]) (((fr.gap odd).1 (x + d) top r.2).2 b₁ d hj)

theorem Shared.symbols {bound : Block} (h : Shared bound stk N j m tm) {F V : Type} {ge : Genv.T F V}
    (low : Pos.le ge.genv_next bound) : meminj_preserves_globals ge j := by
  have below : ∀ {b g}, Genv.find_def ge b = some g → Pos.lt b bound := by
    intro b g hg
    exact Pos.lt_le_trans (ge.genv_defs_range hg) low
  have var : ∀ {b gv}, Genv.find_var_info ge b = some gv → Pos.lt b bound := by
    intro b gv hv
    unfold Genv.find_var_info at hv
    split at hv
    · rename_i hd
      exact below hd
    · contradiction
  exact ⟨fun id b hs => h.globals b (Pos.lt_le_trans (ge.genv_symb_range hs) low),
    fun b gv hv => h.globals b (var hv), fun b₁ b₂ d gv hv hj => h.apart b₁ b₂ d hj (var hv)⟩

theorem number_inject {j' : Meminj} {v w : Val} (n : Open.number v = true) (h : Val.inject j v w) :
    Val.inject j' v w := by
  cases h with
  | inject_ptr => cases n
  | inject_int => exact .inject_int _
  | inject_long => exact .inject_long _
  | inject_float => exact .inject_float _
  | inject_single => exact .inject_single _
  | val_inject_undef => exact .val_inject_undef _

/-- Arguments on the stack are in the frame of the caller, below its return
    address. -/
theorem external_args {bound : Block} {ms : Mach.regset} {rs : regset} {sg : Signature} {ps : List Open.Place}
    {vs : List Val} (pass : Passed j ms rs) (stack : Stack p xp stk stackSize j m tm s q)
    (shared : Shared bound stk stackSize j m tm) (room : 8 ≤ q)
    (below : Mach.args_below (Genv.globalenv p) sg s) (pl : Open.places sg = some ps)
    (args : Mach.extcall_arguments ms m (Mach.parent_sp s) sg vs) :
    ∃ ws, ps.mapM (Open.Place.read rs tm stk (POfs.repr (q - 8))) = some ws ∧ Val.inject_list j vs ws := by
  unfold Open.places at pl
  unfold Mach.extcall_arguments at args
  have param : ∀ r, .One (.R r) ∈ loc_arguments sg → r ≠ .AX := by
    rintro r hr rfl
    have : _ ∨ _ := loc_arguments_elf64_charact (proj_sig_args sg) 0 0 0 _ hr ⟨0, rfl⟩
    revert this
    decide
  have mem : ∀ l, .One l ∈ loc_arguments sg → l ∈ regs_of_rpairs (loc_arguments sg) :=
    fun l h => in_regs_of_rpairs (p := .One l) (.head _) h
  have low : ∀ ofs ty, .S .Outgoing ofs ty ∈ regs_of_rpairs (loc_arguments sg) → 0 ≤ ofs :=
    fun ofs ty h => (loc_arguments_acceptable_2 sg _ h).1
  have slot : ∀ {ofs ty v}, .One (.S .Outgoing ofs ty) ∈ loc_arguments sg →
      Mach.load_stack m (Mach.parent_sp s) ty (POfs.repr (Stacklayout.fe_ofs_arg + 4 * ofs)) = some v →
      ∃ w, (Open.Place.stack (4 * ofs).toNat ty).read rs tm stk (POfs.repr (q - 8)) = some w ∧ Val.inject j v w := by
    intro ofs ty v hm load
    have pos := low _ _ (mem _ hm)
    cases stack with
    | nil => cases load
    | push before fn _ frame _ _ =>
      have fits := below _ ofs ty fn (mem _ hm)
      obtain ⟨_, _, _, hra, _⟩ := frameOk_spec frame.layout
      have size := frame.size
      obtain ⟨_, _, hi⟩ := before.bounds (by decide) (by decide)
      have lo := frame.low
      have big : stackSize ≤ POfs.max_unsigned := by decide
      have arg : Stacklayout.fe_ofs_arg = 0 := rfl
      have := size_chunk_pos (chunk_of_type ty)
      obtain ⟨w, load', hw⟩ := Mem.loadv_inject shared.inj load
        (Val.offset_ptr_inject _ _ _ _ (inject_base frame.map))
      refine ⟨w, ?_, hw⟩
      unfold Open.Place.read
      have nat : ((4 * ofs).toNat : Int) = 4 * ofs := Int.toNat_of_nonneg (by omega)
      dsimp only
      rw [nat, unsigned_small (by omega) (by omega), if_pos (by omega), repr_add, ← load']
      change _ = Mem.loadv _ tm (.Vptr stk (POfs.add (POfs.repr q) (POfs.repr (Stacklayout.fe_ofs_arg + 4 * ofs))))
      rw [repr_add]
      exact congrArg (fun o => Mem.loadv _ tm (.Vptr stk (POfs.repr o))) (by omega)
  clear mem low below
  generalize loc_arguments sg = locs at pl args param slot
  induction args generalizing ps with
  | nil =>
    cases pl
    exact ⟨[], rfl, .inject_list_nil⟩
  | @cons l v ls vs arg _ ih =>
    rw [List.mapM_cons] at pl
    obtain ⟨r, hr, pl⟩ := Option.bind_eq_some_iff.mp pl
    obtain ⟨ps, hps, pl⟩ := Option.bind_eq_some_iff.mp pl
    cases pl
    obtain ⟨ws, read, inj⟩ := ih hps (fun r hr => param r (.tail _ hr)) fun h => slot (.tail _ h)
    suffices ∃ w, r.read rs tm stk (POfs.repr (q - 8)) = some w ∧ Val.inject j v w by
      obtain ⟨w, hw, hi⟩ := this
      exact ⟨w :: ws, by simp only [List.mapM_cons, hw, read, Option.bind_eq_bind, Option.bind_some, Option.pure_def],
        .inject_list_cons hi inj⟩
    cases arg with
    | extcall_arg_one l v a =>
      cases a with
      | extcall_arg_reg r' =>
        have := pass r' (param r' (.head _))
        dsimp only at hr
        split at hr <;> try contradiction
        all_goals
          next e =>
          cases hr
          rw [e] at this
          exact ⟨_, rfl, this⟩
      | extcall_arg_stack ofs ty _ load =>
        dsimp only at hr
        split at hr <;> try contradiction
        cases hr
        exact slot (.head _) load
    | extcall_arg_twolong => cases hr

/-- The step of an external function, from its entry to the return address. -/
theorem external_step [ExternalCalls] {F : Open.Meaning} (allowed : Allowed F) {fb : Block} {name : String} {sg : Signature}
    {ps : List Open.Place} {rs : regset} {ms : Mach.regset} {m' : Mem} {vs : List Val} {t : Trace} {v : Val}
    (shared : Shared (Genv.globalenv p).genv_next stk stackSize j m tm)
    (stack : Stack p xp stk stackSize j m tm s q) (free : ∀ x, 0 ≤ x → x < q → Spare j m tm stk x)
    (room : 8 ≤ q) (held : Holds tm stk (q - 8) (Mach.parent_ra s))
    (sp : rs (.IR RSP) = .Vptr stk (POfs.repr (q - 8))) (pc : rs .PC = .Vptr fb POfs.zero)
    (fn : Genv.find_funct_ptr (Genv.globalenv xp) fb = some (.External (.EF_external name sg)))
    (pl : Open.places sg = some ps)
    (pass : Passed j ms rs)
    (vec : sg.sig_cc.cc_vararg.isSome = true → ∃ n : Fin 9, rs (.IR RAX) = .Vint (I32.repr n))
    (args : Mach.extcall_arguments ms m (Mach.parent_sp s) sg vs)
    (below : Mach.args_below (Genv.globalenv p) sg s)
    (call : external_call (.EF_external name sg) (Genv.to_senv (Genv.globalenv p)) vs m t v m')
    (blind : ∀ m₀, Mem.unchanged_on (fun b x => ¬Mach.return_slot (Genv.globalenv p) s b x) m m₀ →
      ∃ v₀ m₀', external_call (.EF_external name sg) (Genv.to_senv (Genv.globalenv p)) vs m₀ t v₀ m₀') :
    ∃ rs' tm', Open.Step F (Genv.globalenv xp) (.State rs tm) t (.State rs' tm') ∧ m' = m ∧
      rs' .PC = Mach.parent_ra s ∧ rs' (.IR RSP) = .Vptr stk (POfs.repr q) ∧
      Related j (Mach.set_pair (loc_result sg) v (Mach.undef_caller_save_regs ms)) (rs' ∘ preg_of) ∧
      Shared (Genv.globalenv p).genv_next stk stackSize j m tm' ∧ Kept stk q j j m m tm tm' ∧
      ∀ x, Spare j m tm stk x → Spare j m tm' stk x := by
  have big : stackSize ≤ POfs.max_unsigned := by decide
  obtain ⟨q16, _, qN⟩ := stack.bounds (by decide) (by decide)
  obtain ⟨ptr, _, tyra⟩ := stack.parent_ra shared.globals
  -- the call in the target
  obtain ⟨b, lost, same, inj⟩ := hidden_source stack shared free
  obtain ⟨v₀, m₀', call₀⟩ := blind _ same
  obtain ⟨ws, read, avs⟩ := external_args pass stack shared room below pl args
  obtain ⟨j', w, m₂, call₂, hw, _⟩ := (external_call_spec (.EF_external name sg)).ec_mem_inject _ _ _ _ _ _ _ _ _ _
    (meminj_preserves_globals_symbols_inject (shared.symbols (Pos.le_refl _))) call₀ inj avs
  obtain ⟨k, rfl, _, num⟩ := allowed.known (show ExternalCalls.external_functions_sem name sg _ vs m t v m' from call)
  obtain ⟨k₀, _, _, _⟩ := allowed.known (show ExternalCalls.external_functions_sem name sg _ vs _ t v₀ m₀' from call₀)
  obtain ⟨k₂, _, ty, num₂⟩ := allowed.known (show ExternalCalls.external_functions_sem name sg _ _ _ t w m₂ from call₂)
  cases allowed.same k₀ k
  have hw := number_inject (j' := j) num hw
  -- the return address
  have sp_val : POfs.unsigned (POfs.repr (q - 8)) = q - 8 := unsigned_small (by omega) (by omega)
  have load : Mem.loadv Mptr tm (.Vptr stk (POfs.repr (q - 8))) = some (Mach.parent_ra s) := by
    rw [loadv_at _ _ _ (by omega) (by rw [pointer_size]; omega)]
    exact held.load (by omega) (fun i h₁ h₂ => Mem.perm_implies _ _ _ _ _ _ (free i (by omega) (by omega)).1
      (by constructor)) tyra
  obtain ⟨sh, kept, keep⟩ := shared.forget (q := q - 8) fun x h₁ h₂ => free x h₁ (by omega)
  refine ⟨Pregmap.set .PC (Mach.parent_ra s) (Pregmap.set (.IR .RSP) (.Vptr stk (POfs.add (POfs.repr (q - 8)) (POfs.repr 8)))
    (Pregmap.set (Open.outcome sg) w (Asm.undef_caller_save_regs rs))), _, ?_, rfl, rfl, congrArg (Val.Vptr stk) (caller_at q), ?_, sh, kept.weaken (by omega), keep⟩
  · have run : Open.answer F name sg rs tm = some (Open.resumed (Open.outcome sg) w (Mach.parent_ra s) stk (POfs.repr (q - 8)) rs tm, t) := by
      unfold Open.answer
      rw [sp, pl]
      dsimp only [Option.bind_some]
      rw [read]
      dsimp only
      rw [if_pos ⟨⟨by omega, vec⟩, Open.typed_iff.mpr ty⟩, sp_val, k₂, load]
      dsimp only
      rw [if_pos num₂]
    have enter : Open.entered (Genv.globalenv xp) rs = some (name, sg) := Open.entered_iff.mpr ⟨fb, pc, fn⟩
    change Open.tick F _ _ = _
    unfold Open.tick
    dsimp only
    rw [enter]
    dsimp only
    rw [run]
    unfold Open.resumed
    rw [sp_val]
  · obtain ⟨loc, reg⟩ := Open.outcome_cases sg
    unfold loc_external_result at loc
    cases res : loc_result sg with
    | Twolong => rw [res] at loc; cases loc
    | One d =>
      rw [res] at loc
      have loc : preg_of d = Open.outcome sg := by injection loc
      refine pass.returned hw ?_ fun r hr ha hs => ?_
      · rw [loc]
        rcases reg with reg | reg <;> rw [reg] <;> rfl
      · rw [loc] at ha
        exact ((Pregmap.gso _ _ _ _ (data_diff hr rfl)).trans (Pregmap.gso _ _ _ _ hs)).trans (Pregmap.gso _ _ _ _ ha)

end LCC.AsmexpandProof.Static
