/-
  Expansion correctness, from Mach to expanded assembly.

  `limited` is Mach with `N` bytes of stack: a step that needs more is not
  possible. Its programs are simulated by expanded code without further
  premises. Full Mach follows for programs whose executions fit.
-/
import LCC.AArch64.ExpandSimulation

namespace LCC.AArch64.Expand
open Asm Asmgen Smallstep

attribute [local instance] undefinedOrigin

variable [Caller]

section
variable [ExternalCalls] (abi : Archi.AbiKind) (syms : Symbols) (N : Int) (p : Mach.program)

/-- Mach whose return addresses are those of expanded code. -/
@[reducible] def mach : Semantics := Mach.semantics abi (returnSite syms abi) p

/-- Mach with at most `N` bytes of stack. -/
def limited : Semantics :=
  Semantics.ofGenv (fun ge s t s' => Mach.Step abi (returnSite syms abi) ge s t s' ∧ usage abi p s' ≤ N)
    (Mach.InitialState p) Mach.FinalState (LCC.Genv.globalenv p)

/-- Every reachable state of `p` uses at most `N` bytes of stack. -/
def Fits : Prop :=
  ∀ s₀ t s, (mach abi syms p).initial_state s₀ → (mach abi syms p).Star s₀ t s → usage abi p s ≤ N
end

variable [ExternalCalls] {abi : Archi.AbiKind} {syms : Symbols} {N : Int} {p : Mach.program}
    {tp xp : Asm.Program}

theorem limited_forward (fits : Fits abi syms N p) :
    ForwardSimulation (mach abi syms p) (limited abi syms N p) := by
  refine forward_simulation_step (fun _ => rfl)
    (fun s s' => s = s' ∧ ∃ s₀ t, (mach abi syms p).initial_state s₀ ∧ (mach abi syms p).Star s₀ t s)
    (fun s h => ⟨s, h, rfl, s, E0, h, .refl _⟩) (fun _ _ _ m h => m.1 ▸ h) ?_
  rintro s t s' h _ ⟨rfl, s₀, t₀, init, run⟩
  have run' : (mach abi syms p).Star s₀ (t₀ ** t) s' := star_right _ run h rfl
  exact ⟨s', ⟨h, fits _ _ _ init run'⟩, rfl, s₀, _, init, run'⟩

omit [ExternalCalls] in
theorem matches_initial (link : Linked syms abi p xp) {s : Mach.State} (init : Mach.InitialState p s) :
    ∃ rs m stk, Expanded.InitialState N xp (.State rs m) ∧ rs .SP = .Vptr stk (POfs.repr N) ∧ Matches syms abi p xp N stk s (.State rs m) := by
  cases init with
  | initial_state_intro fb m hm hs =>
    cases ha : Mem.alloc m 0 N with
    | mk tm stk =>
    obtain ⟨sh, free⟩ := Shared.initial ha (LCC.Genv.initmem_inject p hm)
    have next := LCC.Genv.init_mem_genv_next p hm
    refine ⟨_, _, stk, .intro m tm stk (link.initial m hm) ha, rfl, .entry (q := N)
      ⟨next ▸ sh, .nil, free⟩ (fun r => ?_) (fun c => .inl ?_) rfl
      ⟨.Vptr fb POfs.zero, ?_, ?_⟩ rfl⟩
    · exact .val_inject_undef _
    · simp [Asm.set]
    · have hb : Pos.lt fb m.nextblock := next ▸ (LCC.Genv.globalenv p).genv_symb_range hs
      exact .inject_ptr _ _ _ _ _ (sh.globals _ hb) (I64.add_zero _).symm
    · change LCC.Genv.symbol_address (LCC.Genv.globalenv xp) xp.prog_main POfs.zero = _
      rw [link.main, LCC.Genv.symbol_address, link.symbols, hs, Expanded.enter_function]

omit [ExternalCalls] in
theorem matches_final {s : Mach.State} {t : State} {r : Int32}
    (h : Matches syms abi p xp N stk s t) (final : Mach.FinalState s r) : Expanded.FinalState t r := by
  cases final with
  | final_state_intro ms m d r loc res =>
    cases h with
    | done world regs fl sp pc =>
      cases loc
      have h : ∀ (j : Meminj) v, Val.inject j (ms .R0) v → v = .Vint r := by
        rw [res]
        intro _ v h
        cases h
        rfl
      exact .intro _ _ _ pc (h _ _ (regs .R0))

theorem expand_limited (rel : Relocation) (link : Linked syms abi p xp)
    (cover : ∀ fb f tf, LCC.Genv.find_funct_ptr (LCC.Genv.globalenv p) fb = some (.Internal f) →
      transf_function syms f = .ok tf → ∀ i ∈ tf.fn_code, covered i = true)
    (al : N % 16 = 0) (pos : 0 ≤ N) (small : N ≤ POfs.max_unsigned) :
    ForwardSimulation (limited abi syms (N - Expanded.libraryStack) p) (Expanded.semantics abi rel N xp) :=
  forward_simulation_star (fun id => link.senv.2.1 id) (fun s t => ∃ stk, Matches syms abi p xp N stk s t)
    (fun _ h => let ⟨_, _, stk, init, _, m⟩ := matches_initial link h; ⟨_, init, stk, m⟩) (fun _ _ _ ⟨_, m⟩ h => matches_final m h) waits
    fun _ _ _ h _ ⟨stk, m⟩ => (step_run rel link cover al pos small h.1 m h.2).imp
      (fun ⟨t, run, m⟩ => ⟨t, run, stk, m⟩) (fun ⟨less, e, m⟩ => ⟨less, e, stk, m⟩)

/-! ## Determinacy -/

theorem mach_receptive : Receptive (mach abi syms p) := Mach.semantics_receptive abi _ p

omit [Caller] [ExternalCalls] in
private theorem extcall_arg_determ {rs : Mach.regset} {m : Mem} {sp : Val} {l : Loc} {v v' : Val}
    (h : Mach.ExtcallArg rs m sp l v) (h' : Mach.ExtcallArg rs m sp l v') : v = v' := by
  cases h with
  | extcall_arg_reg => cases h'; rfl
  | extcall_arg_stack _ _ _ l => cases h' with | extcall_arg_stack _ _ _ l' => exact Option.some.inj (l.symm.trans l')

omit [Caller] [ExternalCalls] in
private theorem extcall_args_determ {rs : Mach.regset} {m : Mem} {sp : Val} {l : List (Rpair Loc)} {vs vs' : List Val}
    (h : ListForall2 (Mach.ExtcallArgPair rs m sp) l vs) (h' : ListForall2 (Mach.ExtcallArgPair rs m sp) l vs') : vs = vs' := by
  induction h generalizing vs' with
  | nil => cases h'; rfl
  | cons a _ ih =>
    cases h' with
    | cons a' rest =>
      rw [ih rest]
      cases a with
      | extcall_arg_one _ _ a => cases a' with | extcall_arg_one _ _ a' => rw [extcall_arg_determ a a']
      | extcall_arg_twolong _ _ _ _ a b =>
        cases a' with | extcall_arg_twolong _ _ _ _ a' b' => rw [extcall_arg_determ a a', extcall_arg_determ b b']

theorem mach_step_determ {rao : Mach.Function → Mach.code → Ptrofs → Prop} (one : ∀ f c r r', rao f c r → rao f c r' → r = r')
    {ge : Mach.genv} {s s₁ s₂ : Mach.State} {t₁ t₂ : Trace} (h₁ : Mach.Step abi rao ge s t₁ s₁) (h₂ : Mach.Step abi rao ge s t₂ s₂) :
    MatchTraces (LCC.Genv.to_senv ge) t₁ t₂ ∧ (t₁ = t₂ → s₁ = s₂) := by
  cases h₁ with
  | exec_Mbuiltin _ _ _ _ _ ef _ _ _ _ _ _ _ _ ha hc hr =>
    cases h₂ with
    | exec_Mbuiltin _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha' hc' hr' =>
      cases eval_builtin_args_determ ha ha'
      obtain ⟨tm, eq⟩ := (external_call_spec ef).ec_determ _ _ _ _ _ _ _ _ _ hc hc'
      refine ⟨tm, fun ht => ?_⟩
      obtain ⟨rfl, rfl⟩ := eq ht
      rw [hr, hr']
  | exec_function_external _ _ _ _ _ _ ef _ _ _ fn ha hc hr =>
    cases h₂ with
    | exec_function_internal _ _ _ _ _ _ _ _ _ _ fn' => cases fn.symm.trans fn'
    | exec_function_external _ _ _ _ _ _ _ _ _ _ fn' ha' hc' hr' =>
      cases fn.symm.trans fn'
      cases extcall_args_determ ha ha'
      obtain ⟨tm, eq⟩ := (external_call_spec ef).ec_determ _ _ _ _ _ _ _ _ _ hc hc'
      refine ⟨tm, fun ht => ?_⟩
      obtain ⟨rfl, rfl⟩ := eq ht
      rw [hr, hr']
  | exec_Mcall _ _ _ _ _ _ _ _ _ _ _ _ _ ra =>
    cases h₂ with
    | exec_Mcall _ _ _ _ _ _ _ _ _ _ _ _ _ ra' =>
      simp_all only [Option.some.injEq, Fundef.Internal.injEq]
      cases one _ _ _ _ ra ra'
      exact ⟨.match_traces_E0, fun _ => rfl⟩
  | exec_Mjumptable _ _ _ _ _ _ _ _ _ _ _ _ _ n l fn c r =>
    cases h₂ with
    | exec_Mjumptable _ _ _ _ _ _ _ _ _ _ _ _ _ n' l' fn' c' r' =>
      cases n.symm.trans n'
      cases l.symm.trans l'
      cases fn.symm.trans fn'
      cases c.symm.trans c'
      exact ⟨.match_traces_E0, fun _ => by rw [r, r']⟩
  | _ =>
    cases h₂ <;> simp_all only [Option.some.injEq, Fundef.Internal.injEq, reduceCtorEq, Bool.true_eq_false, Bool.false_eq_true,
      Prod.mk.injEq] <;> exact ⟨.match_traces_E0, fun _ => by trivial⟩

/-- The answer of the environment has no effect on the stack. -/
theorem usage_same {rao : Mach.Function → Mach.code → Ptrofs → Prop} (one : ∀ f c r r', rao f c r → rao f c r' → r = r')
    {ge : Mach.genv} {s s₁ s₂ : Mach.State} {t₁ t₂ : Trace} (h₁ : Mach.Step abi rao ge s t₁ s₁) (h₂ : Mach.Step abi rao ge s t₂ s₂) :
    usage abi p s₁ = usage abi p s₂ := by
  obtain ⟨m, same⟩ := mach_step_determ one h₁ h₂
  cases h₁ with
  | exec_Mbuiltin => cases h₂; rfl
  | exec_function_external _ _ _ _ _ _ _ _ _ _ fn =>
    cases h₂ with
    | exec_function_internal _ _ _ _ _ _ _ _ _ _ fn' => cases fn.symm.trans fn'
    | exec_function_external => rfl
  | _ => cases m; rw [same rfl]

theorem limited_receptive : Receptive (limited abi syms N p) where
  sr_receptive s t₁ s₁ t₂ h m :=
    let ⟨s₂, h'⟩ := mach_receptive.sr_receptive s t₁ s₁ t₂ h.1 m
    ⟨s₂, h', usage_same (p := p) (fun _ _ _ _ h h' => h.trans h'.symm) h.1 h' ▸ h.2⟩
  sr_traces s t s' h := mach_receptive.sr_traces s t s' h.1

theorem mach_determinate : Determinate (mach abi syms p) where
  sd_determ _ _ _ _ _ h₁ h₂ := mach_step_determ (fun _ _ _ _ h h' => h.trans h'.symm) h₁ h₂
  sd_traces := mach_receptive.sr_traces
  sd_initial_determ s₁ s₂ h₁ h₂ := by
    cases h₁ with
    | initial_state_intro fb m hm hs =>
      cases h₂ with
      | initial_state_intro fb' m' hm' hs' =>
        cases hm.symm.trans hm'
        cases hs.symm.trans hs'
        rfl
  sd_final_nostep s r final t s' h := by cases final; cases h
  sd_final_determ s r r' h h' := by
    cases h with
    | final_state_intro _ _ _ _ l v =>
      cases h' with
      | final_state_intro _ _ _ _ l' v' =>
        cases l.symm.trans l'
        exact Val.Vint.inj (v.symm.trans v')

end LCC.AArch64.Expand
