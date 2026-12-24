/- Semantic preservation of ARM Stacking (backend/Stackingproof.v): every
   Linear program accepted by the pass simulates its Mach translation, with
   the return addresses that Asmgen assigns. -/
import LCC.ARM.StackingSim
import LCC.ARM.InjectionAlloc

namespace LCC.ARM.Stacking

open LCC.Separation hiding minjection alloc_parallel_rule free_parallel_rule contains hasvalue
open LCC.ARM.Separation
open LCC.Smallstep

attribute [local instance high] Mach.Host.toPassing

variable [Mach.Host] {cfg : Config} {ext : ExternalCall} {p : Linear.Program} {tp : Mach.Program}
  {ra : Mach.Function → Mach.Code → Ptrofs → Prop}

theorem step_simulation (RA : Returns ra) {ge : Linear.genv} {te : Mach.genv} (env : EnvMatch cfg ge te)
    (E : ExternalInjects ext) {s s' : Linear.State} {t : Trace} (st : Linear.Step cfg ext ge s t s')
    (wt : Lineartyping.wt_state cfg s) {q : Mach.State} (h : match_states cfg ge te s q) :
    Reaches cfg ext ra ge te t s' q := by
  cases st with
  | exec_Lgetstack s f sp sl ofs ty dst c rs m rs' hrs =>
    subst hrs
    cases h with | state _ _ _ _ _ _ _ _ _ _ _ _ _ h tail =>
    cases wt with | state _ _ _ _ _ _ _ _ wc _ =>
    simp only [Lineartyping.wt_code,List.all_cons,Bool.and_eq_true] at wc
    exact sim_getstack h tail wc.1
  | exec_Lsetstack s f sp src sl ofs ty c rs m rs' hrs =>
    subst hrs
    cases h with | state _ _ _ _ _ _ _ _ _ _ _ _ _ h tail =>
    cases wt with | state _ _ _ _ _ _ _ _ wc _ =>
    simp only [Lineartyping.wt_code,List.all_cons,Bool.and_eq_true] at wc
    exact sim_setstack h tail wc.1
  | exec_Lop s f sp op args res c rs m v rs' ev hrs =>
    subst hrs
    cases h with | state _ _ _ _ _ _ _ _ _ _ _ _ _ h tail =>
    exact sim_op env h tail ev
  | exec_Lload s f sp chunk addr args dst c rs m a v rs' ha ld hrs =>
    subst hrs
    cases h with | state _ _ _ _ _ _ _ _ _ _ _ _ _ h tail =>
    exact sim_load h tail ha ld
  | exec_Lstore s f sp chunk addr args src c rs m m' a rs' ha st hrs =>
    subst hrs
    cases h with | state _ _ _ _ _ _ _ _ _ _ _ _ _ h tail =>
    exact sim_store h tail ha st
  | exec_Lcall s f sp sig ros c rs m fd hf hsig =>
    subst hsig
    cases h with | state _ _ _ _ _ _ _ _ _ _ _ _ _ h tail =>
    exact sim_call RA env h tail hf
  | exec_Ltailcall s f stk sig ros c rs m rs' fd m' hrs hf hsig free =>
    subst hrs hsig
    cases h with | state _ _ _ _ _ _ _ _ _ _ _ _ _ h tail =>
    cases wt with | state _ _ _ _ _ _ _ _ wc _ =>
    simp only [Lineartyping.wt_code,List.all_cons,Bool.and_eq_true,Lineartyping.wt_instr,
      decide_eq_true_eq] at wc
    exact sim_tailcall env h wc.1 hf free
  | exec_Lbuiltin s f sp rs m ef args res c vargs t vres rs' m' ha call hrs =>
    subst hrs
    cases h with | state _ _ _ _ _ _ _ _ _ _ _ _ _ h tail =>
    cases wt with | state _ _ _ _ _ _ _ _ wc _ =>
    simp only [Lineartyping.wt_code,List.all_cons,Bool.and_eq_true] at wc
    exact sim_builtin env E h tail wc.1 ha call
  | exec_Llabel s f sp lbl c rs m =>
    cases h with | state _ _ _ _ _ _ _ _ _ _ _ _ _ h tail =>
    exact one_step (.exec_Mlabel _ _ _ _ _ _ _) (.state _ _ _ _ _ _ _ _ _ _ _ _ _ h (tail_of_tail tail))
  | exec_Lgoto s f sp lbl c rs m c' hf =>
    cases h with | state _ _ _ _ _ _ _ _ _ _ _ _ _ h tail =>
    exact sim_goto h hf
  | exec_Lcond_true s f sp cond args lbl c rs m rs' c' ev hrs hf =>
    subst hrs
    cases h with | state _ _ _ _ _ _ _ _ _ _ _ _ _ h tail =>
    exact sim_cond_true h ev hf
  | exec_Lcond_false s f sp cond args lbl c rs m rs' ev hrs =>
    subst hrs
    cases h with | state _ _ _ _ _ _ _ _ _ _ _ _ _ h tail =>
    exact sim_cond_false h tail ev
  | exec_Ljumptable s f sp arg table c rs m n lbl c' rs' ha hn hf hrs =>
    subst hrs
    cases h with | state _ _ _ _ _ _ _ _ _ _ _ _ _ h tail =>
    exact sim_jumptable h ha hn hf
  | exec_Lreturn s f stk c rs m m' free =>
    cases h with | state _ _ _ _ _ _ _ _ _ _ _ _ _ h tail =>
    exact sim_return h free
  | exec_function_internal s f rs m rs' m' stk al hrs =>
    subst hrs
    cases wt with | call _ _ _ _ _ _ wr cc args =>
    exact sim_function cc args wr al h
  | exec_function_external s ef args result rs₁ rs₂ m t m' ha call hrs =>
    subst hrs ha
    cases wt with | call _ _ _ _ _ _ _ _ args =>
    exact sim_external env E args call h
  | exec_return s f sp rs₀ c rs m =>
    cases wt with | ret _ _ _ _ _ cc out =>
    exact sim_resume cc out h

theorem boot_start {ge : Linear.genv} {j : Meminj} {m m' : Mem}
    (h : m' ⊨ minjection j m ** stack cfg j [] [] ** globals ge j) :
    Mach.Host.boot m' ⊨ minjection j m ** stack cfg j [] [] ** globals ge j := by
  obtain ⟨i,⟨t,⟨bound,le,g⟩,d⟩,d'⟩ := h
  unfold Mach.Host.boot
  split
  · refine ⟨Inject.alloc_right (lo := 0) (hi := 0) (show Inject j m m' from i) rfl,
      ⟨t,⟨bound,Pos.le_trans le ?_,g⟩,d⟩,d'⟩
    exact (Mem.alloc_unchanged_on (fun _ _ => True) (lo := 0) (hi := 0) (m := m') rfl).unchanged_on_nextblock
  · exact ⟨i,⟨t,⟨bound,le,g⟩,d⟩,d'⟩

theorem initial_states (h : transf_program cfg p = .ok tp) {s : Linear.State}
    (init : Linear.InitialState cfg p s) :
    ∃ q, Mach.InitialState cfg tp q ∧
      match_states cfg (Genv.globalenv p) (Genv.globalenv tp) s q := by
  have env := globalenv_preserved h
  cases init with | initial_state_intro b f m₀ hmem hsym hfun hsig =>
  obtain ⟨tf,find,tr⟩ := env.funcs b f hfun
  refine ⟨.Callstate [] b (Mach.Regmap.init .Vundef) (Mach.Host.boot m₀),.initial_state_intro b m₀ ?_ ?_,
    .call [] f _ m₀ [] b _ _ (Mem.flat_inj m₀.nextblock) tf (.nil _ ?_) tr find (fun _ => .undef _)
      (boot_start ⟨Genv.init_mem_inject hmem,⟨trivial,Genv.init_mem_globals hmem,fun _ _ x => x.elim⟩,
        fun _ _ _ x => x.elim False.elim False.elim⟩)⟩
  · rw [init_mem_preserved h]; exact hmem
  · rw [env.symbols,(transf_program_inv h).1]; exact hsym
  · rw [hsig]
    intro l hl
    rw [loc_arguments_main] at hl
    cases hl

theorem final_states {ge : Linear.genv} {te : Mach.genv} {s : Linear.State} {q : Mach.State} {n : Int32}
    (h : match_states cfg ge te s q) (fin : Linear.FinalState cfg s n) : Mach.FinalState cfg q n := by
  cases fin with | final_state_intro rs m n res =>
  cases h with | ret _ _ _ cs' rs' m' j sg stk agr mem =>
  cases stk with | nil =>
  have loc : loc_result cfg signature_main = .One .R0 := rfl
  have i := agr .R0
  rw [show rs (.R .R0) = .Vint n by simpa [loc,Locmap.getpair,map_rpair] using res] at i
  refine .final_state_intro _ _ .R0 _ loc ?_
  generalize rs' .R0 = x at i
  cases i; rfl

/-- Linear to Mach, for every configuration of the ARM back end, every
    kind of host and every assignment of return addresses. -/
theorem correct_for (RA : Returns ra) (h : transf_program cfg p = .ok tp) (typed : ExternalTyped ext)
    (E : ExternalInjects ext) :
    ForwardSimulation (Linear.semantics cfg ext p) (Mach.semantics_of cfg ext ra tp) := by
  have env := globalenv_preserved h
  have wp := wt_source h
  refine forward_simulation_plus (L₁ := Linear.semantics cfg ext p) (L₂ := Mach.semantics_of cfg ext ra tp)
    (public_preserved h)
    (fun s q => Lineartyping.wt_state cfg s ∧
      match_states cfg (Genv.globalenv p) (Genv.globalenv tp) s q) ?_ ?_ ?_
  · intro s init
    obtain ⟨q,hq,m⟩ := initial_states h init
    exact ⟨q,hq,Lineartyping.initial_state wp init,m⟩
  · exact fun _ _ _ m fin => final_states m.2 fin
  · rintro s _ s' ⟨t,st,rfl⟩ q ⟨wt,m⟩
    obtain ⟨q',run,m'⟩ := step_simulation RA env E st wt m
    exact ⟨q',run,Lineartyping.step_preserved typed wp st wt,m'⟩

end LCC.ARM.Stacking

namespace LCC.ARM.Stacking
open Separation Smallstep

variable {cfg : Config} {ext : ExternalCall} {p : Linear.Program} {tp : Mach.Program}

/-- With CompCert's Mach semantics and the return addresses of Asmgen. -/
theorem transf_program_correct (h : transf_program cfg p = .ok tp) (typed : ExternalTyped ext)
    (E : ExternalInjects ext) :
    ForwardSimulation (Linear.semantics cfg ext p) (Mach.semantics cfg ext tp) :=
  correct_for (ra := Asmgen.return_address_offset cfg) (Asmgen.return_address_exists cfg) h typed E

end LCC.ARM.Stacking
