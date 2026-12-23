/- CompCert backend/Linearizeproof.v for ARM: LTL control-flow graphs are
   simulated by their Linear translation, for every order of the blocks that
   the check accepts. -/
import LCC.ARM.Linearize

namespace LCC.ARM.Linearize

open Smallstep

variable {oracle : Oracle} {cfg : Config} {ext : ExternalCall} {p : LTL.Program} {tp : Linear.Program}

theorem silent {ge : Linear.genv} {s s' : Linear.State} (h : Linear.Step cfg ext ge s [] s') :
    Linear.common_step cfg ext ge s E0 s' := ⟨[],h,rfl⟩

theorem starts_with_run {ge : Linear.genv} {s : Linear.Label} {k c : Linear.Code}
    {ts : List Linear.Stackframe} {tf : Linear.Function} {sp : Val} {ls : LTL.locset} {m : Mem}
    (nd : (labels tf.fn_code).Nodup) (sfx : k <:+ tf.fn_code) (h : starts_with s k = true)
    (hf : Linear.find_label s tf.fn_code = some c) :
    Plus (Linear.common_step cfg ext) ge (.State ts tf sp k ls m) E0 (.State ts tf sp c ls m) := by
  induction k with
  | nil => cases h
  | cons i k ih =>
    cases i <;> try cases h
    next l =>
    rw [starts_with] at h
    split at h
    · next e =>
      subst e
      cases (find_label_unique nd sfx).symm.trans hf
      exact plus_one _ (silent (.exec_Llabel _ _ _ _ _ _ _))
    · exact .left (silent (.exec_Llabel _ _ _ _ _ _ _))
        (plus_star _ (ih ((List.suffix_cons _ _).trans sfx) h)) rfl

theorem add_branch_run {ge : Linear.genv} {s : Linear.Label} {k c : Linear.Code}
    {ts : List Linear.Stackframe} {tf : Linear.Function} {sp : Val} {ls : LTL.locset} {m : Mem}
    (nd : (labels tf.fn_code).Nodup) (sfx : k <:+ tf.fn_code)
    (hf : Linear.find_label s tf.fn_code = some c) :
    Plus (Linear.common_step cfg ext) ge (.State ts tf sp (add_branch s k) ls m) E0
      (.State ts tf sp c ls m) := by
  unfold add_branch
  split
  · next h => exact starts_with_run nd sfx h hf
  · exact plus_one _ (silent (.exec_Lgoto _ _ _ _ _ _ _ _ hf))

inductive MatchFrame (oracle : Oracle) : LTL.Stackframe → Linear.Stackframe → Prop where
  | intro (f sp ls bb tf k) (tr : transf_function oracle f = .ok tf)
      (hr : ∀ pc ∈ LTL.successors_block bb, PMap.get pc (reachable f) = true)
      (sfx : k <:+ tf.fn_code) :
      MatchFrame oracle (.Stackframe f sp ls bb) (.Stackframe tf sp ls (linearize_block bb k))

/-- At a program point the Linear state reaches the corresponding label in
    one or more silent steps: it is about to branch there. -/
inductive Match (cfg : Config) (ext : ExternalCall) (te : Linear.genv) (oracle : Oracle) :
    LTL.State → Linear.State → Prop where
  | state (s ts f sp pc ls m tf q) (hs : ListForall2 (MatchFrame oracle) s ts)
      (tr : transf_function oracle f = .ok tf) (hr : PMap.get pc (reachable f) = true)
      (run : ∀ c, Linear.find_label pc tf.fn_code = some c →
        Plus (Linear.common_step cfg ext) te q E0 (.State ts tf sp c ls m)) :
      Match cfg ext te oracle (.State s f sp pc ls m) q
  | block (s ts f sp bb ls m tf k) (hs : ListForall2 (MatchFrame oracle) s ts)
      (tr : transf_function oracle f = .ok tf)
      (hr : ∀ pc ∈ LTL.successors_block bb, PMap.get pc (reachable f) = true)
      (sfx : k <:+ tf.fn_code) :
      Match cfg ext te oracle (.Block s f sp bb ls m) (.State ts tf sp (linearize_block bb k) ls m)
  | call (s ts f tf ls m) (hs : ListForall2 (MatchFrame oracle) s ts)
      (tr : transf_fundef oracle f = .ok tf) :
      Match cfg ext te oracle (.Callstate s f ls m) (.Callstate ts tf ls m)
  | ret (s ts ls m) (hs : ListForall2 (MatchFrame oracle) s ts) :
      Match cfg ext te oracle (.Returnstate s ls m) (.Returnstate ts ls m)

theorem parent_match {s : List LTL.Stackframe} {ts : List Linear.Stackframe}
    (h : ListForall2 (MatchFrame oracle) s ts) : Linear.parent_locset ts = LTL.parent_locset s := by
  cases h with
  | nil => rfl
  | cons h _ => cases h; rfl

theorem funsig_transf {f : LTL.Fundef} {tf : Linear.Fundef} (h : transf_fundef oracle f = .ok tf) :
    Linear.funsig tf = LTL.funsig f := by
  cases f with
  | External => cases h; rfl
  | Internal f =>
    simp only [transf_fundef,transf_partial_fundef] at h
    cases e : transf_function oracle f with
    | error => simp [e] at h
    | ok tf =>
      simp [e] at h
      subst h
      obtain ⟨_,_,rfl⟩ := transf_function_inv e
      rfl

theorem stacksize_transf {f : LTL.Function} {tf : Linear.Function} (h : transf_function oracle f = .ok tf) :
    tf.fn_stacksize = f.fn_stacksize := by
  obtain ⟨_,_,rfl⟩ := transf_function_inv h
  rfl

def measure : LTL.State → Nat
  | .Block .. => 1
  | _ => 0

theorem step_simulation (h : transf_program oracle p = .ok tp) {s s' : LTL.State} {t : Trace}
    {q : Linear.State} (st : LTL.Step cfg ext (Genv.globalenv p) s t s') (hm : Match cfg ext (Genv.globalenv tp) oracle s q) :
    (∃ q', Plus (Linear.common_step cfg ext) (Genv.globalenv tp) q (Adapter.trace t) q' ∧
      Match cfg ext (Genv.globalenv tp) oracle s' q') ∨
      (measure s' < measure s ∧ t = [] ∧ Match cfg ext (Genv.globalenv tp) oracle s' q) := by
  have env := transform_env h
  have one {t : Trace} {q q' : Linear.State} (st : Linear.Step cfg ext (Genv.globalenv tp) q t q') :
      Plus (Linear.common_step cfg ext) (Genv.globalenv tp) q (Adapter.trace t) q' :=
    plus_one _ ⟨t,st,rfl⟩
  have callee {ros : Sum Mreg Ident} {rs : LTL.locset} {fd : LTL.Fundef}
      (hf : LTL.find_function (Genv.globalenv p) ros rs = some fd) :
      ∃ tf, Linear.find_function (Genv.globalenv tp) ros rs = some tf ∧ transf_fundef oracle fd = .ok tf := by
    rw [Linear.find_function_eq]
    exact env.callee hf
  cases st with
  | start_block s f sp pc rs m bb hc =>
    cases hm with | state _ ts _ _ _ _ _ tf _ hs tr hr run =>
    obtain ⟨k,hk,sfx⟩ := find_label_function tr hc hr
    exact .inl ⟨_,run _ hk,.block _ _ _ _ _ _ _ _ _ hs tr (fun _ hs => reachable_successor hc hs hr) sfx⟩
  | Lop s f sp op args res bb rs m v ev =>
    cases hm with | block _ ts _ _ _ _ _ tf k hs tr hr sfx =>
    exact .inl ⟨_,one (.exec_Lop _ _ _ _ _ _ _ _ _ _ _ (by rw [env.symbols]; exact ev) rfl),
      .block _ _ _ _ _ _ _ _ _ hs tr hr sfx⟩
  | Lload s f sp chunk addr args dst bb rs m a v ha ld =>
    cases hm with | block _ ts _ _ _ _ _ tf k hs tr hr sfx =>
    exact .inl ⟨_,one (.exec_Lload _ _ _ _ _ _ _ _ _ _ _ _ _ ha ld rfl),.block _ _ _ _ _ _ _ _ _ hs tr hr sfx⟩
  | Lgetstack s f sp sl ofs ty dst bb rs m =>
    cases hm with | block _ ts _ _ _ _ _ tf k hs tr hr sfx =>
    exact .inl ⟨_,one (.exec_Lgetstack _ _ _ _ _ _ _ _ _ _ _ rfl),.block _ _ _ _ _ _ _ _ _ hs tr hr sfx⟩
  | Lsetstack s f sp src sl ofs ty bb rs m =>
    cases hm with | block _ ts _ _ _ _ _ tf k hs tr hr sfx =>
    exact .inl ⟨_,one (.exec_Lsetstack _ _ _ _ _ _ _ _ _ _ _ rfl),.block _ _ _ _ _ _ _ _ _ hs tr hr sfx⟩
  | Lstore s f sp chunk addr args src bb rs m a m' ha st =>
    cases hm with | block _ ts _ _ _ _ _ tf k hs tr hr sfx =>
    exact .inl ⟨_,one (.exec_Lstore _ _ _ _ _ _ _ _ _ _ _ _ _ ha st rfl),.block _ _ _ _ _ _ _ _ _ hs tr hr sfx⟩
  | Lcall s f sp ros bb rs m fd hf =>
    cases hm with | block _ ts _ _ _ _ _ tf k hs tr hr sfx =>
    obtain ⟨tfd,ht,e⟩ := callee hf
    exact .inl ⟨_,one (.exec_Lcall _ _ _ _ _ _ _ _ _ ht (funsig_transf e).symm),
      .call _ _ _ _ _ _ (.cons (.intro _ _ _ _ _ _ tr hr sfx) hs) e⟩
  | Ltailcall s f stk ros bb rs m fd m' hf free =>
    cases hm with | block _ ts _ _ _ _ _ tf k hs tr hr sfx =>
    obtain ⟨tfd,ht,e⟩ := callee hf
    exact .inl ⟨_,one (.exec_Ltailcall _ _ _ _ _ _ _ _ _ _ _ (by rw [parent_match hs]) ht
      (funsig_transf e).symm (by rw [stacksize_transf tr]; exact free)),.call _ _ _ _ _ _ hs e⟩
  | Lbuiltin s f sp ef args res bb rs m vargs t vres m' ha call =>
    cases hm with | block _ ts _ _ _ _ _ tf k hs tr hr sfx =>
    exact .inl ⟨_,one (.exec_Lbuiltin _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by rw [env.symbols]; exact ha)
      (by rw [env.senv]; exact call) rfl),.block _ _ _ _ _ _ _ _ _ hs tr hr sfx⟩
  | Lbranch s f sp pc bb rs m =>
    cases hm with | block _ ts _ _ _ _ _ tf k hs tr hr sfx =>
    exact .inr ⟨Nat.zero_lt_one,rfl,.state _ _ _ _ _ _ _ _ _ hs tr (hr pc (.head _))
      fun _ hf => add_branch_run (labels_nodup tr) sfx hf⟩
  | Lcond s f sp cond args pc₁ pc₂ bb rs m b ev =>
    cases hm with | block _ ts _ _ _ _ _ tf k hs tr hr sfx =>
    have nd := labels_nodup tr
    have stop {pc : LTL.Node} (hp : pc ∈ [pc₁,pc₂]) := Match.state (cfg := cfg) (ext := ext)
      (te := Genv.globalenv tp) s ts f sp pc (LTL.undef_regs (destroyed_by_cond cond) rs) m tf
      (.State ts tf sp (linearize_block (.Lcond cond args pc₁ pc₂ :: bb) k) rs m) hs tr (hr pc hp)
    refine .inr ⟨Nat.zero_lt_one,rfl,?_⟩
    cases b
    · refine stop (.tail _ (.head _)) fun c hf => ?_
      simp only [linearize_block]
      split
      · exact plus_one _ (silent (.exec_Lcond_true _ _ _ _ _ _ _ _ _ _ _
          (by rw [eval_negate_condition,ev]; rfl) (by cases cond <;> rfl) hf))
      · exact .left (silent (.exec_Lcond_false _ _ _ _ _ _ _ _ _ _ ev rfl))
          (plus_star _ (add_branch_run nd sfx hf)) rfl
    · refine stop (.head _) fun c hf => ?_
      simp only [linearize_block]
      split
      · exact .left (silent (.exec_Lcond_false _ _ _ _ _ _ _ _ _ _
          (by rw [eval_negate_condition,ev]; rfl) (by cases cond <;> rfl)))
          (plus_star _ (add_branch_run nd sfx hf)) rfl
      · exact plus_one _ (silent (.exec_Lcond_true _ _ _ _ _ _ _ _ _ _ _ ev rfl hf))
  | Ljumptable s f sp arg table bb rs m n pc ha hn =>
    cases hm with | block _ ts _ _ _ _ _ tf k hs tr hr sfx =>
    exact .inr ⟨Nat.zero_lt_one,rfl,.state _ _ _ _ _ _ _ _ _ hs tr (hr pc (List.mem_of_getElem? hn))
      fun _ hf => plus_one _ (silent (.exec_Ljumptable _ _ _ _ _ _ _ _ _ _ _ _ ha hn hf rfl))⟩
  | Lreturn s f stk bb rs m m' free =>
    cases hm with | block _ ts _ _ _ _ _ tf k hs tr hr sfx =>
    refine .inl ⟨_,one (.exec_Lreturn _ _ _ _ _ _ _ (by rw [stacksize_transf tr]; exact free)),?_⟩
    rw [parent_match hs]
    exact .ret _ _ _ _ hs
  | function_internal s f rs m m' stk al =>
    cases hm with | call _ ts _ tf _ _ hs tr =>
    simp only [transf_fundef,transf_partial_fundef] at tr
    cases e : transf_function oracle f with
    | error => simp [e] at tr
    | ok g =>
    simp [e] at tr
    subst tr
    obtain ⟨enum,_,hg⟩ := transf_function_inv e
    have code : g.fn_code = add_branch f.fn_entrypoint (linearize_body f enum) := by rw [hg]
    refine .inl ⟨_,one (.exec_function_internal _ _ _ _ _ m' stk (by rw [stacksize_transf e]; exact al) rfl),
      .state _ _ _ _ _ _ _ _ _ hs e (reachable_entry f) fun c hf => ?_⟩
    have run := add_branch_run (cfg := cfg) (ext := ext) (ge := Genv.globalenv tp) (ts := ts)
      (sp := .Vptr stk I32.zero) (ls := LTL.undef_regs destroyed_at_function_entry (LTL.call_regs rs))
      (m := m') (labels_nodup e) (by rw [code]; exact suffix_add_branch _ _) hf
    rwa [← code] at run
  | function_external s ef t v rs m m' call =>
    cases hm with | call _ ts _ tf _ _ hs tr =>
    cases tr
    exact .inl ⟨_,one (.exec_function_external _ _ _ _ _ _ _ _ _ rfl (by rw [env.senv]; exact call) rfl),
      .ret _ _ _ _ hs⟩
  | «return» s f sp rs₀ bb rs m =>
    cases hm with | ret _ ts _ _ hs =>
    cases hs with | cons h hs =>
    cases h with | intro _ _ _ _ tf k tr hr sfx =>
    exact .inl ⟨_,one (.exec_return _ _ _ _ _ _ _),.block _ _ _ _ _ _ _ _ _ hs tr hr sfx⟩

theorem transf_program_correct (h : transf_program oracle p = .ok tp) (cfg : Config)
    (ext : ExternalCall) :
    ForwardSimulation (LTL.semantics cfg ext p) (Linear.semantics cfg ext tp) := by
  have env := transform_env h
  refine forward_simulation_star (L₁ := LTL.semantics cfg ext p) (L₂ := Linear.semantics cfg ext tp)
    (transform_public h) (Match cfg ext (Genv.globalenv tp) oracle) ?_ ?_ measure ?_
  · intro s init
    cases init with | intro b f m hm hs hf sig =>
    obtain ⟨tf,ht,e⟩ := env.funcs _ _ hf
    exact ⟨_,.initial_state_intro _ _ _ ((transform_mem h cfg).trans hm)
      (by rw [env.symbols,(transform_inv h).1]; exact hs) ht ((funsig_transf e).trans sig),
      .call _ _ _ _ _ _ .nil e⟩
  · intro s q n h fin
    cases fin
    cases h with | ret _ _ _ _ hs =>
    cases hs
    exact .final_state_intro _ _ _ ‹_›
  · rintro s _ s' ⟨t,st,rfl⟩ q hm
    rcases step_simulation h st hm with r|⟨lt,rfl,hm'⟩
    · exact .inl r
    · exact .inr ⟨lt,rfl,hm'⟩

end LCC.ARM.Linearize
