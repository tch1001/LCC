/- A concrete meaning for the functions defined elsewhere, above LTL and in
   the backend: a call is one event, with the arguments and a result chosen
   by the environment. So the premises of the theorems on ARM programs can be
   satisfied. -/
import LCC.ARM.Upper.BridgeEvents

namespace LCC.ARM.Upper

variable [Conf]
set_option linter.unusedSectionVars false

open ARM.Events (returned)

inductive SyscallSem (name : String) (sg : Signature) (ge : Senv.T) :
    List Val → Mem → Trace → Val → Mem → Prop where
  | intro (vargs : List Val) (m : Mem) (evs : List Eventval) (ev : Eventval) (v : Val)
      (h : EventvalListMatch ge evs (proj_sig_args sg) vargs) (r : EventvalMatch ge ev (proj_sig_res sg) v) :
      SyscallSem name sg ge vargs m [.Event_syscall name evs ev] (returned sg.sig_res v) m

theorem returned_rettype {x : Xtype} {v : Val} (h : Val.has_type v (proj_xtype x)) :
    Val.has_rettype (returned x v) x := by
  cases x <;> cases v <;> first
    | exact h
    | trivial
    | exact (I32.sign_ext_idem _ _ (by decide)).symm
    | exact (I32.zero_ext_idem _ _).symm
    | (simp only [returned]; split <;> simp [Val.has_rettype])

theorem syscall_ok (name : String) (sg : Signature) : ExtcallProperties (SyscallSem name sg) sg where
  ec_well_typed := by
    rintro _ _ _ _ _ _ ⟨_, _, _, _, r⟩
    exact returned_rettype (eventval_match_type r)
  ec_symbols_preserved := by
    rintro _ _ _ _ _ _ _ e ⟨_, _, _, h, r⟩
    exact .intro _ _ _ _ _ (eventval_list_match_preserved e.2.1 e.1 h) (eventval_match_preserved e.2.1 e.1 r)
  ec_valid_block := by rintro _ _ _ _ _ _ _ ⟨⟩ h; exact h
  ec_max_perm := by rintro _ _ _ _ _ _ _ _ _ ⟨⟩ _ h; exact h
  ec_readonly := by rintro _ _ _ _ _ _ _ _ _ _ ⟨⟩ _ h _; exact h
  ec_mem_extends := by
    rintro _ _ _ _ _ _ m' vargs' ⟨_, _, _, h, r⟩ x l
    exact ⟨_, m', .intro _ _ _ _ _ (eventval_list_match_lessdef h l) r, .lessdef_refl _, x, Mem.unchanged_on_refl _ _⟩
  ec_mem_inject := by
    rintro _ _ _ _ _ _ _ f m' vargs' s ⟨_, _, _, h, r⟩ i l
    obtain ⟨v', r', iv⟩ := eventval_match_inject_2 s r
    refine ⟨f, _, m', .intro _ _ _ _ _ (eventval_list_match_inject s h l) r', ?_, i, Mem.unchanged_on_refl _ _,
      Mem.unchanged_on_refl _ _, inject_incr_refl f, ?_⟩
    · exact OpInject.up (ARM.Events.returned_inject (OpInject.down iv))
    · intro b₁ b₂ delta hnone hsome
      rw [hnone] at hsome
      contradiction
  ec_trace_length := by rintro _ _ _ _ _ _ ⟨⟩; simp
  ec_receptive := by
    rintro _ _ _ _ _ _ _ ⟨_, _, _, h, r⟩ g
    cases g with
    | match_traces_syscall _ _ _ _ _ ok e =>
    obtain ⟨v', r'⟩ := eventval_match_receptive r (eventval_match_valid r) ok e
    exact ⟨_, _, .intro _ _ _ _ _ h r'⟩
  ec_determ := by
    rintro _ _ _ _ _ _ _ _ _ ⟨_, _, _, h, r⟩ ⟨_, _, _, h', r'⟩
    cases eventval_list_match_determ_2 h h'
    refine ⟨.match_traces_syscall _ _ _ _ (eventval_match_valid r) (eventval_match_valid r')
      (eventval_match_same_type r r'), fun e => ?_⟩
    cases e
    exact ⟨congrArg _ (eventval_match_determ_1 r r'), rfl⟩

/-- All functions defined elsewhere are system calls, and inline assembly has
    no meaning. -/
def syscalls : ExternalCalls where
  external_functions_sem := SyscallSem
  external_functions_properties := syscall_ok
  inline_assembly_sem _ _ _ _ _ _ _ _ := False
  inline_assembly_properties _ _ :=
    { ec_well_typed := fun _ _ _ _ _ _ h => h.elim
      ec_symbols_preserved := fun _ _ _ _ _ _ _ _ h => h.elim
      ec_valid_block := fun _ _ _ _ _ _ _ h => h.elim
      ec_max_perm := fun _ _ _ _ _ _ _ _ _ h => h.elim
      ec_readonly := fun _ _ _ _ _ _ _ _ _ _ h => h.elim
      ec_mem_extends := fun _ _ _ _ _ _ _ _ h => h.elim
      ec_mem_inject := fun _ _ _ _ _ _ _ _ _ _ _ h => h.elim
      ec_trace_length := fun _ _ _ _ _ _ h => h.elim
      ec_receptive := fun _ _ _ _ _ _ _ h => h.elim
      ec_determ := fun _ _ _ _ _ _ _ _ _ h => h.elim }

theorem syscalls_agree : Bridge.Agree (calls := syscalls) ARM.Events.syscalls :=
  letI := syscalls
  { functions := by
      rintro name sg se se' vs m t v m' s g
      cases (g : SyscallSem name sg se vs m t v m') with
      | intro => next h r => exact .intro (s.shown_list h) (s.value r)
    assembly := fun _ h => h.elim }

end LCC.ARM.Upper
