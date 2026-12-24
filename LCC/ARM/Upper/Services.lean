/- `putchar` and `getchar` as requests to the kernel, above LTL: the meaning
   of `LCC/ARM/Services.lean` for the passes from CompCert C on. -/
import LCC.ARM.Services
import LCC.ARM.Upper.Syscalls

namespace LCC.ARM.Upper

variable [Conf]
set_option linter.unusedSectionVars false

inductive ServiceSem (s : ARM.Service) (ge : Senv.T) : List Val → Mem → Trace → Val → Mem → Prop where
  | intro (vargs : List Val) (m : Mem) (evs : List Eventval) (ev : Eventval) (v : Val)
      (h : s.shown vargs = some evs) (r : EventvalMatch ge ev .Tint v) :
      ServiceSem s ge vargs m [.Event_syscall s.name evs ev] (.Vint (s.value vargs (answerOf v))) m

theorem numbers_lessdef {vs vs' : List Val} (h : ∀ v ∈ vs, ∃ n, v = .Vint n) (l : Val.lessdef_list vs vs') : vs' = vs := by
  induction l with
  | lessdef_list_nil => rfl
  | @lessdef_list_cons a b al bl p _ ih =>
    obtain ⟨n, rfl⟩ := h a (List.mem_cons_self ..)
    cases p
    rw [ih fun v hv => h v (List.mem_cons_of_mem _ hv)]

theorem numbers_inject {f : Meminj} {vs vs' : List Val} (h : ∀ v ∈ vs, ∃ n, v = .Vint n) (l : Val.inject_list f vs vs') : vs' = vs := by
  induction l with
  | inject_list_nil => rfl
  | @inject_list_cons a b al bl p _ ih =>
    obtain ⟨n, rfl⟩ := h a (List.mem_cons_self ..)
    cases p
    rw [ih fun v hv => h v (List.mem_cons_of_mem _ hv)]

theorem answer_inject {ge : Senv.T} {ev : Eventval} {f : Meminj} {v v' : Val} (r : EventvalMatch ge ev .Tint v)
    (i : Val.inject f v v') : answerOf v' = answerOf v := by
  cases r <;> cases i <;> rfl

theorem service_ok (s : ARM.Service) : ExtcallProperties (ServiceSem s) s.sg where
  ec_well_typed := by
    rintro _ _ _ _ _ _ ⟨_, _, _, _, _⟩
    rw [s.result]
    trivial
  ec_symbols_preserved := by
    rintro _ _ _ _ _ _ _ e ⟨_, _, _, h, r⟩
    exact .intro _ _ _ _ _ h (eventval_match_preserved e.2.1 e.1 r)
  ec_valid_block := by rintro _ _ _ _ _ _ _ ⟨⟩ h; exact h
  ec_max_perm := by rintro _ _ _ _ _ _ _ _ _ ⟨⟩ _ h; exact h
  ec_readonly := by rintro _ _ _ _ _ _ _ _ _ _ ⟨⟩ _ h _; exact h
  ec_mem_extends := by
    rintro _ _ _ _ _ _ m' vargs' ⟨_, _, _, h, r⟩ x l
    cases numbers_lessdef (s.numbers h) l
    exact ⟨_, m', .intro _ _ _ _ _ h r, .lessdef_refl _, x, Mem.unchanged_on_refl _ _⟩
  ec_mem_inject := by
    rintro _ _ _ _ _ _ _ f m' vargs' sy ⟨_, _, _, h, r⟩ i l
    cases numbers_inject (s.numbers h) l
    obtain ⟨v', r', iv⟩ := eventval_match_inject_2 sy r
    refine ⟨f, _, m', .intro _ _ _ _ _ h r', ?_, i, Mem.unchanged_on_refl _ _, Mem.unchanged_on_refl _ _, inject_incr_refl f, ?_⟩
    · rw [answer_inject r iv]
      exact .inject_int _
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
    cases h.symm.trans h'
    refine ⟨.match_traces_syscall _ _ _ _ (eventval_match_valid r) (eventval_match_valid r')
      (eventval_match_same_type r r'), fun e => ?_⟩
    cases e
    exact ⟨by rw [eventval_match_determ_1 r r'], rfl⟩

/-- `putchar` and `getchar` are requests to the kernel. Every other function
    defined elsewhere is one event with any result, and inline assembly has
    no meaning. -/
def hosted : ExternalCalls where
  external_functions_sem name sg := match ARM.Service.find name sg with
    | some s => ServiceSem s
    | none => SyscallSem name sg
  external_functions_properties name sg := by
    cases h : ARM.Service.find name sg with
    | none => exact syscall_ok name sg
    | some s => rw [← (ARM.Service.find_some h).2]; exact service_ok s
  inline_assembly_sem := syscalls.inline_assembly_sem
  inline_assembly_properties := syscalls.inline_assembly_properties

theorem hosted_agree : Bridge.Agree (calls := hosted) ARM.Events.hosted :=
  letI := hosted
  { functions := by
      intro name sg se se' vs m t v m' s g
      change (match ARM.Service.find name sg with | some s => ServiceSem s | none => SyscallSem name sg) se vs m t v m' at g
      change (match ARM.Service.find name sg with | some s => s.sem | none => ARM.Events.syscall name sg) se' vs _ t v _
      cases h : ARM.Service.find name sg with
      | none =>
        rw [h] at g
        cases (g : SyscallSem name sg se vs m t v m') with
        | intro => next h r => exact .intro (s.shown_list h) (s.value r)
      | some sv =>
        rw [h] at g
        cases (g : ServiceSem sv se vs m t v m') with
        | intro => next h r => exact .intro h (s.value r)
    assembly := fun _ h => h.elim }

end LCC.ARM.Upper
