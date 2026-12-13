/-
  aarch64/Builtins1.v has an empty platform extension. Specialize the
  standard table's square root to AArch64 before instantiating the
  external-call contract of common/Events.v.
-/
import LCC.AArch64.Floats
import LCC.Common.Events

namespace LCC.AArch64

def builtin_function_sem (b : standard_builtin) :
    builtin_sem (standard_builtin_sig b).sig_res :=
  match b with
  | .BI_fsqrt => mkbuiltin_n1t .Tfloat .Xfloat FP64.sqrt
  | b => standard_builtin_sem b

/-- Builtins.v `builtin_function_sem_inject`. -/
theorem builtin_function_sem_inject (b : standard_builtin) (vargs : List Val)
    (vres : Val) (f : Meminj) (vargs' : List Val)
    (h : builtin_function_sem b vargs = some vres)
    (hinj : Val.inject_list f vargs vargs') :
    ∃ vres', builtin_function_sem b vargs' = some vres'
      ∧ Val.inject f vres vres' := by
  have hj := (builtin_function_sem b).bs_inject f vargs vargs' hinj
  have h' : (builtin_function_sem b).bs_sem vargs = some vres := h
  rw [h'] at hj
  cases hr : (builtin_function_sem b).bs_sem vargs' with
  | none =>
    rw [hr] at hj
    exact hj.elim
  | some vres' =>
    rw [hr] at hj
    exact ⟨vres', rfl, hj⟩

/-- Builtins.v `builtin_function_sem_lessdef`. -/
theorem builtin_function_sem_lessdef (b : standard_builtin) (vargs : List Val)
    (vres : Val) (vargs' : List Val)
    (h : builtin_function_sem b vargs = some vres)
    (hld : Val.lessdef_list vargs vargs') :
    ∃ vres', builtin_function_sem b vargs' = some vres'
      ∧ Val.lessdef vres vres' := by
  have hinj := (val_inject_list_lessdef vargs vargs').mp hld
  obtain ⟨vres', h1, h2⟩ :=
    builtin_function_sem_inject b vargs vres _ vargs' h hinj
  exact ⟨vres', h1, (val_inject_lessdef vres vres').mpr h2⟩

/-- `Events.known_builtin_sem`: known built-ins are pure partial functions on
    values; they emit no trace and do not access memory. -/
inductive KnownBuiltinSem (bf : standard_builtin) (_ge : Senv.T) :
    List Val → Mem → Trace → Val → Mem → Prop where
  | intro (vargs : List Val) (vres : Val) (m : Mem)
      (hsem : builtin_function_sem bf vargs = some vres) :
      KnownBuiltinSem bf _ge vargs m E0 vres m

/-- `Events.known_builtin_sem_inject`. -/
theorem known_builtin_sem_inject {bf : standard_builtin} {ge ge' : Senv.T}
    {vargs : List Val} {m₁ : Mem} {t : Trace} {vres : Val} {m₂ : Mem}
    {f : Meminj} {vargs' : List Val} {m' : Mem}
    (h : KnownBuiltinSem bf ge vargs m₁ t vres m₂)
    (hargs : Val.inject_list f vargs vargs') :
    ∃ vres', KnownBuiltinSem bf ge' vargs' m' t vres' m' ∧
      Val.inject f vres vres' := by
  cases h
  rename_i hsem
  obtain ⟨vres', hsem', hv⟩ :=
    builtin_function_sem_inject bf vargs vres f vargs' hsem hargs
  exact ⟨vres', .intro vargs' vres' m' hsem', hv⟩

/-- `Events.known_builtin_sem_lessdef`. -/
theorem known_builtin_sem_lessdef {bf : standard_builtin} {ge ge' : Senv.T}
    {vargs : List Val} {m₁ : Mem} {t : Trace} {vres : Val} {m₂ : Mem}
    {vargs' : List Val} {m' : Mem}
    (h : KnownBuiltinSem bf ge vargs m₁ t vres m₂)
    (hargs : Val.lessdef_list vargs vargs') :
    ∃ vres', KnownBuiltinSem bf ge' vargs' m' t vres' m' ∧
      Val.lessdef vres vres' := by
  cases h
  rename_i hsem
  obtain ⟨vres', hsem', hv⟩ :=
    builtin_function_sem_lessdef bf vargs vres vargs' hsem hargs
  exact ⟨vres', .intro vargs' vres' m' hsem', hv⟩

/-- `Events.known_builtin_ok`: every known built-in satisfies the complete
    external-call contract described by its signature. -/
theorem known_builtin_ok (bf : standard_builtin) :
    ExtcallProperties (KnownBuiltinSem bf) (standard_builtin_sig bf) := by
  refine {
    ec_well_typed := ?_
    ec_symbols_preserved := ?_
    ec_valid_block := ?_
    ec_max_perm := ?_
    ec_readonly := ?_
    ec_mem_extends := ?_
    ec_mem_inject := ?_
    ec_trace_length := ?_
    ec_receptive := ?_
    ec_determ := ?_ }
  · intro _ vargs _ _ _ _ h
    cases h
    rename_i hsem
    have hwt := (builtin_function_sem bf).bs_well_typed vargs
    change val_opt_has_rettype (builtin_function_sem bf vargs)
      (standard_builtin_sig bf).sig_res at hwt
    rw [hsem] at hwt
    exact hwt
  · intro _ _ vargs m _ vres _ _ h
    cases h
    rename_i hsem
    exact .intro vargs vres m hsem
  · intro _ _ _ _ _ _ _ h hv
    cases h
    exact hv
  · intro _ _ _ _ _ _ _ _ _ h _ hp
    cases h
    exact hp
  · intro _ _ _ _ _ _ _ _ _ _ h _ hl _
    cases h
    exact hl
  · intro ge vargs m _ vres _ m' vargs' h hext hargs
    cases h
    rename_i hsem
    obtain ⟨vres', hsem', hv⟩ :=
      builtin_function_sem_lessdef bf vargs vres vargs' hsem hargs
    exact ⟨vres', m', .intro vargs' vres' m' hsem', hv, hext,
      Mem.unchanged_on_refl _ _⟩
  · intro _ ge₂ vargs m _ vres _ f m' vargs' _ h hinj hargs
    cases h
    rename_i hsem
    obtain ⟨vres', hsem', hv⟩ :=
      builtin_function_sem_inject bf vargs vres f vargs' hsem hargs
    refine ⟨f, vres', m', .intro vargs' vres' m' hsem', hv, hinj,
      Mem.unchanged_on_refl _ _,
      Mem.unchanged_on_refl _ _, inject_incr_refl f, ?_⟩
    intro b₁ b₂ delta hnone hsome
    rw [hnone] at hsome
    contradiction
  · intro _ _ _ _ _ _ h
    cases h
    simp [E0]
  · intro _ _ _ _ _ _ _ h hm
    cases h
    rename_i hsem
    cases hm
    exact ⟨_, _, .intro _ _ _ hsem⟩
  · intro _ vargs _ _ vres₁ _ _ vres₂ _ h₁ h₂
    cases h₁
    rename_i hsem₁
    cases h₂
    rename_i hsem₂
    have hv : vres₁ = vres₂ := Option.some.inj (hsem₁.symm.trans hsem₂)
    subst vres₂
    exact ⟨.match_traces_E0, fun _ => ⟨rfl, rfl⟩⟩

def builtin_or_external_sem [calls : ExternalCalls]
    (name : String) (sg : Signature) : ExtcallSem :=
  match lookup_builtin standard_builtin_sig name sg standard_builtin_table with
  | some bf => KnownBuiltinSem bf
  | none => calls.external_functions_sem name sg

theorem builtin_or_external_sem_ok [calls : ExternalCalls]
    (name : String) (sg : Signature) :
    ExtcallProperties (builtin_or_external_sem name sg) sg := by
  unfold builtin_or_external_sem
  split
  case h_1 bf hlookup =>
    have hsig := lookup_builtin_sig standard_builtin_sig _ _ _ _ hlookup
    rw [← hsig]
    exact known_builtin_ok bf
  case h_2 => exact calls.external_functions_properties name sg

/-- `Events.external_call`: dispatch an `ExternalFunction` to its semantic
    relation. -/
def external_call [calls : ExternalCalls] : ExternalFunction → ExtcallSem
  | .EF_external name sg => calls.external_functions_sem name sg
  | .EF_builtin name sg => builtin_or_external_sem name sg
  | .EF_runtime name sg => builtin_or_external_sem name sg
  | .EF_vload chunk => VolatileLoadSem chunk
  | .EF_vstore chunk => VolatileStoreSem chunk
  | .EF_malloc => ExtcallMallocSem
  | .EF_free => ExtcallFreeSem
  | .EF_memcpy sz al => ExtcallMemcpySem sz al
  | .EF_annot _ text targs => ExtcallAnnotSem text targs
  | .EF_annot_val _ text targ => ExtcallAnnotValSem text targ
  | .EF_inline_asm text sg _ => calls.inline_assembly_sem text sg
  | .EF_debug _ _ _ => ExtcallDebugSem

/-- `Events.external_call_spec`. -/
theorem external_call_spec [calls : ExternalCalls] (ef : ExternalFunction) :
    ExtcallProperties (external_call ef) (ef_sig ef) := by
  cases ef with
  | EF_external name sg => exact calls.external_functions_properties name sg
  | EF_builtin name sg => exact builtin_or_external_sem_ok name sg
  | EF_runtime name sg => exact builtin_or_external_sem_ok name sg
  | EF_vload chunk => exact volatile_load_ok chunk
  | EF_vstore chunk => exact volatile_store_ok chunk
  | EF_malloc => exact extcall_malloc_ok
  | EF_free => exact extcall_free_ok
  | EF_memcpy sz al => exact extcall_memcpy_ok sz al
  | EF_annot _ text targs => exact extcall_annot_ok text targs
  | EF_annot_val _ text targ => exact extcall_annot_val_ok text targ
  | EF_inline_asm text sg _ => exact calls.inline_assembly_properties text sg
  | EF_debug _ _ targs => exact extcall_debug_ok targs

end LCC.AArch64
