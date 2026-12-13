/-
  Whole-program AArch64 semantics from aarch64/Asm.v.
  The determinacy argument follows the structure of LCC/X86/Asm.lean.
-/
import LCC.AArch64.AsmSemantics
import LCC.AArch64.Mach

namespace LCC.AArch64.Asm

def set_pair (p : Rpair Preg) (v : Val) (rs : Regset) : Regset :=
  match p with
  | .One r => set rs r v
  | .Twolong rhi rlo => set (set rs rhi (Val.hiword v)) rlo (Val.loword v)

def set_res : BuiltinRes Preg → Val → Regset → Regset
  | .BR r, v, rs => set rs r v
  | .BR_none, _, rs => rs
  | .BR_splitlong hi lo, v, rs =>
      set_res lo (Val.loword v) (set_res hi (Val.hiword v) rs)

/-- External calls read exactly the Mach arguments in the physical registers
    and SP, including the ABI-specific stack layout. -/
abbrev ExtcallArg (rs : Regset) (m : Mem) :=
  Mach.ExtcallArg (rs ∘ preg_of) m (rs .SP)

abbrev ExtcallArgPair (rs : Regset) (m : Mem) :=
  Mach.ExtcallArgPair (rs ∘ preg_of) m (rs .SP)

def extcall_arguments (abi : Archi.AbiKind) (rs : Regset) (m : Mem)
    (sg : Signature) (args : List Val) : Prop :=
  Mach.extcall_arguments abi (rs ∘ preg_of) m (rs .SP) sg args

def loc_external_result (sg : Signature) : Rpair Preg :=
  map_rpair preg_of (loc_result sg)

inductive State : Type where
  | State (rs : Regset) (m : Mem)

/-! ## Small-step and whole-program semantics -/

inductive Step [ExternalCalls] (abi : Archi.AbiKind) (rel : Relocation)
    (ge : Genv) : State → Trace → State → Prop where
  | exec_step_internal (b : Block) (ofs : Ptrofs) (f : Function)
      (i : Instruction) (rs : Regset) (m : Mem) (rs' : Regset) (m' : Mem)
      (hpc : rs .PC = .Vptr b ofs)
      (hfun : LCC.Genv.find_funct_ptr ge b = some (.Internal f))
      (hinstr : find_instr (POfs.unsigned ofs) f.fn_code = some i)
      (hexec : exec_instr rel ge f i rs m = .Next rs' m') :
      Step abi rel ge (.State rs m) E0 (.State rs' m')
  | exec_step_builtin (b : Block) (ofs : Ptrofs) (f : Function)
      (ef : ExternalFunction) (args : List (BuiltinArg Preg))
      (res : BuiltinRes Preg) (rs : Regset) (m : Mem) (vargs : List Val)
      (t : Trace) (vres : Val) (rs' : Regset) (m' : Mem)
      (hpc : rs .PC = .Vptr b ofs)
      (hfun : LCC.Genv.find_funct_ptr ge b = some (.Internal f))
      (hinstr : find_instr (POfs.unsigned ofs) f.fn_code =
        some (.Pbuiltin ef args res))
      (hargs : EvalBuiltinArgs (LCC.Genv.to_senv ge) rs (rs .SP)
        m args vargs)
      (hext : external_call ef (LCC.Genv.to_senv ge) vargs m t vres m')
      (hrs : rs' = nextinstr
        (set_res res vres
          (undef_regs (.IR .X16 :: .IR .X30 :: (destroyed_by_builtin ef).map preg_of) rs))) :
      Step abi rel ge (.State rs m) t (.State rs' m')
  | exec_step_external (b : Block) (ef : ExternalFunction)
      (args : List Val) (result : Val) (rs : Regset) (m : Mem)
      (t : Trace) (rs' : Regset) (m' : Mem)
      (hpc : rs .PC = .Vptr b POfs.zero)
      (hfun : LCC.Genv.find_funct_ptr ge b = some (.External ef))
      (hargs : extcall_arguments abi rs m (ef_sig ef) args)
      (hext : external_call ef (LCC.Genv.to_senv ge) args m t result m')
      (hrs : rs' = set
        (set_pair (loc_external_result (ef_sig ef)) result
          (undef_caller_save_regs rs)) .PC (rs (.IR .X30))) :
      Step abi rel ge (.State rs m) t (.State rs' m')

inductive InitialState (p : Program) : State → Prop where
  | initial_state_intro (m₀ : Mem)
      (hmem : LCC.Genv.init_mem p = some m₀) :
      InitialState p (.State (set
        (set
          (set (fun _ => .Vundef) .PC
            (LCC.Genv.symbol_address (LCC.Genv.globalenv p) p.prog_main POfs.zero))
          (.IR .X30) Vnullptr)
        .SP Vnullptr) m₀)

inductive FinalState : State → Int32 → Prop where
  | final_state_intro (rs : Regset) (m : Mem) (r : Int32)
      (hpc : rs .PC = Vnullptr)
      (hresult : rs (.IR .X0) = .Vint r) :
      FinalState (.State rs m) r

def semantics [ExternalCalls] (abi : Archi.AbiKind) (rel : Relocation)
    (p : Program) : Smallstep.Semantics :=
  Smallstep.Semantics.ofGenv (Step abi rel) (InitialState p) FinalState
    (LCC.Genv.globalenv p)

/-! ## Determinacy -/

private theorem extcall_arg_determ {rs : Regset} {m : Mem}
    {l : Loc} {v₁ v₂ : Val}
    (h₁ : ExtcallArg rs m l v₁) (h₂ : ExtcallArg rs m l v₂) : v₁ = v₂ := by
  cases h₁ <;> cases h₂ <;> simp_all

private theorem extcall_arg_pair_determ {rs : Regset} {m : Mem}
    {p : Rpair Loc} {v₁ v₂ : Val}
    (h₁ : ExtcallArgPair rs m p v₁)
    (h₂ : ExtcallArgPair rs m p v₂) : v₁ = v₂ := by
  cases h₁ <;> cases h₂
  · exact extcall_arg_determ ‹ExtcallArg rs m _ _› ‹ExtcallArg rs m _ _›
  · congr 1
    · exact extcall_arg_determ ‹ExtcallArg rs m _ _› ‹ExtcallArg rs m _ _›
    · exact extcall_arg_determ ‹ExtcallArg rs m _ _› ‹ExtcallArg rs m _ _›

private theorem extcall_arg_pairs_determ {rs : Regset} {m : Mem} :
    ∀ {ps args₁}, ListForall2 (ExtcallArgPair rs m) ps args₁ →
      ∀ {args₂}, ListForall2 (ExtcallArgPair rs m) ps args₂ → args₁ = args₂ := by
  intro ps args₁ h₁
  induction h₁ with
  | nil =>
      intro args₂ h₂
      cases h₂
      rfl
  | cons hp ht ih =>
      intro args₂ h₂
      cases h₂ with
      | cons hp₂ ht₂ =>
          have hv := extcall_arg_pair_determ hp hp₂
          subst hv
          rw [ih ht₂]

/-- `Asm.extcall_arguments_determ`. -/
theorem extcall_arguments_determ (abi : Archi.AbiKind) (rs : Regset) (m : Mem) (sg : Signature)
    (args₁ args₂ : List Val)
    (h₁ : extcall_arguments abi rs m sg args₁)
    (h₂ : extcall_arguments abi rs m sg args₂) : args₁ = args₂ := by
  exact extcall_arg_pairs_determ h₁ h₂

private theorem step_determ [ExternalCalls] (abi : Archi.AbiKind) (rel : Relocation)
    (ge : Genv)
    {s s₁ s₂ : State} {t₁ t₂ : Trace}
    (h₁ : Step abi rel ge s t₁ s₁) (h₂ : Step abi rel ge s t₂ s₂) :
    MatchTraces (LCC.Genv.to_senv ge) t₁ t₂ ∧ (t₁ = t₂ → s₁ = s₂) := by
  cases h₁ <;> cases h₂
  case exec_step_internal.exec_step_internal =>
    rename_i b₁ ofs₁ f₁ i₁ rs m rs₁ m₁ hpc₁ hfun₁ hinstr₁ hexec₁
      b₂ ofs₂ f₂ i₂ rs₂ m₂ hfun₂ hinstr₂ hpc₂ hexec₂
    have hp : b₁ = b₂ ∧ ofs₁ = ofs₂ := by
      simpa using hpc₁.symm.trans hpc₂
    rcases hp with ⟨rfl, rfl⟩
    have hf : f₁ = f₂ := by
      simpa using Option.some.inj (hfun₁.symm.trans hfun₂)
    subst f₂
    have hi : i₁ = i₂ := Option.some.inj (hinstr₁.symm.trans hinstr₂)
    subst i₂
    have ho : rs₁ = rs₂ ∧ m₁ = m₂ := by
      simpa using hexec₁.symm.trans hexec₂
    rcases ho with ⟨rfl, rfl⟩
    exact ⟨.match_traces_E0, fun _ => rfl⟩
  case exec_step_internal.exec_step_builtin =>
    rename_i b₁ ofs₁ f₁ i rs m rs₁ m₁ hpc₁ hfun₁ hinstr₁ hexec₁
      b₂ ofs₂ f₂ ef args res vargs vres rs₂ m₂ hfun₂ hinstr₂
      hpc₂ hrs₂ hargs₂ hext₂
    have hp : b₁ = b₂ ∧ ofs₁ = ofs₂ := by
      simpa using hpc₁.symm.trans hpc₂
    rcases hp with ⟨rfl, rfl⟩
    have hf : f₁ = f₂ := by
      simpa using Option.some.inj (hfun₁.symm.trans hfun₂)
    subst f₂
    have hi : i = .Pbuiltin ef args res :=
      Option.some.inj (hinstr₁.symm.trans hinstr₂)
    subst i
    change Outcome.Stuck = .Next rs₁ m₁ at hexec₁
    cases hexec₁
  case exec_step_internal.exec_step_external =>
    rename_i b₁ ofs f i rs m rs₁ m₁ hpc₁ hfun₁ hinstr hexec
      b₂ ef args result rs₂ m₂ hfun₂ hpc₂ hrs hargs hext
    have hp : b₁ = b₂ := by
      have : b₁ = b₂ ∧ ofs = POfs.zero := by
        simpa using hpc₁.symm.trans hpc₂
      exact this.1
    subst b₂
    have hbad := Option.some.inj (hfun₁.symm.trans hfun₂)
    cases hbad
  case exec_step_builtin.exec_step_internal =>
    rename_i b₁ ofs₁ f₁ ef args res rs m vargs vres rs₁ m₁ hpc₁ hfun₁
      hinstr₁ hargs₁ hrs₁ hext₁ b₂ ofs₂ f₂ i rs₂ m₂ hfun₂
      hinstr₂ hpc₂ hexec₂
    have hp : b₁ = b₂ ∧ ofs₁ = ofs₂ := by
      simpa using hpc₁.symm.trans hpc₂
    rcases hp with ⟨rfl, rfl⟩
    have hf : f₁ = f₂ := by
      simpa using Option.some.inj (hfun₁.symm.trans hfun₂)
    subst f₂
    have hi : i = .Pbuiltin ef args res :=
      Option.some.inj (hinstr₂.symm.trans hinstr₁)
    subst i
    change Outcome.Stuck = .Next rs₂ m₂ at hexec₂
    cases hexec₂
  case exec_step_builtin.exec_step_builtin =>
    rename_i b₁ ofs₁ f₁ ef₁ args₁ res₁ rs m vargs₁ vres₁ rs₁ m₁
      hpc₁ hfun₁ hinstr₁ hargs₁ hrs₁ hext₁ b₂ ofs₂ f₂ ef₂ args₂ res₂
      vargs₂ vres₂ rs₂ m₂ hfun₂ hinstr₂ hpc₂ hrs₂ hargs₂ hext₂
    have hp : b₁ = b₂ ∧ ofs₁ = ofs₂ := by
      simpa using hpc₁.symm.trans hpc₂
    rcases hp with ⟨rfl, rfl⟩
    have hf : f₁ = f₂ := by
      simpa using Option.some.inj (hfun₁.symm.trans hfun₂)
    subst f₂
    have hi : ef₁ = ef₂ ∧ args₁ = args₂ ∧ res₁ = res₂ := by
      simpa using Option.some.inj (hinstr₁.symm.trans hinstr₂)
    rcases hi with ⟨rfl, rfl, rfl⟩
    have hvargs : vargs₂ = vargs₁ := eval_builtin_args_determ hargs₁ hargs₂
    subst vargs₂
    obtain ⟨hmatch, hdet⟩ :=
      (external_call_spec ef₁).ec_determ (LCC.Genv.to_senv ge) vargs₁ m
        t₁ vres₁ m₁ t₂ vres₂ m₂ hext₁ hext₂
    refine ⟨hmatch, fun ht => ?_⟩
    obtain ⟨hv, hm⟩ := hdet ht
    subst vres₂
    subst m₂
    rw [hrs₁, hrs₂]
  case exec_step_builtin.exec_step_external =>
    rename_i b₁ ofs f ef₁ args₁ res rs m vargs vres rs₁ m₁ hpc₁ hfun₁
      hinstr hargs₁ hrs₁ hext₁ b₂ ef₂ args₂ result rs₂ m₂ hfun₂ hpc₂ hrs₂ hargs₂ hext₂
    have hp : b₁ = b₂ := by
      have : b₁ = b₂ ∧ ofs = POfs.zero := by
        simpa using hpc₁.symm.trans hpc₂
      exact this.1
    subst b₂
    have hbad := Option.some.inj (hfun₁.symm.trans hfun₂)
    cases hbad
  case exec_step_external.exec_step_internal =>
    rename_i b₁ ef args result rs m rs₁ m₁ hpc₁ hfun₁ hargs hrs hext
      b₂ ofs f i rs₂ m₂ hfun₂ hinstr hpc₂ hexec
    have hp : b₁ = b₂ := by
      have : b₁ = b₂ ∧ POfs.zero = ofs := by
        simpa using hpc₁.symm.trans hpc₂
      exact this.1
    subst b₂
    have hbad := Option.some.inj (hfun₁.symm.trans hfun₂)
    cases hbad
  case exec_step_external.exec_step_builtin =>
    rename_i b₁ ef₁ args₁ result rs m rs₁ m₁ hpc₁ hfun₁ hargs₁ hrs₁ hext₁
      b₂ ofs f ef₂ args₂ res vargs vres rs₂ m₂ hfun₂ hinstr hpc₂ hrs₂ hargs₂ hext₂
    have hp : b₁ = b₂ := by
      have : b₁ = b₂ ∧ POfs.zero = ofs := by
        simpa using hpc₁.symm.trans hpc₂
      exact this.1
    subst b₂
    have hbad := Option.some.inj (hfun₁.symm.trans hfun₂)
    cases hbad
  case exec_step_external.exec_step_external =>
    rename_i b₁ ef₁ args₁ result₁ rs m rs₁ m₁ hpc₁ hfun₁ hargs₁ hrs₁ hext₁
      b₂ ef₂ args₂ result₂ rs₂ m₂ hfun₂ hpc₂ hrs₂ hargs₂ hext₂
    have hb : b₁ = b₂ := by
      have : b₁ = b₂ ∧ POfs.zero = POfs.zero := by
        simpa using hpc₁.symm.trans hpc₂
      exact this.1
    subst b₂
    have hef : ef₁ = ef₂ := by
      simpa using Option.some.inj (hfun₁.symm.trans hfun₂)
    subst ef₂
    have hargsEq : args₁ = args₂ :=
      extcall_arguments_determ abi rs m (ef_sig ef₁) args₁ args₂ hargs₁ hargs₂
    subst args₂
    obtain ⟨hmatch, hdet⟩ :=
      (external_call_spec ef₁).ec_determ (LCC.Genv.to_senv ge) args₁ m
        t₁ result₁ m₁ t₂ result₂ m₂ hext₁ hext₂
    refine ⟨hmatch, fun ht => ?_⟩
    obtain ⟨hv, hm⟩ := hdet ht
    subst result₂
    subst m₂
    rw [hrs₁, hrs₂]

/-- `Asm.semantics_determinate`. -/
theorem semantics_determinate [ExternalCalls] (abi : Archi.AbiKind) (rel : Relocation)
    (p : Program) :
    Smallstep.Determinate (semantics abi rel p) := by
  constructor
  · intro s t₁ s₁ t₂ s₂ h₁ h₂
    exact step_determ abi rel (LCC.Genv.globalenv p) h₁ h₂
  · intro s t s' hstep
    cases hstep with
    | exec_step_internal => simp [E0]
    | exec_step_builtin _ _ _ ef _ _ _ m vargs t vres _ m' _ _ _ _ hext _ =>
        exact (external_call_spec ef).ec_trace_length _ vargs m t vres m' hext
    | exec_step_external _ ef args result _ m t _ m' _ _ _ hext _ =>
        exact (external_call_spec ef).ec_trace_length _ args m t result m' hext
  · intro s₁ s₂ h₁ h₂
    cases h₁ with
    | initial_state_intro m₁ hm₁ =>
        cases h₂ with
        | initial_state_intro m₂ hm₂ =>
            have hm : m₁ = m₂ := LCC.Genv.init_mem_determ p hm₁ hm₂
            subst m₂
            rfl
  · intro s r hfinal
    intro t s' hstep
    cases hfinal
    cases hstep <;> simp_all [Vnullptr, LCC.Archi.ptr64]
  · intro s r₁ r₂ h₁ h₂
    cases h₁
    cases h₂
    simp_all

def data_preg : Preg → Bool
  | .IR .X16 | .IR .X30 => false
  | .IR _ | .FR _ | .SP => true
  | .CR _ | .PC => false

theorem data_preg_of (r : Mreg) : data_preg (preg_of r) = true := by
  cases r <;> rfl

end LCC.AArch64.Asm
