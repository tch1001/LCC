/- Verified AArch64 lowering from Linear through Stacking and Asmgen.
   The target semantics is unexpanded assembly. -/
import LCC.AArch64.Stackingproof
import LCC.AArch64.AsmReturn
import LCC.AArch64.AsmSimulation
import LCC.Common.Behaviors

namespace LCC.AArch64
open Smallstep

theorem Linear.semantics_receptive [abi : ABI] [ExternalCalls] (p : Linear.program) :
    Receptive (Linear.semantics p) := by
  constructor
  · intro s t₁ s₁ t₂ hs hm
    have silent (he : t₁ = E0) : ∃ s₂, (Linear.semantics p).Step s t₂ s₂ := by
      subst t₁
      cases hm
      exact ⟨_, hs⟩
    cases hs with
    | exec_Lbuiltin s f sp rs m ef args res c vargs t vres rs' m' hargs hext hrs =>
      obtain ⟨v, m₂, h⟩ := (external_call_spec ef).ec_receptive _ _ _ _ _ _ _ hext hm
      exact ⟨_, Linear.Step.exec_Lbuiltin _ _ _ _ _ _ _ _ _ _ _ v _ m₂ hargs h rfl⟩
    | exec_function_external s ef args result rs₁ rs₂ m t m' hargs hext hrs =>
      obtain ⟨v, m₂, h⟩ := (external_call_spec ef).ec_receptive _ _ _ _ _ _ _ hext hm
      exact ⟨_, Linear.Step.exec_function_external _ _ _ v _ _ _ _ m₂ hargs h rfl⟩
    | _ => exact silent rfl
  · intro s t s' hs
    cases hs with
    | exec_Lbuiltin _ _ _ _ _ ef _ _ _ _ _ _ _ _ _ hext _ =>
      exact (external_call_spec ef).ec_trace_length _ _ _ _ _ _ hext
    | exec_function_external _ ef _ _ _ _ _ _ _ _ hext _ =>
      exact (external_call_spec ef).ec_trace_length _ _ _ _ _ _ hext
    | _ => exact Nat.zero_le _

namespace LinearBackend

/-- The same ABI determines the Linear typing check, the argument-area
    size, and argument passing in all three semantics. -/
def compile (a : Archi.AbiKind) (syms : Asmgen.Symbols) (p : Linear.program) :
    Res Asm.Program := do
  let mp ← Stacking.transf_program (abi := ⟨a⟩) p
  Asmgen.transf_program syms mp

variable {a : Archi.AbiKind} {syms : Asmgen.Symbols}
    {p : Linear.program} {tp : Asm.Program}

theorem compile_inv (translated : compile a syms p = .ok tp) :
    ∃ mp, Stacking.transf_program (abi := ⟨a⟩) p = .ok mp ∧
      Asmgen.transf_program syms mp = .ok tp := by
  simp only [compile, Res.bind_def] at translated
  cases hs : Stacking.transf_program (abi := ⟨a⟩) p <;>
    simp only [hs, Res.bind] at translated
  · exact ⟨_, rfl, translated⟩
  · contradiction

variable [ExternalCalls]

/-- Instantiating Stacking's return address parameter requires no
    additional check or oracle. -/
theorem stacking_correct (syms : Asmgen.Symbols) {mp : Mach.program}
    (stacked : Stacking.transf_program (abi := ⟨a⟩) p = .ok mp) :
    ForwardSimulation (Linear.semantics (abi := ⟨a⟩) p)
      (Mach.semantics a (Asmgen.return_address_offset syms) mp) := by
  letI : ABI := ⟨a⟩
  exact Stackingproof.transf_program_correct p mp (Stackingproof.transf_program_match stacked)
    (Asmgen.return_address_offset syms) (fun _ _ _ _ h => Asmgen.return_address_exists syms h)

theorem compile_forward (rel : Asm.Relocation) (translated : compile a syms p = .ok tp) :
    ForwardSimulation (Linear.semantics (abi := ⟨a⟩) p) (Asm.semantics a rel tp) := by
  obtain ⟨mp, stacked, generated⟩ := compile_inv translated
  exact compose_forward_simulations (stacking_correct syms stacked)
    (Asmgen.transf_program_correct a rel generated)

theorem compile_backward (rel : Asm.Relocation) (translated : compile a syms p = .ok tp) :
    BackwardSimulation (Linear.semantics (abi := ⟨a⟩) p) (Asm.semantics a rel tp) :=
  forward_to_backward_simulation _ _ (compile_forward rel translated)
    (Linear.semantics_receptive (abi := ⟨a⟩) p) (Asm.semantics_determinate a rel tp)

/-- Every target behavior improves some source behavior, with no
    assumption that the Linear program is safe or terminating. -/
theorem behavior_improves (rel : Asm.Relocation) (translated : compile a syms p = .ok tp)
    {b : ProgramBehavior} (target : ProgramBehaves (Asm.semantics a rel tp) b) :
    ∃ b', ProgramBehaves (Linear.semantics (abi := ⟨a⟩) p) b' ∧ LCC.behavior_improves b' b :=
  backward_simulation_behavior_improves (compile_backward rel translated) target

/-- For safe source programs the two sets of observable behaviors agree.
    This also covers divergence and infinite reactive traces. -/
theorem same_behaviors (rel : Asm.Relocation) (translated : compile a syms p = .ok tp)
    (safe : ∀ b, ProgramBehaves (Linear.semantics (abi := ⟨a⟩) p) b → not_wrong b)
    (b : ProgramBehavior) :
    ProgramBehaves (Linear.semantics (abi := ⟨a⟩) p) b ↔
      ProgramBehaves (Asm.semantics a rel tp) b :=
  ⟨fun h => forward_simulation_same_safe_behavior (compile_forward rel translated) h (safe b h),
   backward_simulation_same_safe_behavior (compile_backward rel translated) safe⟩

end LinearBackend
end LCC.AArch64
