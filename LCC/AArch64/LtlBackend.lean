/- Verified AArch64 lowering from LTL to unexpanded assembly: Tunneling,
   Linearize, CleanupLabels and optionally Debugvar in front of Stacking and
   Asmgen, as in the second half of Compiler.transf_rtl_program. -/
import LCC.AArch64.LinearLink
import LCC.AArch64.Tunnelingproof
import LCC.AArch64.Linearizeproof
import LCC.AArch64.CleanupLabelsproof
import LCC.AArch64.Debugvarproof
import LCC.Driver.Compopts
import LCC.Target.VerifiedPass

namespace LCC.AArch64
open Smallstep Target

variable [abi : ABI]

theorem LTL.semantics_receptive [ExternalCalls] (p : LTL.program) :
    Receptive (LTL.semantics p) := by
  constructor
  · intro s t₁ s₁ t₂ hs hm
    have silent (he : t₁ = E0) : ∃ s₂, (LTL.semantics p).Step s t₂ s₂ := by
      subst t₁
      cases hm
      exact ⟨_, hs⟩
    cases hs with
    | exec_Lbuiltin s f sp ef args res bb rs m vargs t vres rs' m' hargs hext hrs =>
      obtain ⟨v, m₂, h⟩ := external_call_receptive ef _ _ _ _ _ _ _ hext hm
      exact ⟨_, .exec_Lbuiltin _ _ _ _ _ _ _ _ _ _ _ _ _ _ hargs h rfl⟩
    | exec_function_external s ef t args result rs m rs' m' hargs hext hrs =>
      obtain ⟨v, m₂, h⟩ := external_call_receptive ef _ _ _ _ _ _ _ hext hm
      exact ⟨_, .exec_function_external _ _ _ _ _ _ _ _ _ hargs h rfl⟩
    | _ => exact silent rfl
  · intro s t s' hs
    cases hs with
    | exec_Lbuiltin s f sp ef args res bb rs m vargs t vres rs' m' hargs hext hrs =>
      exact external_call_trace_length ef _ _ _ _ _ _ hext
    | exec_function_external s ef t args result rs m rs' m' hargs hext hrs =>
      exact external_call_trace_length ef _ _ _ _ _ _ hext
    | _ => exact Nat.zero_le _

namespace LinearBackend

/-- Stacking and Asmgen as one pass. -/
theorem verified [ExternalCalls] (syms : Asmgen.Symbols) (rel : Asm.Relocation) :
    VerifiedPass Linear.semantics (Asm.semantics abi.kind rel) (Graph (compile abi.kind syms)) where
  linked := link_translation abi.kind syms
  forward h := compile_forward rel h

end LinearBackend

namespace LtlBackend

/-- LTL to Linear. The numbering order of the basic blocks comes from an
    oracle whose answer Linearize checks. -/
def lower [CompilerOptions] [Linearize.EnumerationOracle] (p : LTL.program) :
    Res Linear.program :=
  (Linearize.transf_program (Tunneling.tunnel_program p)).bind fun p =>
    passIf (debug ()) Debugvar.transf_program (CleanupLabels.transf_program p)

/-- LTL to unexpanded assembly. The ABI is that of the instance. -/
def compile [CompilerOptions] [Linearize.EnumerationOracle] (syms : Asmgen.Symbols)
    (p : LTL.program) : Res Asm.Program :=
  (lower p).bind (LinearBackend.compile abi.kind syms)

variable [ExternalCalls]

theorem tunneling : VerifiedPass LTL.semantics LTL.semantics
    (Graph fun p => .ok (Tunneling.tunnel_program p)) :=
  .total Tunneling.tunnel_fundef (link := TransfTotalLink Tunneling.tunnel_function)
    fun p tp h => Tunnelingproof.transf_program_correct p tp h

theorem linearize [Linearize.EnumerationOracle] :
    VerifiedPass LTL.semantics Linear.semantics (Graph Linearize.transf_program) :=
  .partial Linearize.transf_fundef (link := TransfPartialLink Linearize.transf_function)
    fun p tp h => Linearizeproof.transf_program_correct p tp h

theorem cleanup_labels : VerifiedPass Linear.semantics Linear.semantics
    (Graph fun p => .ok (CleanupLabels.transf_program p)) :=
  .total CleanupLabels.transf_fundef (link := TransfTotalLink CleanupLabels.transf_function)
    CleanupLabelsproof.transf_program_correct

theorem debugvar : VerifiedPass Linear.semantics Linear.semantics
    (Graph Debugvar.transf_program) :=
  .partial Debugvar.transf_fundef (link := TransfPartialLink Debugvar.transf_function)
    Debugvarproof.transf_program_correct

theorem lower_verified [CompilerOptions] [Linearize.EnumerationOracle] :
    VerifiedPass LTL.semantics Linear.semantics (Graph lower) :=
  tunneling.bind (linearize.bind (cleanup_labels.bind (.optional _ debugvar)))

theorem verified [CompilerOptions] [Linearize.EnumerationOracle] (syms : Asmgen.Symbols)
    (rel : Asm.Relocation) :
    VerifiedPass LTL.semantics (Asm.semantics abi.kind rel) (Graph (compile syms)) :=
  lower_verified.bind (LinearBackend.verified syms rel)

variable [CompilerOptions] [Linearize.EnumerationOracle] {syms : Asmgen.Symbols}
    {p : LTL.program} {tp : Asm.Program} (rel : Asm.Relocation)

theorem compile_forward (h : compile syms p = .ok tp) :
    ForwardSimulation (LTL.semantics p) (Asm.semantics abi.kind rel tp) :=
  (verified syms rel).forward h

theorem compile_backward (h : compile syms p = .ok tp) :
    BackwardSimulation (LTL.semantics p) (Asm.semantics abi.kind rel tp) :=
  (verified syms rel).backward h (LTL.semantics_receptive p)
    (Asm.semantics_determinate abi.kind rel tp)

/-- Units compiled one by one link to the compilation of the linked source,
    which has the simulations above. -/
theorem separate_correct {ps : NList LTL.program} {ts : NList Asm.Program}
    (ok : compileUnits (compile syms) ps = .ok ts) (linked : link_list ps = some p) :
    ∃ tp, link_list ts = some tp ∧ compile syms p = .ok tp ∧
      ForwardSimulation (LTL.semantics p) (Asm.semantics abi.kind rel tp) ∧
      BackwardSimulation (LTL.semantics p) (Asm.semantics abi.kind rel tp) := by
  obtain ⟨tp, lt, h⟩ := (verified syms rel).link_units (compileUnits_match ok) linked
  exact ⟨tp, lt, h, compile_forward rel h, compile_backward rel h⟩

end LtlBackend
end LCC.AArch64
