/- Verified ARM lowering from LTL to assembly before the expansion of
   pseudo-instructions: Tunneling, Linearize, CleanupLabels, Stacking and
   Asmgen. CompCert's Debugvar pass, which only runs with -g, is absent. -/
import LCC.ARM.Tunneling
import LCC.ARM.LinearizeProof
import LCC.ARM.Linearizeaux
import LCC.ARM.CleanupLabels
import LCC.ARM.LtlExec
import LCC.ARM.Verified

namespace LCC.ARM

open Smallstep

variable {cfg : Config} {ext : ExternalCall}

theorem LTL.semantics_receptive (E : ExternalOk ext) (p : LTL.Program) :
    Backward.Receptive (Adapter.Match (Genv.globalenv p).toSenv) (LTL.semantics cfg ext p) := by
  constructor
  · rintro s _ s₁ t₂ ⟨tr,hs,rfl⟩ matched
    obtain ⟨tr₂,rfl,hm⟩ := matched.elim
    have silent (he : tr = []) : ∃ s₂, (LTL.semantics cfg ext p).Step s (Adapter.trace tr₂) s₂ := by
      subst tr
      cases hm
      exact ⟨_,_,hs,rfl⟩
    cases hs with
    | Lbuiltin s f sp ef args res bb rs m vargs t vres m' ha call =>
      obtain ⟨v,m₂,h⟩ := E.receptive call hm
      exact ⟨_,_,.Lbuiltin _ _ _ _ _ _ _ _ _ _ _ v m₂ ha h,rfl⟩
    | function_external s ef t v rs m m' call =>
      obtain ⟨v,m₂,h⟩ := E.receptive call hm
      exact ⟨_,_,.function_external _ _ _ v _ _ m₂ h,rfl⟩
    | _ => exact silent rfl
  · rintro s _ s' ⟨tr,hs,rfl⟩
    simp only [Adapter.trace,List.length_map]
    cases hs with
    | Lbuiltin _ _ _ _ _ _ _ _ _ _ _ _ _ _ call => exact E.single call
    | function_external _ _ _ _ _ _ _ call => exact E.single call
    | _ => exact Nat.zero_le _

namespace LtlBackend

/-- `oracle` orders the blocks. It is not trusted: Linearize checks that
    every reachable block occurs, and once. -/
def compileWith (oracle : Linearize.Oracle) (cfg : Config) (p : LTL.Program) : Res Asm.Program := do
  let lp ← Linearize.transf_program oracle (Tunneling.transf_program p)
  LinearBackend.compile cfg (CleanupLabels.transf_program lp)

/-- The order of blocks is that of CompCert. -/
def compile : Config → LTL.Program → Res Asm.Program := compileWith Linearizeaux.enumerate_aux

theorem verifiedWith (oracle : Linearize.Oracle) (cfg : Config) (E : ExternalOk ext) :
    Verified cfg ext (LTL.semantics cfg ext) (compileWith oracle cfg) :=
  (((LinearBackend.verified cfg E).total (CleanupLabels.transf_program_correct cfg ext)
    (Linear.semantics_receptive E)).pass (fun h => Linearize.transf_program_correct h cfg ext)
    (LTL.semantics_receptive E)).total (Tunneling.transf_program_correct cfg ext)
    (LTL.semantics_receptive E)

theorem verified (cfg : Config) (E : ExternalOk ext) :
    Verified cfg ext (LTL.semantics cfg ext) (compile cfg) := verifiedWith _ cfg E

variable {p : LTL.Program} {tp : Asm.Program}

theorem compile_forward (E : ExternalOk ext) (h : compile cfg p = .ok tp) :
    ForwardSimulation (LTL.semantics cfg ext p) (Asm.semantics cfg ext tp) := (verified cfg E).forward h

theorem compile_backward (E : ExternalOk ext) (h : compile cfg p = .ok tp) :
    BackwardSimulation (LTL.semantics cfg ext p) (Asm.semantics cfg ext tp) := (verified cfg E).backward E h

theorem same_behaviors (E : ExternalOk ext) (h : compile cfg p = .ok tp)
    (safe : ∀ b, ProgramBehaves (LTL.semantics cfg ext p) b → not_wrong b) (b : ProgramBehavior) :
    ProgramBehaves (LTL.semantics cfg ext p) b ↔ ProgramBehaves (Asm.semantics cfg ext tp) b :=
  (verified cfg E).same_behaviors E h safe b

open LCC (NList link_list) in
/-- Units compiled one by one link to the compiled linked program. -/
theorem separate_correct (E : ExternalOk ext) {ps : NList LTL.Program} {ts : NList Asm.Program}
    (ok : compile_units (compile cfg) ps = .ok ts) (linked : link_list ps = some p) :
    ∃ tp, link_list ts = some tp ∧
      ForwardSimulation (LTL.semantics cfg ext p) (Asm.semantics cfg ext tp) ∧
      BackwardSimulation (LTL.semantics cfg ext p) (Asm.semantics cfg ext tp) :=
  (verified cfg E).separate_correct E ok linked

/-- Compile the program and run the source, independently. -/
def check (cfg : Config) (p : LTL.Program) (fuel : Nat) : Option (Asm.Program × Int32) :=
  match compile cfg p, LTL.run cfg p fuel with
  | .ok tp, some n => some (tp,n)
  | _, _ => none

theorem check_correct (E : ExternalOk ext) {fuel : Nat} {n : Int32}
    (ok : check cfg p fuel = some (tp,n)) :
    compile cfg p = .ok tp ∧
    (∀ b, ProgramBehaves (LTL.semantics cfg ext p) b ↔ b = .Terminates E0 n) ∧
    (∀ b, ProgramBehaves (Asm.semantics cfg ext tp) b ↔ b = .Terminates E0 n) := by
  unfold check at ok
  split at ok <;> try contradiction
  next tr source =>
  cases ok
  have src := LTL.run_correct source ext
  exact ⟨tr,src,(verified cfg E).only_behavior E tr src⟩

end LtlBackend
end LCC.ARM
