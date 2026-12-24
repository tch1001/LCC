/- What a verified path to ARM assembly provides, for any source language.

   `Verified` collects the four facts needed about a translation into
   pre-expansion assembly: the forward simulation, receptiveness of the
   source, the symbols, and commutation with linking. Backward simulation,
   preservation of behaviors and separate compilation follow once and for
   all, and a new pass goes in front of the path with `Verified.pass`. -/
import LCC.ARM.LinearLink
import LCC.ARM.Transform

namespace LCC.ARM

open Smallstep
open LCC (Linker TransfLink link NList NListForall2 link_list link_list_match)

variable {cfg : Config} {ext : ExternalCall} {F G : Type}

/-- Compile the units one by one. -/
def compile_units {P Q : Type} (compile : P → Res Q) : NList P → Res (NList Q)
  | .nbase p => do return .nbase (← compile p)
  | .ncons p ps => do
    let tp ← compile p
    return .ncons tp (← compile_units compile ps)

theorem compile_units_match {P Q : Type} {compile : P → Res Q} {ps : NList P} {ts : NList Q}
    (ok : compile_units compile ps = .ok ts) :
    NListForall2 (fun p tp => compile p = .ok tp) ps ts := by
  induction ps generalizing ts with
  | nbase p =>
    simp only [compile_units,Res.bind_def,Res.pure_def] at ok
    cases h : compile p <;> simp only [h,Res.bind] at ok <;> try contradiction
    cases ok
    exact .nbase_forall2 h
  | ncons p ps ih =>
    simp only [compile_units,Res.bind_def,Res.pure_def] at ok
    cases h : compile p <;> simp only [h,Res.bind] at ok <;> try contradiction
    cases rest : compile_units compile ps <;> simp only [rest] at ok <;> try contradiction
    cases ok
    exact .ncons_forall2 h (ih rest)

structure Verified (cfg : Config) (ext : ExternalCall)
    (sem : Program (LCC.Fundef F) Unit → Semantics)
    (compile : Program (LCC.Fundef F) Unit → Res Asm.Program) : Prop where
  forward : ∀ {p tp}, compile p = .ok tp → ForwardSimulation (sem p) (Asm.semantics cfg ext tp)
  receptive : ∀ p, Backward.Receptive (Adapter.Match (Genv.globalenv p).toSenv) (sem p)
  senv : ∀ {p tp}, compile p = .ok tp →
    (Genv.globalenv tp).toSenv = (Genv.globalenv p).toSenv
  linking : TransfLink fun p tp => compile p = .ok tp

namespace Verified

variable {sem : Program (LCC.Fundef F) Unit → Semantics}
  {compile : Program (LCC.Fundef F) Unit → Res Asm.Program}
  {p : Program (LCC.Fundef F) Unit} {tp : Asm.Program}

theorem backward (V : Verified cfg ext sem compile) (E : ExternalOk ext) (h : compile p = .ok tp) :
    BackwardSimulation (sem p) (Asm.semantics cfg ext tp) := by
  have det := Asm.semantics_determinate (cfg := cfg) E tp
  rw [V.senv h] at det
  exact Backward.forward_to_backward_simulation _ _ (V.forward h) (V.receptive p) det

/-- Every behavior of the assembly program improves some behavior of the
    source program, which need be neither safe nor terminating. -/
theorem behavior_improves (V : Verified cfg ext sem compile) (E : ExternalOk ext)
    (h : compile p = .ok tp) {b : ProgramBehavior}
    (target : ProgramBehaves (Asm.semantics cfg ext tp) b) :
    ∃ b', ProgramBehaves (sem p) b' ∧ LCC.behavior_improves b' b :=
  backward_simulation_behavior_improves (V.backward E h) target

/-- For safe source programs the two sets of observable behaviors agree,
    including divergence and infinite reactive traces. -/
theorem same_behaviors (V : Verified cfg ext sem compile) (E : ExternalOk ext)
    (h : compile p = .ok tp) (safe : ∀ b, ProgramBehaves (sem p) b → not_wrong b)
    (b : ProgramBehavior) :
    ProgramBehaves (sem p) b ↔ ProgramBehaves (Asm.semantics cfg ext tp) b :=
  ⟨fun s => forward_simulation_same_safe_behavior (V.forward h) s (safe b s),
   backward_simulation_same_safe_behavior (V.backward E h) safe⟩

/-- A program with one terminating behavior is compiled to one with that
    behavior alone. -/
theorem only_behavior (V : Verified cfg ext sem compile) (E : ExternalOk ext)
    (h : compile p = .ok tp) {t : LCC.Trace} {n : Int32}
    (src : ∀ b, ProgramBehaves (sem p) b ↔ b = .Terminates t n) (b : ProgramBehavior) :
    ProgramBehaves (Asm.semantics cfg ext tp) b ↔ b = .Terminates t n := by
  refine (V.same_behaviors E h (fun b hb => ?_) b).symm.trans (src b)
  rw [(src b).mp hb]
  trivial

variable {ps : NList (Program (LCC.Fundef F) Unit)} {ts : NList Asm.Program}

/-- The target link succeeds and returns exactly the code obtained by
    compiling the linked source, for any nonempty list of units. -/
theorem compile_link (V : Verified cfg ext sem compile) (ok : compile_units compile ps = .ok ts)
    (linked : link_list ps = some p) : ∃ tp, link_list ts = some tp ∧ compile p = .ok tp :=
  have := V.linking
  link_list_match _ (compile_units_match ok) linked

theorem separate_correct (V : Verified cfg ext sem compile) (E : ExternalOk ext)
    (ok : compile_units compile ps = .ok ts) (linked : link_list ps = some p) :
    ∃ tp, link_list ts = some tp ∧ ForwardSimulation (sem p) (Asm.semantics cfg ext tp) ∧
      BackwardSimulation (sem p) (Asm.semantics cfg ext tp) := by
  obtain ⟨tp,lt,tr⟩ := V.compile_link ok linked
  exact ⟨tp,lt,V.forward tr,V.backward E tr⟩

variable {semG : Program (LCC.Fundef G) Unit → Semantics}

/-- Put a pass that works function by function in front of a path. -/
theorem pass (V : Verified cfg ext sem compile) {f : G → Res F}
    (sim : ∀ {p tp}, transform (transf_partial_fundef f) p = .ok tp →
      ForwardSimulation (semG p) (sem tp))
    (receptive : ∀ p, Backward.Receptive (Adapter.Match (Genv.globalenv p).toSenv) (semG p)) :
    Verified cfg ext semG fun p => transform (transf_partial_fundef f) p >>= compile where
  forward h := by
    obtain ⟨q,hq,h⟩ := Res.bind_inversion h
    exact compose_forward_simulations (sim hq) (V.forward h)
  receptive := receptive
  senv h := by
    obtain ⟨q,hq,h⟩ := Res.bind_inversion h
    exact (V.senv h).trans (transform_env hq).senv
  linking := by
    constructor
    intro p₁ p₂ tp₁ tp₂ p linked h₁ h₂
    obtain ⟨q₁,s₁,g₁⟩ := Res.bind_inversion h₁
    obtain ⟨q₂,s₂,g₂⟩ := Res.bind_inversion h₂
    obtain ⟨q,lm,s⟩ := (transform_link f).transf_link linked s₁ s₂
    obtain ⟨tp,lt,g⟩ := V.linking.transf_link lm g₁ g₂
    refine ⟨tp,lt,?_⟩
    simp only [Res.bind_def,Res.bind,s,g]

/-- The same for a pass that never fails. -/
theorem total (V : Verified cfg ext sem compile) {f : G → F}
    (sim : ∀ p, ForwardSimulation (semG p) (sem (p.map (LCC.transf_fundef f))))
    (receptive : ∀ p, Backward.Receptive (Adapter.Match (Genv.globalenv p).toSenv) (semG p)) :
    Verified cfg ext semG fun p => compile (p.map (LCC.transf_fundef f)) := by
  have tr (p : Program (LCC.Fundef G) Unit) :
      transform (transf_partial_fundef fun x => .ok (f x)) p = .ok (p.map (LCC.transf_fundef f)) := by
    rw [total_fundef]
    exact transform_total _ p
  have := V.pass (f := fun x => .ok (f x)) (semG := semG)
    (fun {p tp} h => by cases (tr p).symm.trans h; exact sim p) receptive
  simpa only [tr,Res.bind_def,Res.bind] using this

end Verified

/-- The path from Linear, through Stacking and Asmgen. -/
theorem LinearBackend.verified (cfg : Config) (E : ExternalOk ext) :
    Verified cfg ext (Linear.semantics cfg ext) (LinearBackend.compile cfg) :=
  ⟨LinearBackend.compile_forward E,Linear.semantics_receptive E,LinearBackend.compile_senv,
    LinearBackend.link_translation cfg⟩

end LCC.ARM
