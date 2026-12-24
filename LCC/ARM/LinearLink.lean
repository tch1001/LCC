/- Separate compilation at the Linear and pre-expansion assembly boundaries.
   Linking here is CompCert's program linker, before object emission. -/
import LCC.ARM.LinearRun
import LCC.ARM.Linking

namespace LCC.ARM.LinearBackend

open LCC (Linker TransfLink link NList NListForall2 link_list link_list_match)

theorem stacking_transform (cfg : Config) (p : Linear.Program) :
    Stacking.transf_program cfg p = transform (Stacking.transf_fundef cfg) p := by
  have e : Stacking.transf_globdef cfg = transformDef (Stacking.transf_fundef cfg) := by
    funext ⟨i,g⟩
    cases g with
    | Gfun f => simp only [Stacking.transf_globdef,transformDef]; cases Stacking.transf_fundef cfg f <;> rfl
    | Gvar => rfl
  simp only [Stacking.transf_program,transform,e]

theorem asmgen_transform (cfg : Config) (p : Mach.Program) :
    Asmgen.transf_program cfg p = transform (Asmgen.transf_fundef cfg) p := by
  have e : Asmgen.transf_globdef cfg = transformDef (Asmgen.transf_fundef cfg) := by
    funext ⟨i,g⟩
    cases g with
    | Gfun f => simp only [Asmgen.transf_globdef,transformDef]; cases Asmgen.transf_fundef cfg f <;> rfl
    | Gvar => rfl
  simp only [Asmgen.transf_program,transform,e]

/-- One configuration is used across all translation units. -/
def translated (cfg : Config) (p : Linear.Program) (tp : Asm.Program) : Prop :=
  compile cfg p = .ok tp

instance link_translation (cfg : Config) : TransfLink (translated cfg) where
  transf_link := by
    intro p₁ p₂ tp₁ tp₂ p linked h₁ h₂
    obtain ⟨mp₁,s₁,g₁⟩ := compile_inv h₁
    obtain ⟨mp₂,s₂,g₂⟩ := compile_inv h₂
    rw [stacking_transform] at s₁ s₂
    rw [asmgen_transform] at g₁ g₂
    obtain ⟨mp,lm,s⟩ := (transform_link (Stacking.transf_function cfg)).transf_link linked s₁ s₂
    obtain ⟨tp,lt,g⟩ := (transform_link (Asmgen.transf_function cfg)).transf_link lm g₁ g₂
    refine ⟨tp,lt,?_⟩
    have s : Stacking.transf_program cfg p = .ok mp := (stacking_transform cfg p).trans s
    have g : Asmgen.transf_program cfg mp = .ok tp := (asmgen_transform cfg mp).trans g
    simp only [translated,compile,s,Res.bind_def,Res.bind,g]

/-- Run both passes independently on each unit. -/
def compile_units (cfg : Config) : NList Linear.Program → Res (NList Asm.Program)
  | .nbase p => do return .nbase (← compile cfg p)
  | .ncons p ps => do
    let tp ← compile cfg p
    return .ncons tp (← compile_units cfg ps)

variable {cfg : Config} {ext : ExternalCall} {ps : NList Linear.Program} {ts : NList Asm.Program}
  {p : Linear.Program}

theorem compile_units_match (ok : compile_units cfg ps = .ok ts) :
    NListForall2 (translated cfg) ps ts := by
  induction ps generalizing ts with
  | nbase p =>
    simp only [compile_units,Res.bind_def,Res.pure_def] at ok
    cases h : compile cfg p <;> simp only [h,Res.bind] at ok <;> try contradiction
    cases ok
    exact .nbase_forall2 h
  | ncons p ps ih =>
    simp only [compile_units,Res.bind_def,Res.pure_def] at ok
    cases h : compile cfg p <;> simp only [h,Res.bind] at ok <;> try contradiction
    cases rest : compile_units cfg ps <;> simp only [rest] at ok <;> try contradiction
    cases ok
    exact .ncons_forall2 h (ih rest)

/-- The target link succeeds and returns exactly the code obtained by
    compiling the linked source. This holds for any nonempty unit list. -/
theorem compile_link (ok : compile_units cfg ps = .ok ts) (linked : link_list ps = some p) :
    ∃ tp, link_list ts = some tp ∧ compile cfg p = .ok tp :=
  link_list_match (translated cfg) (compile_units_match ok) linked

theorem separate_correct (E : ExternalOk ext) (ok : compile_units cfg ps = .ok ts)
    (linked : link_list ps = some p) :
    ∃ tp, link_list ts = some tp ∧
      Smallstep.ForwardSimulation (Linear.semantics cfg ext p) (Asm.semantics cfg ext tp) ∧
      Smallstep.BackwardSimulation (Linear.semantics cfg ext p) (Asm.semantics cfg ext tp) := by
  obtain ⟨tp,lt,tr⟩ := compile_link ok linked
  exact ⟨tp,lt,compile_forward E tr,compile_backward E tr⟩

theorem separate_execution (E : ExternalOk ext) {fuel : Nat} {n : Int32}
    (ok : compile_units cfg ps = .ok ts) (linked : link_list ps = some p)
    (run : Linear.run cfg p fuel = some n) :
    ∃ tp, link_list ts = some tp ∧
      ∀ b, ProgramBehaves (Asm.semantics cfg ext tp) b ↔ b = .Terminates E0 n := by
  obtain ⟨tp,lt,tr⟩ := compile_link ok linked
  have checked : check cfg p fuel = some (tp,n) := by simp [check,tr,run]
  exact ⟨tp,lt,(check_correct E checked).2.2⟩

end LCC.ARM.LinearBackend
