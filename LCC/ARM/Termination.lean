/- Finite trace and exit-code preservation for full ARM Mach translation. -/
import LCC.ARM.CoreSimulation
import LCC.ARM.ExternalProof

namespace LCC.ARM

inductive Asm.Steps (cfg : Config) (ge : Genv Asm.Fundef) (ext : ExternalCall) :
    Asm.State → Trace → Asm.State → Prop where
  | refl (s) : Steps cfg ge ext s [] s
  | cons {s m t x y} (step : Asm.Step cfg ge ext s x m) (rest : Steps cfg ge ext m y t) :
      Steps cfg ge ext s (x ++ y) t

variable {cfg : Config} {te : Genv Asm.Fundef} {ext : ExternalCall}

theorem Asm.Silent.steps {s t} (h : Asm.Silent cfg te ext s t) : Asm.Steps cfg te ext s [] t := by
  induction h with
  | refl => exact .refl _
  | cons e _ ih => exact .cons e ih

theorem Asm.Steps.single {s tr t} (h : Asm.Step cfg te ext s tr t) : Asm.Steps cfg te ext s tr t := by
  simpa only [List.append_nil] using (Asm.Steps.cons h (.refl _))

theorem Asm.Steps.trans {s x m y t} (h : Asm.Steps cfg te ext s x m)
    (g : Asm.Steps cfg te ext m y t) : Asm.Steps cfg te ext s (x ++ y) t := by
  induction h with
  | refl => exact g
  | cons step _ ih => rw [List.append_assoc]; exact .cons step (ih g)

namespace Asmgen

variable {ge : Mach.genv} {st st' : Mach.State} {t : Asm.State} {tr : Trace}

theorem external_progress (env : EnvMatch cfg ge te) (se : te.toSenv = ge.toSenv)
    (compat : ExternalCompatible ext)
    (h : Mach.Step cfg ext (return_address_offset cfg) ge st tr st')
    (hi : ¬Internal ge st) (hm : ExtMatch cfg ge te st t) :
    ∃ t', Asm.Step cfg te ext t tr t' ∧ ExtMatch cfg ge te st' t' := by
  obtain ⟨rs,tm⟩ := t
  cases h <;> try exact (hi True.intro).elim
  case exec_function_internal find _ _ _ _ =>
    apply False.elim
    apply hi
    intro ef
    rw [find]
    simp
  case exec_function_external find ha _ call =>
    subst_vars
    obtain ⟨t',step,mt⟩ := exec_function_external env se compat hm find ha call
    exact ⟨t',step,mt⟩
  case exec_Mbuiltin ha _ call =>
    subst_vars
    obtain ⟨t',step,mt⟩ := exec_Mbuiltin env se compat hm ha call
    exact ⟨t',step,mt⟩

theorem step_preserved (env : EnvMatch cfg ge te) (se : te.toSenv = ge.toSenv)
    (compat : ExternalCompatible ext)
    (h : Mach.Step cfg ext (return_address_offset cfg) ge st tr st')
    (hm : ExtMatch cfg ge te st t) :
    ∃ t', Asm.Steps cfg te ext t tr t' ∧ ExtMatch cfg ge te st' t' := by
  classical
  by_cases hi : Internal ge st
  · obtain ⟨rfl,t',steps,mt⟩ := memory_step env hi h hm
    exact ⟨t',steps.steps,mt⟩
  obtain ⟨out,step,mt⟩ := external_progress env se compat h hi hm
  exact ⟨out,.single step,mt⟩

theorem steps_preserved (env : EnvMatch cfg ge te) (se : te.toSenv = ge.toSenv)
    (compat : ExternalCompatible ext)
    (h : Mach.Steps cfg ext (return_address_offset cfg) ge st tr st')
    (hm : ExtMatch cfg ge te st t) :
    ∃ t', Asm.Steps cfg te ext t tr t' ∧ ExtMatch cfg ge te st' t' := by
  induction h generalizing t with
  | refl => exact ⟨_,.refl _,hm⟩
  | cons step _ ih =>
    obtain ⟨mid,steps,matchMid⟩ := step_preserved env se compat step hm
    obtain ⟨t',rest,mt⟩ := ih matchMid
    exact ⟨t',steps.trans rest,mt⟩

/-- For any external semantics compatible with refinement, a successfully
    translated Mach program preserves terminating executions, their full
    event traces and their exit codes. No syntactic restrictions remain. -/
theorem termination_preserved {p : Mach.Program} {tp : Asm.Program} {n : Int32}
    (compiled : transf_program cfg p = .ok tp) (compat : ExternalCompatible ext)
    (init : Mach.InitialState cfg p st)
    (run : Mach.Steps cfg ext (return_address_offset cfg) (Genv.globalenv p) st tr st')
    (final : Mach.FinalState cfg st' n) :
    ∃ t t', Asm.initial_state cfg tp = some t ∧
      Asm.Steps cfg (Genv.globalenv tp) ext t tr t' ∧ Asm.final_state t' = some n := by
  obtain ⟨t,ht,hm⟩ := ext_initial compiled init
  obtain ⟨t',steps,mt⟩ := steps_preserved (globalenv_preserved compiled)
    (symbol_env_preserved compiled) compat run hm
  exact ⟨t,t',ht,steps,ext_final mt final⟩

end Asmgen
end LCC.ARM
