/- Expanded ARM assembly is determinate, so running it decides the
   behavior of a program without external interactions. -/
import LCC.ARM.Expanded
import LCC.ARM.LinearCorrect

namespace LCC.ARM.Expanded
open Asm Preg LCC.Smallstep

variable [Offsets] [Caller] {cfg : Config} {ge : Genv Asm.Fundef} {ext : ExternalCall} {size : Int}

theorem exec_builtin {ge : Symbols} {f ef args res} {s : State} :
    exec cfg ge f (.Pbuiltin ef args res) s = none := rfl

theorem advance_builtin {s : State} {f ef args res}
    (h : fetch ge s.regs.rs = some (f,.Pbuiltin ef args res)) : advance cfg ge s = none := by
  simp only [advance,h,Option.bind_eq_bind,Option.bind_some,exec_builtin,Option.map_none]

theorem advance_external {s : State} {b : Block} {ef : ExternalFunction}
    (hpc : s.regs.rs PC = .Vptr b 0) (hf : ge.find_funct_ptr b = some (.External ef)) :
    advance cfg ge s = none := by
  simp [advance,fetch_external hpc hf]

theorem step_determinate (E : ExternalOk ext) {s s₁ s₂ : State} {t₁ t₂ : Trace}
    (h₁ : Step cfg ge ext s t₁ s₁) (h₂ : Step cfg ge ext s t₂ s₂) :
    MatchTraces ge.toSenv t₁ t₂ ∧ (t₁ = t₂ → s₁ = s₂) := by
  cases h₁ with
  | internal h₁ =>
    cases h₂ with
    | internal h₂ => exact ⟨.silent,fun _ => Option.some.inj (h₁.symm.trans h₂)⟩
    | builtin h => cases h₁.symm.trans (advance_builtin h)
    | external hpc hf => cases h₁.symm.trans (advance_external hpc hf)
  | builtin h _ ha he =>
    cases h₂ with
    | internal h₂ => cases h₂.symm.trans (advance_builtin h)
    | builtin h' _ ha' he' =>
      cases h.symm.trans h'
      cases ha.symm.trans ha'
      obtain ⟨hm,eq⟩ := E.determinate he he'
      exact ⟨hm,fun e => by obtain ⟨rfl,rfl⟩ := eq e; rfl⟩
    | external hpc hf => cases h.symm.trans (fetch_external hpc hf)
  | external hpc hf hr ha he =>
    cases h₂ with
    | internal h₂ => cases h₂.symm.trans (advance_external hpc hf)
    | builtin h' => cases h'.symm.trans (fetch_external hpc hf)
    | external hpc' hf' hr' ha' he' =>
      cases hpc.symm.trans hpc'
      cases hf.symm.trans hf'
      subst hr hr'
      cases ha.symm.trans ha'
      obtain ⟨hm,eq⟩ := E.determinate he he'
      exact ⟨hm,fun e => by obtain ⟨rfl,rfl⟩ := eq e; rfl⟩

theorem result_some {s : State} {n : Int32} (h : result s = some n) :
    s.regs.rs PC = .Vint Caller.address ∧ s.regs.rs (.IR .IR0) = .Vint n := by
  unfold result at h
  split at h
  · rename_i a b hpc hr
    split at h <;> cases h
    rename_i e
    exact ⟨by rw [hpc,e],hr⟩
  · contradiction

theorem final_nostep {s s' : State} {n : Int32} {t : Trace} (h : result s = some n) :
    ¬ Step cfg ge ext s t s' := by
  have pc := (result_some h).1
  have none : fetch ge s.regs.rs = none := by simp [fetch,pc]
  clear h
  intro st
  cases st with
  | internal h => simp [advance,none] at h
  | builtin h => cases none.symm.trans h
  | external hpc => cases pc.symm.trans hpc

theorem semantics_determinate (E : ExternalOk ext) (p : Asm.Program) :
    Backward.Determinate (Adapter.Match (Genv.globalenv p).toSenv) (semantics cfg ext size p) where
  sd_determ := by
    rintro s _ s₁ _ s₂ ⟨t₁,h₁,rfl⟩ ⟨t₂,h₂,rfl⟩
    obtain ⟨hm,eq⟩ := step_determinate E h₁ h₂
    exact ⟨⟨t₁,t₂,rfl,rfl,hm⟩,fun e => eq (Adapter.trace_injective e)⟩
  silent_right := Adapter.Match.silent_right
  silent_left := Adapter.Match.silent_left
  sd_initial_determ _ _ h₁ h₂ := Option.some.inj (h₁.symm.trans h₂)
  sd_final_nostep := by
    rintro s n h t s' ⟨tr,st,_⟩
    exact final_nostep h st
  sd_final_determ _ _ _ h₁ h₂ := Option.some.inj (h₁.symm.trans h₂)

theorem semantics_single (E : ExternalOk ext) (p : Asm.Program) :
    single_events (semantics cfg ext size p) := by
  rintro s _ s' ⟨t,h,rfl⟩
  simp only [Adapter.trace,List.length_map]
  cases h with
  | internal => exact Nat.zero_le 1
  | builtin _ _ _ he => exact E.single he
  | external _ _ _ _ he => exact E.single he

/-- No assumption on external calls: an internal step has no alternative. -/
theorem evaluates (p : Asm.Program) :
    Evaluates (semantics cfg ext size p) (machine cfg size p) where
  start_iff := Iff.rfl
  result_iff := Iff.rfl
  sound h := ⟨[],.internal h,rfl⟩
  unique := by
    rintro s s' _ other h ⟨tr,st,rfl⟩
    cases st with
    | internal h' => exact ⟨rfl,(Option.some.inj (h.symm.trans h')).symm⟩
    | builtin h' => cases h.symm.trans (advance_builtin h')
    | external hpc hf => cases h.symm.trans (advance_external hpc hf)
  not_final := by
    rintro s t s' ⟨tr,st,_⟩
    cases h : result s with
    | none => exact h
    | some n => exact (final_nostep h st).elim

/-- `none` means only that no exit code was found within the fuel. -/
def run (cfg : Config) (size : Int) (fuel : Nat) (p : Asm.Program) : Option Int32 :=
  (machine cfg size p).run fuel

theorem run_correct {fuel : Nat} {p : Asm.Program} {n : Int32} (ok : run cfg size fuel p = some n)
    (b : ProgramBehavior) :
    ProgramBehaves (semantics cfg ext size p) b ↔ b = .Terminates E0 n :=
  (evaluates p).run_correct ok b

end LCC.ARM.Expanded
