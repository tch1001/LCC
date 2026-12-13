/- Extend state correspondence from equal byte memories to refinement.
   Saved frame links and return addresses are always defined in states
   reached from the Mach initial state. -/
import LCC.ARM.MemoryExtension

namespace LCC.ARM.Asmgen

open Asm

variable {cfg : Config} {ge : Mach.genv} {te : Genv Asm.Fundef}
  {s : List Mach.Stackframe} {ms : Mach.regset} {rs : Regset}
  {fb : Block} {c : Mach.Code} {m : Mem} {sp v tv : Val}
  {ext : ExternalCall} {st st' : Mach.State} {t : Asm.State}

def state_mem : Mach.State → Mem
  | .State _ _ _ _ _ m | .Callstate _ _ _ m | .Returnstate _ _ m => m

def with_mem (m : Mem) : Mach.State → Mach.State
  | .State s fb sp c ms _ => .State s fb sp c ms m
  | .Callstate s fb ms _ => .Callstate s fb ms m
  | .Returnstate s ms _ => .Returnstate s ms m

def LiveStack : List Mach.Stackframe → Prop
  | [] => True
  | .Stackframe _ sp ra _ :: s => sp ≠ Vundef ∧ ra ≠ Vundef ∧ LiveStack s

def Live : Mach.State → Prop
  | .State s _ sp _ _ _ => sp ≠ Vundef ∧ LiveStack s
  | .Callstate s .. | .Returnstate s .. => LiveStack s

theorem LiveStack.links (h : LiveStack s) :
    Mach.parent_sp s ≠ Vundef ∧ Mach.parent_ra s ≠ Vundef := by
  cases s with
  | nil => exact ⟨by decide, by decide⟩
  | cons f _ => cases f; exact ⟨h.1,h.2.1⟩

theorem Live.step {tr : Trace} (h : Live st)
    (step : Mach.Step cfg ext (return_address_offset cfg) ge st tr st') : Live st' := by
  cases step <;> first
    | exact h
    | exact h.2
    | exact ⟨h.1,by simp,h.2⟩
    | exact ⟨by simp,h⟩
    | exact ⟨h.1,h.2.2⟩

theorem Match.agree (h : Match cfg ge te (.State s fb sp c ms m) ⟨rs,m⟩) : Agree ms sp rs := by
  cases h; assumption

theorem Match.lower {r : Mreg} (ld : Lessdef v tv)
    (h : Match cfg ge te (.State s fb sp c (Mach.Regmap.set r tv ms) m) t) :
    Match cfg ge te (.State s fb sp c (Mach.Regmap.set r v ms) m) t := by
  cases h with
  | state stack find tr body pc ag parent =>
    refine .state stack find tr body pc ⟨ag.stack, ?_⟩ parent
    intro d
    have held := ag.data d
    by_cases eq : d = r
    · subst d
      simp only [Mach.Regmap.set, ↓reduceIte] at held ⊢
      exact ld.trans held
    · simpa only [Mach.Regmap.set,eq,↓reduceIte] using held

structure ExtMatch (cfg : Config) (ge : Mach.genv) (te : Genv Asm.Fundef)
    (st : Mach.State) (t : Asm.State) : Prop where
  memory : Extends (state_mem st) t.m
  live : Live st
  states : Match cfg ge te (with_mem t.m st) t

theorem ext_initial {p : Mach.Program} {tp : Asm.Program}
    (h : transf_program cfg p = .ok tp) (hi : Mach.InitialState cfg p st) :
    ∃ t, Asm.initial_state cfg tp = some t ∧
      ExtMatch cfg (Genv.globalenv p) (Genv.globalenv tp) st t := by
  obtain ⟨t,ht,hm⟩ := match_initial_states h hi
  cases hi
  cases hm with
  | call stack ag pc lr => exact ⟨_, ht, .refl _, True.intro, .call stack ag pc lr⟩

theorem ext_final {n : Int32} (h : ExtMatch cfg ge te st t)
    (hf : Mach.FinalState cfg st n) : Asm.final_state t = some n := by
  cases hf with
  | final_state_intro ms _ r n loc res =>
    exact match_final_states h.states (.final_state_intro ms t.m r n loc res)

end LCC.ARM.Asmgen
