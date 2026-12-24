/- The transition systems of the passes above LTL in the common framework.
   The events are those of the backend, whose traces are embedded into the
   traces of LCC.Smallstep. -/
import LCC.ARM.Upper.Smallstep
import LCC.ARM.Upper.BridgeEvents
import LCC.ARM.Backward

namespace LCC.ARM.Upper.Bridge

variable [Conf]
set_option linter.unusedSectionVars false

/-- `L` with embedded traces. `se` is its symbol environment in the common
    framework, where only the public symbols matter. -/
def adapt (L : Smallstep.Semantics) (se : LCC.Senv.T) : LCC.Smallstep.Semantics where
  State := L.State
  Genv := L.Genv
  step ge s t s' := ∃ tr, L.step ge s tr s' ∧ Adapter.trace tr = t
  initial_state := L.initial_state
  final_state := L.final_state
  globalenv := L.globalenv
  symbolenv := se

/-- A symbol environment in the common framework. -/
def symbols (se : Senv.T) : LCC.Senv.T where
  find_symbol := se.find_symbol
  public_symbol := se.public_symbol
  invert_symbol := se.invert_symbol
  block_is_volatile := se.block_is_volatile
  nextblock := se.nextblock
  find_symbol_injective := se.find_symbol_injective
  invert_find_symbol := se.invert_find_symbol
  find_invert_symbol := se.find_invert_symbol
  public_symbol_exists := se.public_symbol_exists
  find_symbol_below := se.find_symbol_below
  block_is_volatile_below := se.block_is_volatile_below

/-- The transition system of a pass above LTL in the common framework. -/
def lift (L : Smallstep.Semantics) : LCC.Smallstep.Semantics := adapt L (symbols L.symbolenv)

theorem trace_app (t t' : Trace) :
    Adapter.trace (Eapp t t') = LCC.Eapp (Adapter.trace t) (Adapter.trace t') := List.map_append

variable {L L₁ L₂ : Smallstep.Semantics} {se se₁ se₂ : LCC.Senv.T}

theorem adapt_star {s s' : L.State} {t : Trace} (h : L.Star s t s') :
    (adapt L se).Star s (Adapter.trace t) s' := by
  induction h with
  | refl s => exact .refl s
  | step h _ e ih => exact .step ⟨_, h, rfl⟩ ih (e ▸ trace_app ..)

theorem adapt_plus {s s' : L.State} {t : Trace} (h : L.Plus s t s') :
    (adapt L se).Plus s (Adapter.trace t) s' := by
  cases h with
  | left h r e => exact .left ⟨_, h, rfl⟩ (adapt_star r) (e ▸ trace_app ..)

theorem adapt_forward (F : Smallstep.ForwardSimulation L₁ L₂)
    (pub : ∀ id, se₂.public_symbol id = se₁.public_symbol id) :
    LCC.Smallstep.ForwardSimulation (adapt L₁ se₁) (adapt L₂ se₂) := by
  obtain ⟨Index, order, ms, F⟩ := F
  refine ⟨Index, order, ms, F.fsim_order_wf, F.fsim_match_initial_states, F.fsim_match_final_states, ?_, pub⟩
  rintro s₁ _ s₁' ⟨t, h, rfl⟩ i s₂ m
  obtain ⟨i', s₂', p, m'⟩ := F.fsim_simulation s₁ t s₁' h i s₂ m
  exact ⟨i', s₂', p.imp adapt_plus fun ⟨p, o⟩ => ⟨adapt_star p, o⟩, m'⟩

theorem adapt_receptive (R : Smallstep.Receptive L) {se' : ARM.Senv} (same : SamePublic L.symbolenv se') :
    ARM.Backward.Receptive (Adapter.Match se') (adapt L se) := by
  constructor
  · rintro s _ s₁ t₂ ⟨t, h, rfl⟩ g
    obtain ⟨t', rfl, g'⟩ := g.elim
    obtain ⟨s₂, h'⟩ := R.sr_receptive s t s₁ t' h (same.matching.mp g')
    exact ⟨s₂, _, h', rfl⟩
  · rintro s _ s' ⟨t, h, rfl⟩
    simp only [Adapter.trace, List.length_map]
    exact R.sr_traces s t s' h

end LCC.ARM.Upper.Bridge
