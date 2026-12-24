/- Verified ARM lowering from RTL to expanded assembly. Register allocation
   stands in front of the backend for LTL. -/
import LCC.ARM.ExpandedLtl
import LCC.ARM.Upper.BridgeLtl
import LCC.ARM.Upper.Allocproof
import LCC.ARM.Upper.Regalloc

namespace LCC.ARM.ExpandedRtl

open LCC.Smallstep
open Upper (Conf)
open Upper.Bridge (Agree)
open Upper.Allocation (RegallocOracle)

variable [Conf] [Expanded.Offsets] [Caller]

abbrev Program := Upper.RTL.program

/-- RTL in the common framework of transition systems. -/
def semantics [Upper.ExternalCalls] (p : Program) : Semantics :=
  Upper.Bridge.adapt (Upper.RTL.semantics p) (Adapter.symbols p)

/-- The answers of the allocator are checked (`Allocation.check_function`). -/
def compileWith [RegallocOracle] (oracle : Linearize.Oracle) (p : Program) : Res Asm.Program := do
  ExpandedLtl.compileWith oracle Conf.cfg (← Upper.Allocation.transf_program p)

def compile : Program → Res Asm.Program := compileWith Linearizeaux.enumerate_aux

/-- Compile a complete program without recursion for `size` bytes of stack. -/
def buildWith [RegallocOracle] (oracle : Linearize.Oracle) (size : Int) (p : Program) : Res Asm.Program := do
  ExpandedLtl.buildWith oracle Conf.cfg size (← Upper.Allocation.transf_program p)

def build : Int → Program → Res Asm.Program := buildWith Linearizeaux.enumerate_aux

/-- The two definitions of a pass on programs agree. -/
theorem transform_eq {A B : Type} (f : A → Res B) (p : ARM.Program A Unit) :
    Upper.transform_partial_program f p = transform f p := by
  obtain ⟨defs, pub, main⟩ := p
  unfold Upper.transform_partial_program Upper.transform_partial_program2 transform
  have aux : ∀ l : List (Ident × Globdef A Unit),
      Upper.transf_globdefs (fun _ x => f x) (fun _ (v : Unit) => .ok v) l = Res.mmap (transformDef f) l := by
    intro l
    induction l with
    | nil => rfl
    | cons d l ih =>
      obtain ⟨id, d⟩ := d
      cases d with
      | Gfun x =>
        simp only [Upper.transf_globdefs, Res.mmap, transformDef]
        cases f x with
        | error => rfl
        | ok y => rw [ih]; rfl
      | Gvar v =>
        simp only [Upper.transf_globdefs, Res.mmap, transformDef, ih]
        rfl
  simp only [aux]

section
variable [RegallocOracle] {oracle : Linearize.Oracle} {size : Int} {p : Program} {q : LTL.Program} {tp : Asm.Program}

theorem allocation (h : Upper.Allocation.transf_program p = .ok q) :
    transform (transf_partial_fundef Upper.Allocation.transf_function) p = .ok q :=
  (transform_eq ..).symm.trans h

theorem allocation_senv (h : Upper.Allocation.transf_program p = .ok q) :
    (Genv.globalenv q).toSenv = (Genv.globalenv p).toSenv := (transform_env (allocation h)).senv

/-- The conditions on complete programs, for RTL. -/
structure Runnable (oracle : Linearize.Oracle) (ext : ExternalCall) (p : Program) (size : Int) : Prop where
  ltl : ∀ q, Upper.Allocation.transf_program p = .ok q → ExpandedLtl.Runnable oracle Conf.cfg ext q size

theorem compile_senv (h : compileWith oracle p = .ok tp) :
    (Genv.globalenv tp).toSenv = (Genv.globalenv p).toSenv := by
  obtain ⟨q, hq, h⟩ := Res.bind_inversion h
  exact (ExpandedLtl.compile_senv h).trans (allocation_senv hq)

variable [Upper.ExternalCalls] {calls : Calls}

/-- Register allocation, between the semantics of RTL and that of LTL in the
    backend. -/
theorem allocation_forward (A : Agree calls) (h : Upper.Allocation.transf_program p = .ok q) :
    ForwardSimulation (semantics p) (LTL.semantics Conf.cfg (Events.external_call Conf.cfg calls) q) := by
  refine compose_forward_simulations (Upper.Bridge.adapt_forward (se₂ := Adapter.symbols q)
    (Upper.Allocproof.transf_program_correct _ _ (Upper.Allocproof.transf_program_match h)) ?_) (Upper.Bridge.Ltl.forward A q)
  exact transform_public (allocation h)

theorem semantics_receptive (p : Program) :
    Backward.Receptive (Adapter.Match (Genv.globalenv p).toSenv) (semantics p) := by
  refine Upper.Bridge.adapt_receptive (Upper.RTL.semantics_receptive p) ?_
  rw [← Upper.Bridge.globalenv_eq]
  exact (Upper.Bridge.same_symbols _).pub

theorem compile_forward (A : Agree calls) (C : calls.Ok) (h : compileWith oracle p = .ok tp)
    (r : Runnable oracle (Events.external_call Conf.cfg calls) p size) :
    ForwardSimulation (semantics p) (Expanded.semantics Conf.cfg (Events.external_call Conf.cfg calls) size tp) := by
  obtain ⟨q, hq, h⟩ := Res.bind_inversion h
  exact compose_forward_simulations (allocation_forward A hq)
    (ExpandedLtl.compile_forward (Events.external_ok _ C) (Events.external_known _ calls) h (r.ltl q hq))

theorem compile_backward (A : Agree calls) (C : calls.Ok) (h : compileWith oracle p = .ok tp)
    (r : Runnable oracle (Events.external_call Conf.cfg calls) p size) :
    BackwardSimulation (semantics p) (Expanded.semantics Conf.cfg (Events.external_call Conf.cfg calls) size tp) := by
  have det := Expanded.semantics_determinate (cfg := Conf.cfg) (size := size) (Events.external_ok Conf.cfg C) tp
  rw [compile_senv h] at det
  exact Backward.forward_to_backward_simulation _ _ (compile_forward A C h r) (semantics_receptive p) det

theorem same_behaviors (A : Agree calls) (C : calls.Ok) (h : compileWith oracle p = .ok tp)
    (r : Runnable oracle (Events.external_call Conf.cfg calls) p size)
    (safe : ∀ b, ProgramBehaves (semantics p) b → not_wrong b) (b : ProgramBehavior) :
    ProgramBehaves (semantics p) b ↔
      ProgramBehaves (Expanded.semantics Conf.cfg (Events.external_call Conf.cfg calls) size tp) b :=
  ⟨fun s => forward_simulation_same_safe_behavior (compile_forward A C h r) s (safe b s),
   backward_simulation_same_safe_behavior (compile_backward A C h r) safe⟩

/-! ## Programs without recursion -/

omit [Upper.ExternalCalls] in
theorem build_inv {ext : ExternalCall} (h : buildWith oracle size p = .ok tp) :
    compileWith oracle p = .ok tp ∧ Runnable oracle ext p size := by
  obtain ⟨q, hq, h⟩ := Res.bind_inversion h
  obtain ⟨a, b⟩ := ExpandedLtl.build_inv (ext := ext) h
  refine ⟨by simp only [compileWith, hq, Res.bind_def, Res.bind, a], ⟨?_⟩⟩
  intro q' hq'
  cases hq.symm.trans hq'
  exact b

theorem build_forward (A : Agree calls) (C : calls.Ok) (h : buildWith oracle size p = .ok tp) :
    ForwardSimulation (semantics p) (Expanded.semantics Conf.cfg (Events.external_call Conf.cfg calls) size tp) :=
  compile_forward A C (build_inv (ext := Events.external_call Conf.cfg calls) h).1 (build_inv h).2

theorem build_backward (A : Agree calls) (C : calls.Ok) (h : buildWith oracle size p = .ok tp) :
    BackwardSimulation (semantics p) (Expanded.semantics Conf.cfg (Events.external_call Conf.cfg calls) size tp) :=
  compile_backward A C (build_inv (ext := Events.external_call Conf.cfg calls) h).1 (build_inv h).2

theorem build_same_behaviors (A : Agree calls) (C : calls.Ok) (h : buildWith oracle size p = .ok tp)
    (safe : ∀ b, ProgramBehaves (semantics p) b → not_wrong b) (b : ProgramBehavior) :
    ProgramBehaves (semantics p) b ↔
      ProgramBehaves (Expanded.semantics Conf.cfg (Events.external_call Conf.cfg calls) size tp) b :=
  same_behaviors A C (build_inv (ext := Events.external_call Conf.cfg calls) h).1 (build_inv h).2 safe b
end

/-! ## Separate compilation -/

open LCC (TransfLink NList link_list link_list_match)

variable [RegallocOracle]

instance compile_translation (oracle : Linearize.Oracle) :
    TransfLink fun (p : Program) tp => compileWith oracle p = .ok tp where
  transf_link := by
    intro p₁ p₂ tp₁ tp₂ p linked h₁ h₂
    obtain ⟨q₁, l₁, c₁⟩ := Res.bind_inversion h₁
    obtain ⟨q₂, l₂, c₂⟩ := Res.bind_inversion h₂
    obtain ⟨q, lq, hq⟩ := (transform_link Upper.Allocation.transf_function).transf_link linked
      (allocation l₁) (allocation l₂)
    obtain ⟨tp, lt, h⟩ := (ExpandedLtl.compile_translation oracle Conf.cfg).transf_link lq c₁ c₂
    have hq : Upper.Allocation.transf_program p = .ok q := (transform_eq ..).trans hq
    exact ⟨tp, lt, by simp only [compileWith, hq, h, Res.bind_def, Res.bind]⟩

/-- The conditions on `main`, on external functions and on the stack concern
    the linked program. -/
theorem separate_correct [Upper.ExternalCalls] {calls : Calls} (A : Agree calls) (C : calls.Ok)
    {oracle : Linearize.Oracle} {size : Int} {p : Program} {ps : NList Program} {ts : NList Asm.Program}
    (ok : compile_units (compileWith oracle) ps = .ok ts) (linked : link_list ps = some p)
    (r : Runnable oracle (Events.external_call Conf.cfg calls) p size) :
    ∃ tp, link_list ts = some tp ∧
      ForwardSimulation (semantics p)
        (Expanded.semantics Conf.cfg (Events.external_call Conf.cfg calls) size tp) ∧
      BackwardSimulation (semantics p)
        (Expanded.semantics Conf.cfg (Events.external_call Conf.cfg calls) size tp) := by
  obtain ⟨tp, lt, tr⟩ := link_list_match _ (compile_units_match ok) linked
  exact ⟨tp, lt, compile_forward A C tr r, compile_backward A C tr r⟩

end LCC.ARM.ExpandedRtl
