/- Verified ARM lowering from LTL to expanded assembly. Tunneling, Linearize
   and CleanupLabels stand in front of the backend for Linear. -/
import LCC.ARM.ExpandedBackend
import LCC.ARM.LtlBackend
import LCC.ARM.ExpandCheck

namespace LCC.ARM.ExpandedLtl
open LCC.Smallstep

variable [Expanded.Offsets] [Caller] {cfg : Config} {ext : ExternalCall} {size : Int} {oracle : Linearize.Oracle}
  {p : LTL.Program} {lp : Linear.Program} {tp : Asm.Program}

/-- `oracle` orders the blocks. Linearize checks its answers. -/
def lower (oracle : Linearize.Oracle) (p : LTL.Program) : Res Linear.Program := do
  let lp ← Linearize.transf_program oracle (Tunneling.transf_program p)
  return CleanupLabels.transf_program lp

def compileWith (oracle : Linearize.Oracle) (cfg : Config) (p : LTL.Program) : Res Asm.Program := do
  ExpandedBackend.compile cfg (← lower oracle p)

def compile : Config → LTL.Program → Res Asm.Program := compileWith Linearizeaux.enumerate_aux

/-- Compile a complete program without recursion for `size` bytes of stack. -/
def buildWith (oracle : Linearize.Oracle) (cfg : Config) (size : Int) (p : LTL.Program) : Res Asm.Program := do
  ExpandedBackend.build cfg size (← lower oracle p)

def build : Config → Int → LTL.Program → Res Asm.Program := buildWith Linearizeaux.enumerate_aux

theorem lower_forward (h : lower oracle p = .ok lp) (cfg : Config) (ext : ExternalCall) :
    ForwardSimulation (LTL.semantics cfg ext p) (Linear.semantics cfg ext lp) := by
  obtain ⟨q,hq,h⟩ := Res.bind_inversion h
  cases h
  exact compose_forward_simulations (Tunneling.transf_program_correct cfg ext p)
    (compose_forward_simulations (Linearize.transf_program_correct hq cfg ext)
      (CleanupLabels.transf_program_correct cfg ext q))

theorem lower_senv (h : lower oracle p = .ok lp) : (Genv.globalenv lp).toSenv = (Genv.globalenv p).toSenv := by
  obtain ⟨q,hq,h⟩ := Res.bind_inversion h
  cases h
  exact (transform_env (CleanupLabels.translated q)).senv.trans
    ((transform_env hq).senv.trans (transform_env (Tunneling.translated p)).senv)

/-- The conditions on complete programs, for LTL. -/
structure Runnable (oracle : Linearize.Oracle) (cfg : Config) (ext : ExternalCall) (p : LTL.Program) (size : Int) :
    Prop where
  stack : ExpandedBackend.StackSize size
  complete : ∀ lp, lower oracle p = .ok lp → ExpandedBackend.complete cfg lp = true
  bound : ∀ lp, lower oracle p = .ok lp → ExpandedBackend.StackBound cfg ext lp size

theorem compile_forward (E : ExternalOk ext) (K : Events.Known cfg ext) (h : compileWith oracle cfg p = .ok tp)
    (r : Runnable oracle cfg ext p size) :
    ForwardSimulation (LTL.semantics cfg ext p) (Expanded.semantics cfg ext size tp) := by
  obtain ⟨lp,hl,h⟩ := Res.bind_inversion h
  exact compose_forward_simulations (lower_forward hl cfg ext)
    (ExpandedBackend.compile_forward E K h (r.complete lp hl) r.stack (r.bound lp hl))

theorem compile_senv (h : compileWith oracle cfg p = .ok tp) :
    (Genv.globalenv tp).toSenv = (Genv.globalenv p).toSenv := by
  obtain ⟨lp,hl,h⟩ := Res.bind_inversion h
  exact (ExpandedBackend.compile_senv h).trans (lower_senv hl)

theorem compile_backward (E : ExternalOk ext) (K : Events.Known cfg ext) (h : compileWith oracle cfg p = .ok tp)
    (r : Runnable oracle cfg ext p size) :
    BackwardSimulation (LTL.semantics cfg ext p) (Expanded.semantics cfg ext size tp) := by
  have det := Expanded.semantics_determinate (cfg := cfg) (size := size) E tp
  rw [compile_senv h] at det
  exact Backward.forward_to_backward_simulation _ _ (compile_forward E K h r) (LTL.semantics_receptive E p) det

theorem same_behaviors (E : ExternalOk ext) (K : Events.Known cfg ext) (h : compileWith oracle cfg p = .ok tp)
    (r : Runnable oracle cfg ext p size)
    (safe : ∀ b, ProgramBehaves (LTL.semantics cfg ext p) b → not_wrong b) (b : ProgramBehavior) :
    ProgramBehaves (LTL.semantics cfg ext p) b ↔ ProgramBehaves (Expanded.semantics cfg ext size tp) b :=
  ⟨fun s => forward_simulation_same_safe_behavior (compile_forward E K h r) s (safe b s),
   backward_simulation_same_safe_behavior (compile_backward E K h r) safe⟩

/-! ## Programs without recursion -/

theorem build_inv (h : buildWith oracle cfg size p = .ok tp) :
    compileWith oracle cfg p = .ok tp ∧ Runnable oracle cfg ext p size := by
  obtain ⟨lp,hl,h⟩ := Res.bind_inversion h
  obtain ⟨a,b,c,d⟩ := ExpandedBackend.build_inv (ext := ext) h
  refine ⟨?_,c,?_,?_⟩
  · simp only [compileWith,hl,Res.bind_def,Res.bind,a]
  · intro lp' hl'; cases hl.symm.trans hl'; exact b
  · intro lp' hl'; cases hl.symm.trans hl'; exact d

theorem build_forward (E : ExternalOk ext) (K : Events.Known cfg ext) (h : buildWith oracle cfg size p = .ok tp) :
    ForwardSimulation (LTL.semantics cfg ext p) (Expanded.semantics cfg ext size tp) :=
  compile_forward E K (build_inv (ext := ext) h).1 (build_inv h).2

theorem build_backward (E : ExternalOk ext) (K : Events.Known cfg ext) (h : buildWith oracle cfg size p = .ok tp) :
    BackwardSimulation (LTL.semantics cfg ext p) (Expanded.semantics cfg ext size tp) :=
  compile_backward E K (build_inv (ext := ext) h).1 (build_inv h).2

theorem build_same_behaviors (E : ExternalOk ext) (K : Events.Known cfg ext)
    (h : buildWith oracle cfg size p = .ok tp)
    (safe : ∀ b, ProgramBehaves (LTL.semantics cfg ext p) b → not_wrong b) (b : ProgramBehavior) :
    ProgramBehaves (LTL.semantics cfg ext p) b ↔ ProgramBehaves (Expanded.semantics cfg ext size tp) b :=
  same_behaviors E K (build_inv (ext := ext) h).1 (build_inv h).2 safe b

/-! ## Separate compilation -/

open LCC (TransfLink NList link_list link_list_match)

/-- A pass that never fails, as a pass that may fail. -/
theorem total {F G : Type} (f : F → G) (p : Program (LCC.Fundef F) Unit) :
    transform (transf_partial_fundef fun x => .ok (f x)) p = .ok (p.map (LCC.transf_fundef f)) := by
  rw [total_fundef]
  exact transform_total _ p

instance lower_translation (oracle : Linearize.Oracle) : TransfLink fun p q => lower oracle p = .ok q where
  transf_link := by
    intro p₁ p₂ tp₁ tp₂ p linked h₁ h₂
    obtain ⟨q₁,l₁,e₁⟩ := Res.bind_inversion h₁
    obtain ⟨q₂,l₂,e₂⟩ := Res.bind_inversion h₂
    cases e₁
    cases e₂
    obtain ⟨t,lt,ht⟩ := (transform_link fun f => .ok (Tunneling.transf_function f)).transf_link linked
      (total Tunneling.transf_function p₁) (total Tunneling.transf_function p₂)
    obtain ⟨q,lq,hq⟩ := (transform_link (Linearize.transf_function oracle)).transf_link lt l₁ l₂
    obtain ⟨tp,ltp,h⟩ := (transform_link fun f => .ok (CleanupLabels.transf_function f)).transf_link lq
      (total CleanupLabels.transf_function q₁) (total CleanupLabels.transf_function q₂)
    refine ⟨tp,ltp,?_⟩
    cases ht.symm.trans (total Tunneling.transf_function p)
    cases h.symm.trans (total CleanupLabels.transf_function q)
    have hq : Linearize.transf_program oracle (Tunneling.transf_program p) = .ok q := hq
    simp only [lower,hq,Res.bind_def,Res.bind,Res.pure_def]
    rfl

instance compile_translation (oracle : Linearize.Oracle) (cfg : Config) :
    TransfLink fun p tp => compileWith oracle cfg p = .ok tp where
  transf_link := by
    intro p₁ p₂ tp₁ tp₂ p linked h₁ h₂
    obtain ⟨q₁,l₁,c₁⟩ := Res.bind_inversion h₁
    obtain ⟨q₂,l₂,c₂⟩ := Res.bind_inversion h₂
    obtain ⟨q,lq,hq⟩ := (lower_translation oracle).transf_link linked l₁ l₂
    obtain ⟨tp,lt,h⟩ := (ExpandedBackend.compile_translation cfg).transf_link lq c₁ c₂
    exact ⟨tp,lt,by simp only [compileWith,hq,h,Res.bind_def,Res.bind]⟩

variable {ps : NList LTL.Program} {ts : NList Asm.Program}

/-- The conditions on `main`, on external functions and on the stack concern
    the linked program. -/
theorem separate_correct (E : ExternalOk ext) (K : Events.Known cfg ext)
    (ok : compile_units (compileWith oracle cfg) ps = .ok ts)
    (linked : link_list ps = some p) (r : Runnable oracle cfg ext p size) :
    ∃ tp, link_list ts = some tp ∧
      ForwardSimulation (LTL.semantics cfg ext p) (Expanded.semantics cfg ext size tp) ∧
      BackwardSimulation (LTL.semantics cfg ext p) (Expanded.semantics cfg ext size tp) := by
  obtain ⟨tp,lt,tr⟩ := link_list_match _ (compile_units_match ok) linked
  exact ⟨tp,lt,compile_forward E K tr r,compile_backward E K tr r⟩

/-! ## The code that is printed -/

/-- The printed code is that of the compiler without the checks. -/
theorem compile_eq (h : compile cfg p = .ok tp) :
    ExpandCheck.compile cfg p = .ok (Inline.renderProgram cfg tp) := by
  obtain ⟨lp,hl,h⟩ := Res.bind_inversion h
  obtain ⟨q,hq,e⟩ := Res.bind_inversion hl
  cases e
  obtain ⟨mp,ap,hm,ha,hx⟩ := ExpandedBackend.compile_inv h
  have st := (ExpandedBackend.toMach_inv hm).2.1
  simp only [ExpandCheck.compile,LtlBackend.compile,LtlBackend.compileWith,LinearBackend.compile,hq,st,ha,
    Res.bind_def,Res.bind,Flat.expandProgram_eq hx]

/-! ## The calls of `Events`

    The premises on external calls hold for a semantics with volatile
    accesses, malloc, free, block copies, annotations and the known
    builtins. `calls` is the meaning of the other external functions. -/

theorem events_forward {calls : Calls} (C : calls.Ok) (h : buildWith oracle cfg size p = .ok tp) :
    ForwardSimulation (LTL.semantics cfg (Events.external_call cfg calls) p)
      (Expanded.semantics cfg (Events.external_call cfg calls) size tp) :=
  build_forward (Events.external_ok cfg C) (Events.external_known cfg calls) h

theorem events_backward {calls : Calls} (C : calls.Ok) (h : buildWith oracle cfg size p = .ok tp) :
    BackwardSimulation (LTL.semantics cfg (Events.external_call cfg calls) p)
      (Expanded.semantics cfg (Events.external_call cfg calls) size tp) :=
  build_backward (Events.external_ok cfg C) (Events.external_known cfg calls) h

theorem events_same_behaviors {calls : Calls} (C : calls.Ok) (h : buildWith oracle cfg size p = .ok tp)
    (safe : ∀ b, ProgramBehaves (LTL.semantics cfg (Events.external_call cfg calls) p) b → not_wrong b)
    (b : ProgramBehavior) :
    ProgramBehaves (LTL.semantics cfg (Events.external_call cfg calls) p) b ↔
      ProgramBehaves (Expanded.semantics cfg (Events.external_call cfg calls) size tp) b :=
  build_same_behaviors (Events.external_ok cfg C) (Events.external_known cfg calls) h safe b

end LCC.ARM.ExpandedLtl
