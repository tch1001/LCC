/- Verified ARM lowering from Linear to expanded assembly: instructions of
   the processor, one stack block, real stack pointers, and arguments and
   results in the registers of the target's calling convention.

   Linear, by a check of register kinds, does not see the convention.
   Stacking gives Mach with that convention. A memory injection moves all
   frames into one block. Asmgen and the expansion then run on this stack. -/
import LCC.ARM.ExpandProgram
import LCC.ARM.ExpandedRun
import LCC.ARM.KindsProof
import LCC.ARM.OneStackProof
import LCC.ARM.LinearLink
import LCC.ARM.Verified
import LCC.ARM.StackNeed

namespace LCC.ARM

open LCC.Smallstep

/-! ## Checks inside a translation -/

/-- The identity on functions that pass a check. -/
def guarded {F : Type} (ok : F → Bool) (f : F) : Res F :=
  if ok f then .ok f else .error (msg "ARM: function outside of the verified calling convention")

theorem guarded_inv {F : Type} {ok : F → Bool} {p q : Program (LCC.Fundef F) Unit}
    (h : transform (transf_partial_fundef (guarded ok)) p = .ok q) :
    q = p ∧ ∀ id f, (id,Globdef.Gfun (.Internal f)) ∈ p.prog_defs → ok f = true := by
  have one : ∀ {f tf}, transf_partial_fundef (guarded ok) f = .ok tf →
      tf = f ∧ ∀ g, f = .Internal g → ok g = true := by
    intro f tf h
    cases f with
    | External ef => cases h; exact ⟨rfl,nofun⟩
    | Internal g =>
      obtain ⟨g',hg,h⟩ := Res.bind_inversion h
      cases h
      unfold guarded at hg
      split at hg <;> cases hg
      exact ⟨rfl,fun _ e => by cases e; assumption⟩
  obtain ⟨a,b,c⟩ := transform_inv h
  refine ⟨?_,fun id f m => transform_source (P := fun f => ∀ g, f = .Internal g → ok g = true)
    (fun h => (one h).2) h id _ m f rfl⟩
  have defs : ∀ {l tl}, ListForall2 (DefMatch (transf_partial_fundef (guarded ok))) l tl → tl = l := by
    intro l tl h
    induction h with
    | nil => rfl
    | cons d _ ih =>
      cases d with
      | func _ _ _ h => rw [ih,(one h).1]
      | glob => rw [ih]
  obtain ⟨_,_,_⟩ := p
  obtain ⟨_,_,_⟩ := q
  simp only at a b c
  rw [a,b,defs c]

namespace ExpandedBackend

variable [Expanded.Offsets] [Caller] {cfg : Config} {ext : ExternalCall} {size : Int}

/-! ## Compiler -/

def checkKinds (cfg : Config) : Linear.Program → Res Linear.Program :=
  transform (transf_partial_fundef (guarded (Kinds.checkFunction cfg)))

def checkFrames (cfg : Config) : Mach.Program → Res Mach.Program :=
  transform (transf_partial_fundef (guarded (OneStack.checkFunction cfg)))

def toMach (cfg : Config) (p : Linear.Program) : Res Mach.Program := do
  let p ← checkKinds cfg p
  let mp ← Stacking.transf_program cfg p
  checkFrames cfg mp

def compile (cfg : Config) (p : Linear.Program) : Res Asm.Program := do
  let mp ← toMach cfg p
  let ap ← Asmgen.transf_program cfg mp
  Flat.expandProgram cfg ap

/-- What a complete program has to satisfy. The compiler checks its units
    without it. `main` returns an integer, and the convention keeps the
    arguments and results of external functions. -/
def complete (cfg : Config) (p : Linear.Program) : Bool :=
  let ge := Genv.globalenv p
  (match (Genv.symbols ge p.prog_main).bind (Genv.find_funct_ptr ge) with
  | some fd => decide (Asmexpand.resultCopies cfg (Linear.funsig fd) = [])
  | none => false) && p.prog_defs.all fun d =>
    match d.2 with
    | .Gfun (.External ef) => Kinds.checkExternal cfg (ef_sig ef)
    | _ => true

/-- `size` bytes of stack suffice for every run. The runs are those of the
    Mach program, which is the first to have the frames of the output. -/
def StackBound (cfg : Config) (ext : ExternalCall) (p : Linear.Program) (size : Int) : Prop :=
  ∀ mp, toMach cfg p = .ok mp → OneStack.Fits cfg ext (Flat.returns cfg) mp size

/-- The stack block. The machine points to its end. -/
structure StackSize (size : Int) : Prop where
  nonneg : 0 ≤ size
  small : size ≤ I32.max_unsigned
  align : (8:Int) ∣ size

/-! ## Correctness -/

variable {p : Linear.Program} {mp : Mach.Program} {tp : Asm.Program}

theorem toMach_inv (h : toMach cfg p = .ok mp) :
    (∀ id f, (id,Globdef.Gfun (.Internal f)) ∈ p.prog_defs → Kinds.checkFunction cfg f = true) ∧
    Stacking.transf_program cfg p = .ok mp ∧
    (∀ id f, (id,Globdef.Gfun (.Internal f)) ∈ mp.prog_defs → OneStack.checkFunction cfg f = true) := by
  obtain ⟨q,hq,h₁⟩ := Res.bind_inversion h
  obtain ⟨m,hm,h₂⟩ := Res.bind_inversion h₁
  obtain ⟨rfl,a⟩ := guarded_inv hq
  obtain ⟨rfl,b⟩ := guarded_inv h₂
  exact ⟨a,hm,b⟩

theorem compile_inv (h : compile cfg p = .ok tp) : ∃ mp ap, toMach cfg p = .ok mp ∧
    Asmgen.transf_program cfg mp = .ok ap ∧ Flat.expandProgram cfg ap = .ok tp := by
  obtain ⟨mp,hm,h⟩ := Res.bind_inversion h
  obtain ⟨ap,ha,h⟩ := Res.bind_inversion h
  exact ⟨mp,ap,hm,ha,h⟩

theorem kinds_checked (h : toMach cfg p = .ok mp) (c : complete cfg p = true) : Kinds.checkProgram cfg p = true := by
  simp only [complete,Bool.and_eq_true] at c
  refine List.all_eq_true.mpr ?_
  rintro ⟨id,d⟩ m
  cases d with
  | Gvar => rfl
  | Gfun fd =>
    cases fd with
    | Internal f => exact (toMach_inv h).1 id f m
    | External ef => exact List.all_eq_true.mp c.2 _ m

theorem frames_checked (h : toMach cfg p = .ok mp) (c : complete cfg p = true) : OneStack.checkProgram cfg mp = true := by
  obtain ⟨_,st,frames⟩ := toMach_inv h
  have env := Stacking.globalenv_preserved st
  simp only [complete,Bool.and_eq_true] at c
  simp only [OneStack.checkProgram,Bool.and_eq_true]
  refine ⟨?_,List.all_eq_true.mpr ?_⟩
  · have c := c.1
    split at c <;> try contradiction
    next fd hf =>
    obtain ⟨b,hb,hf⟩ := Option.bind_eq_some_iff.mp hf
    obtain ⟨tf,ht,tr⟩ := env.funcs b fd hf
    have sig : Mach.funsig tf = Linear.funsig fd := by
      cases fd with
      | External ef => cases tr; rfl
      | Internal f =>
        obtain ⟨g,hg,e⟩ := Res.bind_inversion tr
        cases e
        exact Stacking.same_sig hg
    simp only [OneStack.checkMain,env.symbols,(Stacking.transf_program_inv st).1,hb,Option.bind_some,ht,sig]
    exact c
  · rintro ⟨id,d⟩ m
    cases d with
    | Gvar => rfl
    | Gfun fd =>
      cases fd with
      | Internal f => exact frames id f m
      | External => rfl

theorem returns_exist (cfg : Config) : Stacking.Returns (Flat.returns cfg) :=
  fun _ => ⟨_,rfl⟩

/-- The stack bound is the only premise about the run. -/
theorem compile_forward (E : ExternalOk ext) (K : Events.Known cfg ext)
    (h : compile cfg p = .ok tp) (c : complete cfg p = true)
    (z : StackSize size) (bound : StackBound cfg ext p size) :
    ForwardSimulation (Linear.semantics cfg ext p) (Expanded.semantics cfg ext size tp) := by
  obtain ⟨mp,ap,hm,ha,hx⟩ := compile_inv h
  have st := (toMach_inv hm).2.1
  have s₁ := Kinds.program_correct (ext := ext) (Stacking.wt_source st) (kinds_checked hm c) E.typed
  have s₂ : ForwardSimulation (@Linear.semantics (Kinds.passing cfg) cfg ext p)
      (OneStack.semantics cfg ext (Flat.returns cfg) mp) :=
    letI := OneStack.host cfg mp
    Stacking.correct_for (ra := Flat.returns cfg) (returns_exist cfg) st E.typed E.injects
  have s₃ := OneStack.program_correct (frames_checked hm c) z.nonneg z.small z.align E.injects (bound mp hm)
  have s₄ := Flat.expansion_correct (size := size) ha hx K E.compatible
  exact compose_forward_simulations s₁ (compose_forward_simulations s₂ (compose_forward_simulations s₃ s₄))

theorem compile_senv (h : compile cfg p = .ok tp) :
    (Genv.globalenv tp).toSenv = (Genv.globalenv p).toSenv := by
  obtain ⟨mp,ap,hm,ha,hx⟩ := compile_inv h
  exact (transform_env hx).senv.trans
    ((Asmgen.symbol_env_preserved ha).trans (Stacking.globalenv_preserved (toMach_inv hm).2.1).senv)

theorem compile_backward (E : ExternalOk ext) (K : Events.Known cfg ext)
    (h : compile cfg p = .ok tp) (c : complete cfg p = true)
    (z : StackSize size) (bound : StackBound cfg ext p size) :
    BackwardSimulation (Linear.semantics cfg ext p) (Expanded.semantics cfg ext size tp) := by
  have det := Expanded.semantics_determinate (cfg := cfg) (size := size) E tp
  rw [compile_senv h] at det
  exact Backward.forward_to_backward_simulation _ _ (compile_forward E K h c z bound)
    (Linear.semantics_receptive E p) det

/-- Every behavior of the output improves some behavior of the source. -/
theorem behavior_improves (E : ExternalOk ext) (K : Events.Known cfg ext)
    (h : compile cfg p = .ok tp) (c : complete cfg p = true)
    (z : StackSize size) (bound : StackBound cfg ext p size) {b : ProgramBehavior}
    (target : ProgramBehaves (Expanded.semantics cfg ext size tp) b) :
    ∃ b', ProgramBehaves (Linear.semantics cfg ext p) b' ∧ LCC.behavior_improves b' b :=
  backward_simulation_behavior_improves (compile_backward E K h c z bound) target

/-- For safe source programs the observable behaviors are the same. -/
theorem same_behaviors (E : ExternalOk ext) (K : Events.Known cfg ext)
    (h : compile cfg p = .ok tp) (c : complete cfg p = true)
    (z : StackSize size) (bound : StackBound cfg ext p size)
    (safe : ∀ b, ProgramBehaves (Linear.semantics cfg ext p) b → not_wrong b) (b : ProgramBehavior) :
    ProgramBehaves (Linear.semantics cfg ext p) b ↔ ProgramBehaves (Expanded.semantics cfg ext size tp) b :=
  ⟨fun s => forward_simulation_same_safe_behavior (compile_forward E K h c z bound) s (safe b s),
   backward_simulation_same_safe_behavior (compile_backward E K h c z bound) safe⟩

/-! ## Programs without recursion

    Here a check replaces the premise about the stack. -/

/-- Compile a complete program for a stack of `size` bytes. -/
def build (cfg : Config) (size : Int) (p : Linear.Program) : Res Asm.Program := do
  let mp ← toMach cfg p
  if complete cfg p && decide (0 ≤ size ∧ size ≤ I32.max_unsigned ∧ (8:Int) ∣ size) then
    match StackNeed.bound mp with
    | none => .error (msg "ARM: no static bound on the stack")
    | some n =>
      if n ≤ size then do
        let ap ← Asmgen.transf_program cfg mp
        Flat.expandProgram cfg ap
      else .error (msg "ARM: the program needs more stack")
  else .error (msg "ARM: main or an external function outside of the verified calling convention")

theorem build_inv (h : build cfg size p = .ok tp) :
    compile cfg p = .ok tp ∧ complete cfg p = true ∧ StackSize size ∧ StackBound cfg ext p size := by
  obtain ⟨mp,hm,h⟩ := Res.bind_inversion h
  split at h <;> try contradiction
  next c =>
  split at h <;> try contradiction
  next n hn =>
  split at h <;> try contradiction
  next le =>
  simp only [Bool.and_eq_true,decide_eq_true_eq] at c
  refine ⟨?_,c.1,⟨c.2.1,c.2.2.1,c.2.2.2⟩,fun mp' hm' => ?_⟩
  · simp only [compile,hm,Res.bind_def,Res.bind]
    exact h
  · cases hm.symm.trans hm'
    exact StackNeed.fits hn c.2.1 le

theorem build_forward (E : ExternalOk ext) (K : Events.Known cfg ext) (h : build cfg size p = .ok tp) :
    ForwardSimulation (Linear.semantics cfg ext p) (Expanded.semantics cfg ext size tp) :=
  have ⟨a,b,c,d⟩ := build_inv h
  compile_forward E K a b c d

theorem build_backward (E : ExternalOk ext) (K : Events.Known cfg ext) (h : build cfg size p = .ok tp) :
    BackwardSimulation (Linear.semantics cfg ext p) (Expanded.semantics cfg ext size tp) :=
  have ⟨a,b,c,d⟩ := build_inv h
  compile_backward E K a b c d

theorem build_behavior_improves (E : ExternalOk ext) (K : Events.Known cfg ext)
    (h : build cfg size p = .ok tp) {b : ProgramBehavior}
    (target : ProgramBehaves (Expanded.semantics cfg ext size tp) b) :
    ∃ b', ProgramBehaves (Linear.semantics cfg ext p) b' ∧ LCC.behavior_improves b' b :=
  backward_simulation_behavior_improves (build_backward E K h) target

theorem build_same_behaviors (E : ExternalOk ext) (K : Events.Known cfg ext) (h : build cfg size p = .ok tp)
    (safe : ∀ b, ProgramBehaves (Linear.semantics cfg ext p) b → not_wrong b) (b : ProgramBehavior) :
    ProgramBehaves (Linear.semantics cfg ext p) b ↔ ProgramBehaves (Expanded.semantics cfg ext size tp) b :=
  have ⟨a,x,c,d⟩ := build_inv h
  same_behaviors E K a x c d safe b

/-! ## Separate compilation -/

open LCC (TransfLink NList link_list link_list_match)

instance compile_translation (cfg : Config) : TransfLink fun p tp => compile cfg p = .ok tp where
  transf_link := by
    intro p₁ p₂ tp₁ tp₂ p linked h₁ h₂
    obtain ⟨m₁,a₁,hm₁,ha₁,hx₁⟩ := compile_inv h₁
    obtain ⟨m₂,a₂,hm₂,ha₂,hx₂⟩ := compile_inv h₂
    obtain ⟨q₁,k₁,hm₁⟩ := Res.bind_inversion hm₁
    obtain ⟨q₂,k₂,hm₂⟩ := Res.bind_inversion hm₂
    obtain ⟨n₁,s₁,f₁⟩ := Res.bind_inversion hm₁
    obtain ⟨n₂,s₂,f₂⟩ := Res.bind_inversion hm₂
    rw [LinearBackend.stacking_transform] at s₁ s₂
    rw [LinearBackend.asmgen_transform] at ha₁ ha₂
    obtain ⟨q,lq,k⟩ := (transform_link (guarded (Kinds.checkFunction cfg))).transf_link linked k₁ k₂
    obtain ⟨n,ln,s⟩ := (transform_link (Stacking.transf_function cfg)).transf_link lq s₁ s₂
    obtain ⟨m,lm,f⟩ := (transform_link (guarded (OneStack.checkFunction cfg))).transf_link ln f₁ f₂
    obtain ⟨a,la,ha⟩ := (transform_link (Asmgen.transf_function cfg)).transf_link lm ha₁ ha₂
    obtain ⟨tp,lt,hx⟩ := (transform_link (Flat.expandFunction cfg)).transf_link la hx₁ hx₂
    refine ⟨tp,lt,?_⟩
    have k : checkKinds cfg p = .ok q := k
    have f : checkFrames cfg n = .ok m := f
    have s : Stacking.transf_program cfg q = .ok n := (LinearBackend.stacking_transform cfg q).trans s
    have ha : Asmgen.transf_program cfg m = .ok a := (LinearBackend.asmgen_transform cfg m).trans ha
    have hx : Flat.expandProgram cfg a = .ok tp := hx
    simp only [compile,toMach,k,s,f,ha,Res.bind_def,Res.bind,hx]

variable {ps : NList Linear.Program} {ts : NList Asm.Program}

/-- The target link succeeds and gives the code of the linked source. -/
theorem compile_link (ok : compile_units (compile cfg) ps = .ok ts) (linked : link_list ps = some p) :
    ∃ tp, link_list ts = some tp ∧ compile cfg p = .ok tp :=
  link_list_match _ (compile_units_match ok) linked

/-- Units compiled one by one. The conditions on `main`, on external
    functions and on the stack concern the linked program. -/
theorem separate_correct (E : ExternalOk ext) (K : Events.Known cfg ext)
    (ok : compile_units (compile cfg) ps = .ok ts)
    (linked : link_list ps = some p) (c : complete cfg p = true) (z : StackSize size)
    (bound : StackBound cfg ext p size) :
    ∃ tp, link_list ts = some tp ∧
      ForwardSimulation (Linear.semantics cfg ext p) (Expanded.semantics cfg ext size tp) ∧
      BackwardSimulation (Linear.semantics cfg ext p) (Expanded.semantics cfg ext size tp) := by
  obtain ⟨tp,lt,tr⟩ := compile_link ok linked
  exact ⟨tp,lt,compile_forward E K tr c z bound,compile_backward E K tr c z bound⟩

end ExpandedBackend
end LCC.ARM
