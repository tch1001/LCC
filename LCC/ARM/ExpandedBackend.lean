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

variable {cfg : Config} {ext : ExternalCall} {size : Int}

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
theorem compile_forward (E : ExternalOk ext) (h : compile cfg p = .ok tp) (c : complete cfg p = true)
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
  have s₄ := Flat.expansion_correct (size := size) ha hx E.compatible
  exact compose_forward_simulations s₁ (compose_forward_simulations s₂ (compose_forward_simulations s₃ s₄))

theorem compile_senv (h : compile cfg p = .ok tp) :
    (Genv.globalenv tp).toSenv = (Genv.globalenv p).toSenv := by
  obtain ⟨mp,ap,hm,ha,hx⟩ := compile_inv h
  exact (transform_env hx).senv.trans
    ((Asmgen.symbol_env_preserved ha).trans (Stacking.globalenv_preserved (toMach_inv hm).2.1).senv)

theorem compile_backward (E : ExternalOk ext) (h : compile cfg p = .ok tp) (c : complete cfg p = true)
    (z : StackSize size) (bound : StackBound cfg ext p size) :
    BackwardSimulation (Linear.semantics cfg ext p) (Expanded.semantics cfg ext size tp) := by
  have det := Expanded.semantics_determinate (cfg := cfg) (size := size) E tp
  rw [compile_senv h] at det
  exact Backward.forward_to_backward_simulation _ _ (compile_forward E h c z bound)
    (Linear.semantics_receptive E p) det

/-- Every behavior of the output improves some behavior of the source. -/
theorem behavior_improves (E : ExternalOk ext) (h : compile cfg p = .ok tp) (c : complete cfg p = true)
    (z : StackSize size) (bound : StackBound cfg ext p size) {b : ProgramBehavior}
    (target : ProgramBehaves (Expanded.semantics cfg ext size tp) b) :
    ∃ b', ProgramBehaves (Linear.semantics cfg ext p) b' ∧ LCC.behavior_improves b' b :=
  backward_simulation_behavior_improves (compile_backward E h c z bound) target

/-- For safe source programs the observable behaviors are the same. -/
theorem same_behaviors (E : ExternalOk ext) (h : compile cfg p = .ok tp) (c : complete cfg p = true)
    (z : StackSize size) (bound : StackBound cfg ext p size)
    (safe : ∀ b, ProgramBehaves (Linear.semantics cfg ext p) b → not_wrong b) (b : ProgramBehavior) :
    ProgramBehaves (Linear.semantics cfg ext p) b ↔ ProgramBehaves (Expanded.semantics cfg ext size tp) b :=
  ⟨fun s => forward_simulation_same_safe_behavior (compile_forward E h c z bound) s (safe b s),
   backward_simulation_same_safe_behavior (compile_backward E h c z bound) safe⟩

end ExpandedBackend
end LCC.ARM
