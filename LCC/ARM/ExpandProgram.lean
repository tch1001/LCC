/- Expansion of whole programs, with the conditions of the simulation. -/
import LCC.ARM.FlatProof
import LCC.ARM.Transform

namespace LCC.ARM.Flat
open Asm Asmexpand Preg Asmgen Expanded LCC.Smallstep

/-- Expansion into instructions with a semantics. It accepts a function only
    if their text is the output of `Asmexpand` and if the length fits in 32
    bits. -/
def expandFunction (cfg : Config) (f : Asm.Function) : Res Asm.Function := do
  let yf ← Inline.lower_function cfg f
  let xf ← expand_function cfg f
  if Inline.renderFunction cfg yf ≠ xf then .error (msg "ARM expansion outside of the verified one")
  else if I32.max_unsigned < (yf.fn_code.length : Int) then .error (msg "code size exceeded")
  else .ok yf

def expandProgram (cfg : Config) (p : Asm.Program) : Res Asm.Program :=
  transform (transf_partial_fundef (expandFunction cfg)) p

theorem expandFunction_inv {cfg : Config} {f xf : Asm.Function} (h : expandFunction cfg f = .ok xf) :
    Layout cfg f xf ∧ expand_function cfg f = .ok (Inline.renderFunction cfg xf) := by
  obtain ⟨yf,hy,h⟩ := Res.bind_inversion h
  obtain ⟨g,hg,h⟩ := Res.bind_inversion h
  split at h <;> try contradiction
  next text =>
  split at h <;> try contradiction
  next len =>
  cases h
  exact ⟨⟨hy,Int.not_lt.mp len⟩,by rw [hg,Classical.not_not.mp text]⟩

theorem expandFunction_layout {cfg : Config} {f xf : Asm.Function} (h : expandFunction cfg f = .ok xf) :
    Layout cfg f xf := (expandFunction_inv h).1

/-- The program with a semantics is printed as the output of `Asmexpand`. -/
theorem expandProgram_eq {cfg : Config} {p xp : Asm.Program} (h : expandProgram cfg p = .ok xp) :
    expand_program cfg p = .ok (Inline.renderProgram cfg xp) := by
  have one : ∀ d x, transformDef (transf_partial_fundef (expandFunction cfg)) d = .ok x →
      expand_globdef cfg d = .ok (Inline.renderDef cfg x) := by
    rintro ⟨id,d⟩ x h
    cases d with
    | Gvar v => cases h; rfl
    | Gfun f =>
      simp only [transformDef] at h
      split at h <;> try contradiction
      next tf ht =>
      cases h
      cases f with
      | External ef => cases ht; rfl
      | Internal f =>
        obtain ⟨g,hg,he⟩ := Res.bind_inversion ht
        cases he
        have := (expandFunction_inv hg).2
        simp only [expand_globdef,expand_fundef,transf_partial_fundef,this,Res.bind_def,Res.bind]; rfl
  unfold expandProgram transform at h
  obtain ⟨gl,hg,he⟩ := Res.bind_inversion h
  cases he
  have all : ∀ {l gl}, Res.mmap (transformDef (transf_partial_fundef (expandFunction cfg))) l = .ok gl →
      Res.mmap (expand_globdef cfg) l = .ok (gl.map (Inline.renderDef cfg)) := by
    intro l
    induction l with
    | nil => intro gl h; cases h; rfl
    | cons d l ih =>
      intro gl h
      obtain ⟨x,hx,h⟩ := Res.bind_inversion h
      obtain ⟨xs,hxs,h⟩ := Res.bind_inversion h
      cases h
      simp only [Res.mmap,one _ _ hx,ih hxs,Res.bind_def,Res.bind]; rfl
  simp only [expand_program,all hg,Res.bind_def,Res.bind]; rfl

variable [Offsets] [Caller] {cfg : Config} {ext : ExternalCall} {size : Int} {p : Mach.Program} {tp xp : Asm.Program}

theorem program_env (h : transf_program cfg p = .ok tp) (hx : expandProgram cfg tp = .ok xp) :
    Env cfg (Genv.globalenv p) (Genv.globalenv tp) (Genv.globalenv xp) := by
  have e := globalenv_preserved h
  have ex := transform_env hx
  refine ⟨e,?_,?_,ex.symbols,ex.senv.trans (symbol_env_preserved h)⟩
  · intro fb f find fixed
    obtain ⟨tf,ht,tr⟩ := e.internal find
    obtain ⟨_,hf,hg⟩ := ex.funcs _ _ ht
    obtain ⟨xf,hxf,he⟩ := Res.bind_inversion hg
    cases he
    exact ⟨tf,xf,find,tr,⟨ht,hf,expandFunction_layout hxf,(transf_function_inv tr).2.1,ex.symbols⟩,fixed⟩
  · intro fb ef find
    obtain ⟨_,ht,tr⟩ := e.funcs _ _ find
    cases tr
    obtain ⟨_,hf,hg⟩ := ex.funcs _ _ ht
    cases hg
    exact hf

theorem initial_match (h : transf_program cfg p = .ok tp) (hx : expandProgram cfg tp = .ok xp)
    {s : Flat.State} (init : Initial cfg size p s) :
    ∃ t, Expanded.start cfg size xp = some t ∧
      MatchX cfg (Genv.globalenv p) (Genv.globalenv tp) (Genv.globalenv xp) s t := by
  cases init with
  | @intro fb stk m m' mem stack main =>
  have hs : (Genv.globalenv xp).symbols xp.prog_main = some fb := by
    rw [(transform_env hx).symbols,(globalenv_preserved h).symbols,(transform_inv hx).1,(transf_program_inv h).1]
    exact main
  simp only [Expanded.start,transform_mem hx,init_mem_preserved h,mem,stack,Option.bind_eq_bind,
    Option.bind_some,Option.pure_def,symbol_address,hs]
  refine ⟨_,rfl,.call .base rfl rfl rfl ?_ (.refl _)⟩
  intro fd _ q
  refine .inl ?_
  unfold cross Passing.regs
  change Kind.filter _ Vundef = Vundef
  cases border _ q <;> rfl

theorem final_match {ge : Mach.genv} {te xe : Genv Asm.Fundef} {s : Flat.State} {t : Expanded.State}
    {n : Int32} (hm : MatchX cfg ge te xe s t) (hf : Final cfg s n) : Expanded.result t = some n := by
  cases hf with
  | @intro sp sg rs m n direct res =>
  cases hm with
  | @ret _ _ _ _ r _ stack pc _ lands _ =>
  have l := lands .R0
  have e : fixup_result cfg .incoming sg = [] := by unfold fixup_result; rw [direct]; rfl
  rw [e,direct,moves_nil] at l
  change Lessdef (rs .R0) _ at l
  rw [res] at l
  have r0 : r.rs (IR .IR0) = Vint n := (l.resolve_left (by simp)).symm
  have pc : r.rs PC = Vint Caller.address := pc.trans rfl
  simp only [Expanded.result,pc,r0,↓reduceIte]

theorem runs_star {ge : Genv Asm.Fundef} {j : Nat} {s t : Expanded.State} (h : Runs cfg ge j s t) :
    Star (Expanded.common_step cfg ext) ge s E0 t := by
  induction h with
  | refl => exact .refl _
  | cons h _ ih => exact .step ⟨[],.internal h,rfl⟩ ih rfl

theorem expansion_correct (h : transf_program cfg p = .ok tp) (hx : expandProgram cfg tp = .ok xp)
    (known : Events.Known cfg ext) (compat : ExternalCompatible ext) :
    ForwardSimulation (Flat.semantics cfg ext (returns cfg) size p) (Expanded.semantics cfg ext size xp) := by
  apply forward_simulation_star (fun id => (transform_public hx id).trans (public_preserved h id))
    (MatchX cfg (Genv.globalenv p) (Genv.globalenv tp) (Genv.globalenv xp))
    (fun _ init => initial_match h hx init) (fun _ _ _ hm hf => final_match hm hf) measure
  intro s tr s' st t hm
  obtain ⟨events,source,rfl⟩ := st
  obtain ⟨t',mt,⟨rfl,j,run,ok⟩|⟨i,j,u,u',pre,mid,post⟩⟩ := step (program_env h hx) known compat source hm
  · cases run with
    | refl => exact .inr ⟨ok.resolve_left (Nat.lt_irrefl 0),rfl,mt⟩
    | cons first run => exact .inl ⟨_,.left ⟨[],.internal first,rfl⟩ (runs_star run) rfl,mt⟩
  · exact .inl ⟨_,plus_star_trans _ (plus_right _ (runs_star pre) ⟨events,mid,rfl⟩ rfl) (runs_star post)
      (E0_right _).symm,mt⟩

end LCC.ARM.Flat
