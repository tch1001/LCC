/- Transport external and builtin arguments across ARM register agreement
   and refining byte memories. -/
import LCC.ARM.ExtendedState
import LCC.ARM.CallProof

namespace LCC.ARM.Asmgen

open Asm Asm.Preg Asm.Ireg

variable {cfg : Config} {ge : Mach.genv} {te : Genv Asm.Fundef} {syms : Symbols}
  {ms : Mach.regset} {rs : Regset} {m tm : Mem} {sp v tv : Val}

theorem Lessdef.hi (h : Lessdef v tv) : Lessdef (Val.hiword v) (Val.hiword tv) := by
  obtain rfl|rfl := h
  · exact .inl rfl
  · exact .inr rfl

theorem Lessdef.lo (h : Lessdef v tv) : Lessdef (Val.loword v) (Val.loword tv) := by
  obtain rfl|rfl := h
  · exact .inl rfl
  · exact .inr rfl

theorem Lessdef.words {x y u w : Val} (h : Lessdef x u) (g : Lessdef y w) :
    Lessdef (Val.longofwords x y) (Val.longofwords u w) := by
  obtain rfl|rfl := h
  · exact .inl rfl
  obtain rfl|rfl := g
  · left; cases x <;> rfl
  · exact .inr rfl

theorem Lessdef.add {x y u w : Val} (h : Lessdef x u) (g : Lessdef y w) :
    Lessdef (Val.add x y) (Val.add u w) := by
  obtain rfl|rfl := h
  · exact .inl rfl
  obtain rfl|rfl := g
  · left; cases x <;> rfl
  · exact .inr rfl

theorem mapM_compatible {A : Type} {f g : A → Option Val}
    (pres : ∀ a x, f a = some x → ∃ y, g a = some y ∧ Lessdef x y)
    {args : List A} {vs : List Val} (h : args.mapM f = some vs) :
    ∃ tvs, args.mapM g = some tvs ∧ ListForall2 Lessdef vs tvs := by
  induction args generalizing vs with
  | nil => cases h; exact ⟨[],rfl,.nil⟩
  | cons a tail ih =>
    rw [List.mapM_cons] at h ⊢
    obtain ⟨x,hx,rest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨xs,hs,e⟩ := Option.bind_eq_some_iff.mp rest
    cases e
    obtain ⟨y,hy,ld⟩ := pres a x hx
    obtain ⟨ys,tys,ls⟩ := ih hs
    exact ⟨y :: ys,by simp [hy,tys],.cons ld ls⟩

theorem pair_compatible {x y tx ty : Option Val} {fn : Val → Val → Val}
    (pres : ∀ {a b u w}, Lessdef a u → Lessdef b w → Lessdef (fn a b) (fn u w))
    (left : ∀ {a}, x = some a → ∃ u, tx = some u ∧ Lessdef a u)
    (right : ∀ {b}, y = some b → ∃ w, ty = some w ∧ Lessdef b w)
    (h : (do return fn (← x) (← y)) = some v) :
    ∃ tv, (do return fn (← tx) (← ty)) = some tv ∧ Lessdef v tv := by
  obtain ⟨a,ha,rest⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨b,hb,e⟩ := Option.bind_eq_some_iff.mp rest
  cases e
  obtain ⟨u,hu,au⟩ := left ha
  obtain ⟨w,hw,bw⟩ := right hb
  exact ⟨_,by rw [hu,hw]; rfl, pres au bw⟩

theorem extcall_arg_match (ag : Agree ms sp rs) (mem : Extends m tm) {l : Loc}
    (h : Mach.extcall_arg cfg ms m sp l = some v) :
    ∃ tv, Asm.extcall_arg cfg rs tm l = some tv ∧ Lessdef v tv := by
  cases l with
  | R r => cases h; exact ⟨_,rfl,ag.data r⟩
  | S kind ofs ty =>
    cases kind <;> try contradiction
    simp only [Asm.extcall_arg,show rs (IR IR13) = sp from ag.stack]
    exact mem.load_stack (cfg := cfg) (sp := sp) (ty := ty)
      (ofs := I32.repr (fe_ofs_arg + 4 * ofs)) h

theorem extcall_pair_match (ag : Agree ms sp rs) (mem : Extends m tm) {l : Rpair Loc}
    (h : Mach.extcall_arg_pair cfg ms m sp l = some v) :
    ∃ tv, Asm.extcall_arg_pair cfg rs tm l = some tv ∧ Lessdef v tv := by
  cases l with
  | One r => exact extcall_arg_match (l := r) (cfg := cfg) ag mem h
  | Twolong hi lo =>
    simp only [Mach.extcall_arg_pair] at h
    simp only [Asm.extcall_arg_pair]
    exact pair_compatible Lessdef.words (extcall_arg_match ag mem) (extcall_arg_match ag mem) h

theorem extcall_arguments_match (ag : Agree ms sp rs) (mem : Extends m tm)
    {sg : Signature} {vs : List Val} (h : Mach.extcall_arguments cfg ms m sp sg = some vs) :
    ∃ tvs, Asm.extcall_arguments cfg rs tm sg = some tvs ∧ ListForall2 Lessdef vs tvs := by
  unfold Mach.extcall_arguments at h
  unfold Asm.extcall_arguments
  exact mapM_compatible (fun _ _ => extcall_pair_match ag mem) h

theorem builtin_arg_match (ag : Agree ms sp rs) (mem : Extends m tm) {arg : BuiltinArg Mreg}
    (h : eval_builtin_arg cfg syms ms sp m arg = some v) :
    ∃ tv, eval_builtin_arg cfg syms (rs ∘ preg_of) sp tm arg = some tv ∧ Lessdef v tv := by
  induction arg generalizing v with
  | BA r => cases h; exact ⟨_,rfl,ag.data r⟩
  | BA_loadstack _ _ | BA_loadglobal _ _ _ =>
    simp only [eval_builtin_arg] at h ⊢
    exact mem.load h
  | BA_splitlong _ _ ih1 ih2 =>
    simp only [eval_builtin_arg] at h ⊢
    exact pair_compatible Lessdef.words ih1 ih2 h
  | BA_addptr _ _ ih1 ih2 =>
    simp only [eval_builtin_arg] at h ⊢
    exact pair_compatible Lessdef.add ih1 ih2 h
  | _ => cases h; exact ⟨_,rfl,.inr rfl⟩

theorem builtin_arguments_match (ag : Agree ms sp rs) (mem : Extends m tm)
    {vs : List Val} {args : List (BuiltinArg Mreg)}
    (h : args.mapM (eval_builtin_arg cfg syms ms sp m) = some vs) :
    ∃ tvs, (args.map (map_builtin_arg preg_of)).mapM
      (eval_builtin_arg cfg syms rs (rs (IR IR13)) tm) = some tvs ∧ ListForall2 Lessdef vs tvs := by
  rw [show rs (IR IR13) = sp from ag.stack, List.mapM_map]
  have eq : (eval_builtin_arg cfg syms rs sp tm ∘ map_builtin_arg preg_of) =
      eval_builtin_arg cfg syms (rs ∘ preg_of) sp tm :=
    funext (eval_builtin_arg_map cfg syms rs sp tm preg_of)
  rw [eq]
  exact mapM_compatible (fun _ _ => builtin_arg_match ag mem) h

end LCC.ARM.Asmgen
