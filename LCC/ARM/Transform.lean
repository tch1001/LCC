/- Global environments, initial memories and symbols under a translation
   that treats every definition alone. These are the consequences of
   match_program in common/Globalenvs.v for ARM programs. -/
import LCC.ARM.Linking
import LCC.ARM.Smallstep

namespace LCC.ARM

open Genv

variable {A B : Type} {f : A → Res B}

inductive DefMatch (f : A → Res B) : Ident × Globdef A Unit → Ident × Globdef B Unit → Prop where
  | func (id : Ident) (g : A) (tg : B) (h : f g = .ok tg) : DefMatch f (id,.Gfun g) (id,.Gfun tg)
  | glob (id : Ident) (v : Globvar Unit) : DefMatch f (id,.Gvar v) (id,.Gvar v)

theorem transform_inv {p : Program A Unit} {tp : Program B Unit} (h : transform f p = .ok tp) :
    tp.prog_main = p.prog_main ∧ tp.prog_public = p.prog_public ∧
    ListForall2 (DefMatch f) p.prog_defs tp.prog_defs := by
  unfold transform at h
  obtain ⟨gl,hgl,he⟩ := Res.bind_inversion h
  cases he
  refine ⟨rfl,rfl,ListForall2.imply ?_ (Res.mmap_inversion _ hgl)⟩
  rintro ⟨id,d⟩ t ht
  cases d with
  | Gfun g =>
    simp only [transformDef] at ht
    split at ht <;> try contradiction
    cases ht
    exact .func _ _ _ (by assumption)
  | Gvar v => cases ht; exact .glob _ _

structure EnvMatch (f : A → Res B) (ge : Genv A) (te : Genv B) : Prop where
  pub : te.pub = ge.pub
  names : te.names = ge.names
  fresh : te.next = ge.next
  volatile : ∀ b, te.block_is_volatile b = ge.block_is_volatile b
  funcs : ∀ b g, ge.find_funct_ptr b = some g → ∃ tg, te.find_funct_ptr b = some tg ∧ f g = .ok tg

namespace EnvMatch

variable {ge : Genv A} {te : Genv B}

theorem symbols (h : EnvMatch f ge te) : te.symbols = ge.symbols := by
  funext id
  exact congrArg (PTree.get id) h.names

theorem senv (h : EnvMatch f ge te) : te.toSenv = ge.toSenv := by
  simp [toSenv,h.symbols,h.pub,funext h.volatile]

theorem add (h : EnvMatch f ge te) {d : Ident × Globdef A Unit} {td : Ident × Globdef B Unit}
    (hm : DefMatch f d td) : EnvMatch f (ge.add_global d) (te.add_global td) := by
  constructor
  · exact h.pub
  · cases hm <;> simp [add_global,h.names,h.fresh]
  · exact congrArg Pos.succ h.fresh
  · intro b
    simp only [block_is_volatile,add_global,PTree.gsspec,h.fresh]
    by_cases hb : b = ge.next <;> simp only [hb,↓reduceIte]
    · cases hm <;> rfl
    · exact h.volatile b
  · intro b g
    simp only [find_funct_ptr,add_global,PTree.gsspec,h.fresh]
    by_cases hb : b = ge.next <;> simp only [hb,↓reduceIte]
    · cases hm with
      | func id g tg hg =>
        intro e
        cases e
        exact ⟨tg,rfl,hg⟩
      | glob => intro e; contradiction
    · exact h.funcs b g

end EnvMatch

section Program

variable {p : Program A Unit} {tp : Program B Unit}

theorem transform_env (h : transform f p = .ok tp) : EnvMatch f (globalenv p) (globalenv tp) := by
  have aux {l tl} (hl : ListForall2 (DefMatch f) l tl) (g : Genv A) (t : Genv B)
      (hg : EnvMatch f g t) : EnvMatch f (l.foldl add_global g) (tl.foldl add_global t) := by
    induction hl generalizing g t with
    | nil => exact hg
    | cons hd _ ih => exact ih _ _ (hg.add hd)
  apply aux (transform_inv h).2.2
  exact ⟨(transform_inv h).2.1,rfl,rfl,fun _ => rfl,by
    intro b g hf
    simp [find_funct_ptr,empty] at hf⟩

theorem transform_mem (h : transform f p = .ok tp) (cfg : Config) :
    init_mem cfg tp = init_mem cfg p := by
  have aux {l tl} (hl : ListForall2 (DefMatch f) l tl) (syms : Symbols) (m : Mem) :
      tl.foldlM (alloc_global cfg syms) m = l.foldlM (alloc_global cfg syms) m := by
    induction hl generalizing m with
    | nil => rfl
    | cons hd _ ih =>
      simp only [List.foldlM_cons]
      cases hd <;> simp only [alloc_global] <;> exact congrArg (fun k => _ >>= k) (funext ih)
  rw [init_mem,init_mem,(transform_env h).symbols]
  exact aux (transform_inv h).2.2 _ _

theorem transform_public (h : transform f p = .ok tp) (id : Ident) :
    (Adapter.symbols tp).public_symbol id = (Adapter.symbols p).public_symbol id := by
  have env := transform_env h
  rw [Adapter.public_lookup,Adapter.public_lookup,env.symbols,env.pub]

/-- A property that success of the translation implies holds of every
    function in the source program. -/
theorem transform_source {P : A → Prop} (ok : ∀ {g tg}, f g = .ok tg → P g)
    (h : transform f p = .ok tp) : ∀ id g, (id,Globdef.Gfun g) ∈ p.prog_defs → P g := by
  have aux {l tl} (hl : ListForall2 (DefMatch f) l tl) : ∀ id g, (id,Globdef.Gfun g) ∈ l → P g := by
    induction hl with
    | nil => intro _ _ h; cases h
    | cons hd _ ih =>
      intro id g m
      rcases List.mem_cons.mp m with e|m
      · subst e; cases hd; exact ok ‹_›
      · exact ih id g m
  exact aux (transform_inv h).2.2

end Program

/-! ## Total translations -/

def Program.map (g : A → B) (p : Program A Unit) : Program B Unit :=
  ⟨p.prog_defs.map fun d => (d.1,match d.2 with
    | .Gfun x => .Gfun (g x)
    | .Gvar v => .Gvar v),p.prog_public,p.prog_main⟩

theorem transform_total (g : A → B) (p : Program A Unit) :
    transform (fun x => .ok (g x)) p = .ok (p.map g) := by
  have aux (l : List (Ident × Globdef A Unit)) :
      Res.mmap (transformDef fun x => .ok (g x)) l = .ok (l.map fun d => (d.1,match d.2 with
        | .Gfun x => .Gfun (g x)
        | .Gvar v => .Gvar v)) := by
    induction l with
    | nil => rfl
    | cons d l ih =>
      obtain ⟨i,d⟩ := d
      cases d <;> simp [Res.mmap,transformDef,ih,Res.bind]
  simp [transform,aux,Res.bind,Program.map]

theorem total_fundef {F G : Type} (g : F → G) :
    transf_partial_fundef (fun x => .ok (g x)) = fun fd => .ok (LCC.transf_fundef g fd) := by
  funext fd
  cases fd <;> rfl

/-! ## Callees -/

/-- The entry point named by a call, through a register or a symbol. -/
def callee_block {R : Type} (syms : Symbols) (ros : Sum R Ident) (rs : R → Val) : Option Block :=
  match ros with
  | .inl r =>
    match rs r with
    | .Vptr b ofs => if I32.eq ofs I32.zero then some b else none
    | _ => none
  | .inr id => syms id

def Genv.find_callee {F R : Type} (ge : Genv F) (ros : Sum R Ident) (rs : R → Val) : Option F :=
  (callee_block ge.symbols ros rs).bind ge.find_funct_ptr

theorem EnvMatch.callee {R : Type} {ge : Genv A} {te : Genv B} (h : EnvMatch f ge te)
    {ros : Sum R Ident} {rs : R → Val} {g : A} (hf : ge.find_callee ros rs = some g) :
    ∃ tg, te.find_callee ros rs = some tg ∧ f g = .ok tg := by
  unfold Genv.find_callee at hf ⊢
  rw [h.symbols]
  obtain ⟨b,hb,hf⟩ := Option.bind_eq_some_iff.mp hf
  obtain ⟨tg,ht,hg⟩ := h.funcs b g hf
  exact ⟨tg,Option.bind_eq_some_iff.mpr ⟨b,hb,ht⟩,hg⟩

end LCC.ARM
