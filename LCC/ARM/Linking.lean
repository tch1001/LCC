/- Program linking (common/Linking.v) for ARM programs.

   ARM initializers have four-byte global addresses, so the initializer
   linker is instantiated here. For the rest, an ARM program is viewed as a
   common program whose variable information is the ARM initializer. The
   common program linker then applies unchanged, and its result is always
   again such a view. -/
import LCC.Common.Linking
import LCC.ARM.Globalenvs

namespace LCC.ARM

open LCC (Linker TransfLink link linkorder link_linkorder linkorder_refl linkorder_trans NList
  NListForall2 link_list link_list_match transf_partial_fundef)

/-! ## Initializers -/

inductive InitClass where
  | extern
  | common (sz : Int)
  | definitive

def classify_init : List InitData → InitClass
  | [] => .extern
  | [.Init_space sz] => .common sz
  | _ => .definitive

/-- `Linking.link_varinit`. -/
def link_varinit (i₁ i₂ : List InitData) : Option (List InitData) :=
  match classify_init i₁, classify_init i₂ with
  | .extern, _ => some i₂
  | _, .extern => some i₁
  | .common sz, _ => if sz = init_data_list_size i₂ then some i₂ else none
  | _, .common sz => if sz = init_data_list_size i₁ then some i₁ else none
  | _, _ => none

/-- `Linking.linkorder_varinit`. -/
inductive linkorder_varinit : List InitData → List InitData → Prop where
  | refl (il : List InitData) : linkorder_varinit il il
  | extern (il : List InitData) : linkorder_varinit [] il
  | common (sz : Int) (il : List InitData) (ne : il ≠ []) (size : init_data_list_size il = sz) :
      linkorder_varinit [.Init_space sz] il

private theorem size_nonneg (i : InitData) : 0 ≤ init_data_size i := by
  cases i <;> simp only [init_data_size] <;> omega

private theorem list_size_nonneg (l : List InitData) : 0 ≤ init_data_list_size l := by
  induction l with
  | nil => exact Int.le_refl 0
  | cons i l ih =>
    have := size_nonneg i
    simp only [init_data_list_size,List.map_cons,List.sum_cons] at ih ⊢
    omega

private theorem linkorder_varinit_trans {x y z : List InitData} (h₁ : linkorder_varinit x y)
    (h₂ : linkorder_varinit y z) : linkorder_varinit x z := by
  cases h₁ with
  | refl => exact h₂
  | extern => exact .extern _
  | common sz _ ne size =>
    cases h₂ with
    | refl => exact .common _ _ ne size
    | extern => exact absurd rfl ne
    | common sz' _ ne' size' =>
      apply linkorder_varinit.common _ _ ne'
      have := list_size_nonneg z
      simp only [init_data_list_size,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        init_data_size] at size size' this ⊢
      omega

private theorem classify_extern {l : List InitData} (h : classify_init l = .extern) : l = [] := by
  unfold classify_init at h
  split at h <;> first | rfl | contradiction

private theorem classify_common {l : List InitData} {sz : Int} (h : classify_init l = .common sz) :
    l = [.Init_space sz] := by
  unfold classify_init at h
  split at h <;> cases h
  rfl

private theorem classify_ne {l : List InitData} (h : classify_init l ≠ .extern) : l ≠ [] := by
  rintro rfl
  exact h rfl

instance Linker_varinit : Linker (List InitData) where
  link := link_varinit
  linkorder := linkorder_varinit
  linkorder_refl := .refl
  linkorder_trans := linkorder_varinit_trans
  link_linkorder := by
    intro x y z h
    unfold link_varinit at h
    split at h
    · next hx => cases h; cases classify_extern hx; exact ⟨.extern _,.refl _⟩
    · next hy _ => cases h; cases classify_extern hy; exact ⟨.refl _,.extern _⟩
    · next hx hy =>
      split at h <;> cases h
      cases classify_common hx
      exact ⟨.common _ _ (classify_ne hy) (Eq.symm ‹_›),.refl _⟩
    · next hy hx _ =>
      split at h <;> cases h
      cases classify_common hy
      exact ⟨.refl _,.common _ _ (classify_ne hx) (Eq.symm ‹_›)⟩
    · cases h

/-! ## Programs as common programs -/

namespace Program

variable {F G : Type}

abbrev View (F : Type) := LCC.Program F (List InitData)

def viewDef : Ident × Globdef F Unit → Ident × LCC.Globdef F (List InitData)
  | (id,.Gfun f) => (id,.Gfun f)
  | (id,.Gvar v) => (id,.Gvar ⟨v.gvar_init,[],v.gvar_readonly,v.gvar_volatile⟩)

def unviewDef : Ident × LCC.Globdef F (List InitData) → Ident × Globdef F Unit
  | (id,.Gfun f) => (id,.Gfun f)
  | (id,.Gvar v) => (id,.Gvar ⟨(),v.gvar_info,v.gvar_readonly,v.gvar_volatile⟩)

def view (p : Program F Unit) : View F := ⟨p.prog_defs.map viewDef,p.prog_public,p.prog_main⟩

def unview (p : View F) : Program F Unit := ⟨p.prog_defs.map unviewDef,p.prog_public,p.prog_main⟩

theorem unview_view (p : Program F Unit) : unview (view p) = p := by
  have h : unviewDef ∘ viewDef (F := F) = id := by
    funext ⟨i,d⟩
    cases d <;> rfl
  simp only [unview,view,List.map_map,h,List.map_id]

theorem view_injective {p q : Program F Unit} (h : view p = view q) : p = q := by
  rw [← unview_view p,h,unview_view]

/-- No common initializer is used. -/
def Plain (d : LCC.Globdef F (List InitData)) : Prop :=
  ∀ v, d = .Gvar v → v.gvar_init = []

theorem view_plain (p : Program F Unit) : ∀ d ∈ (view p).prog_defs, Plain d.2 := by
  intro d hd
  obtain ⟨⟨i,g⟩,_,rfl⟩ := List.mem_map.mp hd
  cases g <;> intro v e <;> cases e
  rfl

theorem view_unview {p : View F} (h : ∀ d ∈ p.prog_defs, Plain d.2) : view (unview p) = p := by
  have aux : ∀ l : List (Ident × LCC.Globdef F (List InitData)), (∀ d ∈ l, Plain d.2) →
      (l.map unviewDef).map viewDef = l := by
    intro l hl
    induction l with
    | nil => rfl
    | cons d l ih =>
      rw [List.map_cons,List.map_cons,ih (fun x hx => hl x (.tail _ hx))]
      obtain ⟨i,g⟩ := d
      cases g with
      | Gfun => rfl
      | Gvar v =>
        have e : v.gvar_init = [] := hl _ (.head _) v rfl
        cases v
        cases e
        rfl
  simp only [view,unview,aux _ h]

variable [Linker F]

theorem link_plain {p q r : View F} (h : link p q = some r) (hp : ∀ d ∈ p.prog_defs, Plain d.2)
    (hq : ∀ d ∈ q.prog_defs, Plain d.2) : ∀ d ∈ r.prog_defs, Plain d.2 := by
  obtain ⟨_,compat,rfl⟩ := LCC.link_prog_inv p q r h
  rintro ⟨i,g⟩ hd
  have get := PTree.elements_complete _ _ _ hd
  rw [PTree.gcombine _ (by rfl)] at get
  cases e₁ : PTree.get i (LCC.prog_defmap p) with
  | none =>
    rw [e₁] at get
    exact hq _ (LCC.in_prog_defmap get)
  | some g₁ =>
    cases e₂ : PTree.get i (LCC.prog_defmap q) with
    | none =>
      rw [e₁,e₂] at get
      cases get
      exact hp _ (LCC.in_prog_defmap e₁)
    | some g₂ =>
      rw [e₁,e₂] at get
      have h₁ := hp _ (LCC.in_prog_defmap e₁)
      have h₂ := hq _ (LCC.in_prog_defmap e₂)
      change LCC.link_def g₁ g₂ = some g at get
      rintro v rfl
      cases g₁ with
      | Gfun f =>
        cases g₂ with
        | Gvar => cases get
        | Gfun f' =>
          simp only [LCC.link_def,Option.map_eq_some_iff] at get
          obtain ⟨_,_,e⟩ := get
          cases e
      | Gvar v₁ =>
        cases g₂ with
        | Gfun => cases get
        | Gvar v₂ =>
          have h₁ := h₁ v₁ rfl
          have h₂ := h₂ v₂ rfl
          simp only [LCC.link_def,Option.map_eq_some_iff] at get
          obtain ⟨w,lk,e⟩ := get
          cases e
          change LCC.link_vardef v₁ v₂ = some v at lk
          unfold LCC.link_vardef at lk
          rw [h₁,h₂] at lk
          split at lk <;> try contradiction
          rw [show link ([] : List LCC.InitData) [] = some [] from rfl] at lk
          dsimp only at lk
          split at lk <;> cases lk
          rfl

/-- Linking of ARM programs is the common program linker on their views. -/
instance linker : Linker (Program F Unit) where
  link p q := (link (view p) (view q)).map unview
  linkorder p q := linkorder (view p) (view q)
  linkorder_refl _ := linkorder_refl _
  linkorder_trans := linkorder_trans
  link_linkorder := by
    intro p q r h
    obtain ⟨s,hs,rfl⟩ := Option.map_eq_some_iff.mp h
    rw [view_unview (link_plain hs (view_plain p) (view_plain q))]
    exact link_linkorder hs

theorem link_view {p q r : Program F Unit} :
    link p q = some r ↔ link (view p) (view q) = some (view r) := by
  change (link (view p) (view q)).map unview = some r ↔ _
  constructor
  · intro h
    obtain ⟨s,hs,rfl⟩ := Option.map_eq_some_iff.mp h
    rw [view_unview (link_plain hs (view_plain p) (view_plain q)),hs]
  · intro h
    rw [h,Option.map_some,unview_view]

end Program

/-! ## Translations that treat every definition alone -/

section Translation

variable {A B : Type}

def transformDef (f : A → Res B) : Ident × Globdef A Unit → Res (Ident × Globdef B Unit)
  | (id,.Gfun g) =>
    match f g with
    | .ok tg => .ok (id,.Gfun tg)
    | .error m => .error (.MSG "In function " :: .CTX id :: .MSG ": " :: m)
  | (id,.Gvar v) => .ok (id,.Gvar v)

def transform (f : A → Res B) (p : Program A Unit) : Res (Program B Unit) := do
  let gl ← Res.mmap (transformDef f) p.prog_defs
  return ⟨gl,p.prog_public,p.prog_main⟩

private theorem transform_defs (f : A → Res B) (l : List (Ident × Globdef A Unit)) :
    LCC.transf_globdefs (fun _ x => f x) (fun _ (v : List InitData) => .ok v) (l.map Program.viewDef) =
      Res.bind (Res.mmap (transformDef f) l) (fun tl => .ok (tl.map Program.viewDef)) := by
  induction l with
  | nil => rfl
  | cons d l ih =>
    obtain ⟨i,g⟩ := d
    cases g with
    | Gfun x =>
      simp only [List.map_cons,Program.viewDef,LCC.transf_globdefs,Res.mmap,transformDef]
      cases f x with
      | error => rfl
      | ok y =>
        simp only [ih,Res.bind_def,Res.bind,Res.pure_def]
        cases Res.mmap (transformDef f) l <;> rfl
    | Gvar v =>
      simp only [List.map_cons,Program.viewDef,LCC.transf_globdefs,LCC.transf_globvar,Res.mmap,
        transformDef,ih,Res.bind_def,Res.bind,Res.pure_def]
      cases Res.mmap (transformDef f) l <;> rfl

theorem transform_view (f : A → Res B) (p : Program A Unit) :
    LCC.transform_partial_program f p.view = Res.bind (transform f p) (fun q => .ok q.view) := by
  simp only [LCC.transform_partial_program,LCC.transform_partial_program2,Program.view,transform_defs,
    transform,Res.bind_def,Res.pure_def]
  cases Res.mmap (transformDef f) p.prog_defs <;> rfl

theorem transform_ok (f : A → Res B) {p : Program A Unit} {q : Program B Unit} :
    transform f p = .ok q ↔ LCC.transform_partial_program f p.view = .ok q.view := by
  rw [transform_view]
  cases h : transform f p with
  | error => simp [Res.bind]
  | ok r =>
    simp only [Res.bind,Res.ok.injEq]
    exact ⟨congrArg _,Program.view_injective⟩

private theorem matched_defs {V : Type} [Linker A] [Linker V] (f : A → Res B) (p : LCC.Program A V)
    {xs : List (Ident × LCC.Globdef A V)} {ys : List (Ident × LCC.Globdef B V)}
    (h : ListForall2 (LCC.match_ident_globdef (fun _ x y => f x = .ok y) Eq p) xs ys) :
    LCC.transf_globdefs (fun _ x => f x) (fun _ (v : V) => .ok v) xs = .ok ys := by
  induction h with
  | nil => rfl
  | @cons x y xs ys head _ ih =>
    rcases x with ⟨i,g⟩
    rcases y with ⟨i',g'⟩
    obtain ⟨rfl,head⟩ : i = i' ∧ LCC.match_globdef (fun _ x y => f x = .ok y) Eq p g g' := head
    cases head with
    | fun_def _ translated =>
      simp only [LCC.transf_globdefs,translated,ih,Res.bind_def,Res.bind,Res.pure_def]
    | var_def preserved =>
      cases preserved with
      | intro eq =>
        cases eq
        simp only [LCC.transf_globdefs,LCC.transf_globvar,ih,Res.bind_def,Res.bind,Res.pure_def]

private theorem matched_translation {V : Type} [Linker A] [Linker V] (f : A → Res B)
    {p : LCC.Program A V} {q : LCC.Program B V}
    (h : LCC.match_program (fun _ x y => f x = .ok y) Eq p q) :
    LCC.transform_partial_program f p = .ok q := by
  obtain ⟨defs,entry,publicEq⟩ := h
  simp only [LCC.transform_partial_program,LCC.transform_partial_program2,matched_defs f p defs,
    Res.bind_def,Res.bind,Res.pure_def,← publicEq,← entry]

/-- Linking the outputs of a pass that translates each internal function
    alone succeeds whenever the inputs link, and gives the translation of
    the linked input. -/
instance transform_link (f : A → Res B) :
    TransfLink (fun (p : Program (LCC.Fundef A) Unit) (q : Program (LCC.Fundef B) Unit) =>
      transform (transf_partial_fundef f) p = .ok q) where
  transf_link := by
    intro p₁ p₂ q₁ q₂ p linked h₁ h₂
    have m₁ := LCC.match_transform_partial_program _ _ _ ((transform_ok _).mp h₁)
    have m₂ := LCC.match_transform_partial_program _ _ _ ((transform_ok _).mp h₂)
    obtain ⟨tq,lt,mq⟩ := (LCC.TransfPartialLink (V := List InitData) f).transf_link
      (Program.link_view.mp linked) m₁ m₂
    have tr := matched_translation _ mq
    rw [transform_view] at tr
    cases e : transform (transf_partial_fundef f) p with
    | error => rw [e] at tr; cases tr
    | ok q =>
      rw [e] at tr
      cases tr
      exact ⟨q,Program.link_view.mpr lt,rfl⟩

end Translation

end LCC.ARM
