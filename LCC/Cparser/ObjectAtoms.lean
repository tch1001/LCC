/-
  The atoms of tags and fields are a choice (`Names.tag`, `Names.atom`).
  This file proves that the choice does not matter: a renaming of the
  atoms of structures, unions and fields keeps sizes, layouts, operators
  and so the results of a unit.
-/
import LCC.Cparser.ObjectProgram

set_option linter.unusedSectionVars false

namespace LCC.Cparser.CSemantics.Objects
open Ctypes (composite composite_env access_mode type_is_volatile sizeof alignof)

/-! ## Types with other atoms -/

mutual
/-- Rename the atoms of structures and unions. -/
def recolor (σ : Ident → Ident) : Ctypes.type → Ctypes.type
  | .Tpointer t a => .Tpointer (recolor σ t) a
  | .Tarray t n a => .Tarray (recolor σ t) n a
  | .Tfunction ts r cc => .Tfunction (recolorList σ ts) (recolor σ r) cc
  | .Tstruct i a => .Tstruct (σ i) a
  | .Tunion i a => .Tunion (σ i) a
  | .Tvoid => .Tvoid
  | .Tint s g a => .Tint s g a
  | .Tlong g a => .Tlong g a
  | .Tfloat s a => .Tfloat s a

def recolorList (σ : Ident → Ident) : List Ctypes.type → List Ctypes.type
  | [] => []
  | t :: ts => recolor σ t :: recolorList σ ts
end

/-- Two choices of atoms: `σ` renames the tags, and `a` and `b` name the fields. -/
structure Recoloring (σ : Ident → Ident) (a b : String → Ident) : Prop where
  tags : ∀ {i j}, σ i = σ j → i = j
  left : ∀ {f g}, a f = a g → f = g
  right : ∀ {f g}, b f = b g → f = g

variable {σ : Ident → Ident} {a b : String → Ident}

mutual
theorem recolor_inj (h : Recoloring σ a b) : ∀ {t u}, recolor σ t = recolor σ u → t = u
  | t, u, e => by
      cases t <;> cases u <;> simp only [recolor, reduceCtorEq] at e <;>
        simp only [Ctypes.type.Tpointer.injEq, Ctypes.type.Tarray.injEq,
          Ctypes.type.Tfunction.injEq, Ctypes.type.Tstruct.injEq, Ctypes.type.Tunion.injEq,
          Ctypes.type.Tint.injEq, Ctypes.type.Tlong.injEq, Ctypes.type.Tfloat.injEq] at e ⊢
      · exact e
      · exact e
      · exact e
      · exact ⟨recolor_inj h e.1, e.2⟩
      · exact ⟨recolor_inj h e.1, e.2⟩
      · exact ⟨recolorList_inj h e.1, recolor_inj h e.2.1, e.2.2⟩
      · exact ⟨h.tags e.1, e.2⟩
      · exact ⟨h.tags e.1, e.2⟩

theorem recolorList_inj (h : Recoloring σ a b) : ∀ {t u}, recolorList σ t = recolorList σ u → t = u
  | [], [], _ => rfl
  | [], _ :: _, e => by simp [recolorList] at e
  | _ :: _, [], e => by simp [recolorList] at e
  | t :: ts, u :: us, e => by
      simp only [recolorList, List.cons.injEq] at e
      rw [recolor_inj h e.1, recolorList_inj h e.2]
end

theorem recolor_beq (h : Recoloring σ a b) (t u : Ctypes.type) :
    (recolor σ t == recolor σ u) = (t == u) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  exact ⟨recolor_inj h, congrArg _⟩

theorem recolor_attr (t : Ctypes.type) : Ctypes.attr_of_type (recolor σ t) = Ctypes.attr_of_type t := by
  cases t <;> rfl

theorem recolor_mode (t : Ctypes.type) : access_mode (recolor σ t) = access_mode t := by
  cases t <;> rfl

theorem recolor_volatile (t : Ctypes.type) : type_is_volatile (recolor σ t) = type_is_volatile t := by
  simp only [type_is_volatile, recolor_mode, recolor_attr]

theorem recolor_typeconv (t : Ctypes.type) :
    Ctypes.typeconv (recolor σ t) = recolor σ (Ctypes.typeconv t) := by
  cases t with
  | Tint s g x => cases s <;> rfl
  | _ => rfl

theorem recolor_member_type {t : Ctypes.type} {sz : Ctypes.intsize} {sg : Ctypes.signedness} {n : Int} :
    recolor σ t = memberType sz sg n ↔ t = memberType sz sg n := by
  cases t <;> simp [recolor, memberType]

theorem recolor_void (h : Recoloring σ a b) (t : Ctypes.type) :
    (recolor σ t == .Tvoid) = (t == .Tvoid) := recolor_beq h t .Tvoid

/-! ## Layout -/

inductive MemberRel (σ : Ident → Ident) (a b : String → Ident) : Ctypes.member → Ctypes.member → Prop where
  | plain (f : String) (t : Ctypes.type) :
      MemberRel σ a b (.Member_plain (a f) t) (.Member_plain (b f) (recolor σ t))
  | bits (f : String) (sz : Ctypes.intsize) (sg : Ctypes.signedness) (x : Ctypes.attr) (n : Int) (p : Bool) :
      MemberRel σ a b (.Member_bitfield (a f) sz sg x n p) (.Member_bitfield (b f) sz sg x n p)

/-- The same structure with other atoms. -/
structure CompositeRel (σ : Ident → Ident) (a b : String → Ident) (c d : composite) : Prop where
  size : d.co_sizeof = c.co_sizeof
  align : d.co_alignof = c.co_alignof
  members : ListForall2 (MemberRel σ a b) c.co_members d.co_members

inductive OptRel {α β : Type} (r : α → β → Prop) : Option α → Option β → Prop where
  | none : OptRel r none none
  | some {x y} : r x y → OptRel r (some x) (some y)

def EnvRel (σ : Ident → Ident) (a b : String → Ident) (e e' : composite_env) : Prop :=
  ∀ i, OptRel (CompositeRel σ a b) (PTree.get i e) (PTree.get (σ i) e')

variable {e e' : composite_env}

theorem EnvRel.get (h : EnvRel σ a b e e') (i : Ident) :
    (PTree.get i e = none ∧ PTree.get (σ i) e' = none) ∨
      ∃ c d, PTree.get i e = some c ∧ PTree.get (σ i) e' = some d ∧ CompositeRel σ a b c d := by
  have := h i
  revert this
  generalize PTree.get i e = x
  generalize PTree.get (σ i) e' = y
  rintro (_ | h)
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr ⟨_, _, rfl, rfl, h⟩

theorem recolor_sizeof (h : EnvRel σ a b e e') : ∀ t, sizeof e' (recolor σ t) = sizeof e t
  | .Tarray t n x => by simp only [recolor, sizeof, recolor_sizeof h t]
  | .Tstruct i x | .Tunion i x => by
      simp only [recolor, sizeof]
      rcases h.get i with ⟨h₁, h₂⟩ | ⟨c, d, h₁, h₂, h⟩ <;> simp only [h₁, h₂]
      exact h.size
  | .Tint s g x => by cases s <;> rfl
  | .Tfloat s x => by cases s <;> rfl
  | .Tvoid | .Tlong .. | .Tpointer .. | .Tfunction .. => rfl

theorem recolor_alignof (h : EnvRel σ a b e e') : ∀ t, alignof e' (recolor σ t) = alignof e t
  | .Tarray t n x => by
      rw [recolor, alignof, alignof]
      simp only [recolor_alignof h t, Ctypes.attr_of_type]
  | .Tstruct i x | .Tunion i x => by
      rw [recolor, alignof, alignof]
      simp only [Ctypes.attr_of_type]
      rcases h.get i with ⟨h₁, h₂⟩ | ⟨c, d, h₁, h₂, h⟩ <;> simp only [h₁, h₂]
      simp only [h.align]
  | .Tint s g x => by cases s <;> simp only [recolor, alignof]
  | .Tfloat s x => by cases s <;> simp only [recolor, alignof]
  | .Tvoid | .Tlong .. | .Tpointer .. | .Tfunction .. => by
      simp only [recolor, alignof, Ctypes.attr_of_type]

theorem recolor_blockcopy (h : EnvRel σ a b e e') :
    ∀ t, Ctypes.alignof_blockcopy e' (recolor σ t) = Ctypes.alignof_blockcopy e t
  | .Tarray t n x => by simp only [recolor, Ctypes.alignof_blockcopy, recolor_blockcopy h t]
  | .Tstruct i x | .Tunion i x => by
      simp only [recolor, Ctypes.alignof_blockcopy]
      rcases h.get i with ⟨h₁, h₂⟩ | ⟨c, d, h₁, h₂, h⟩ <;> simp only [h₁, h₂]
      simp only [h.align]
  | .Tint s g x => by cases s <;> rfl
  | .Tfloat s x => by cases s <;> rfl
  | .Tvoid | .Tlong .. | .Tpointer .. | .Tfunction .. => rfl

theorem recolor_next (h : EnvRel σ a b e e') {m n : Ctypes.member} (hm : MemberRel σ a b m n) (p : Int) :
    Ctypes.next_field e' p n = Ctypes.next_field e p m := by
  cases hm <;> simp only [Ctypes.next_field, Ctypes.bitalignof, Ctypes.bitsizeof, recolor_alignof h, recolor_sizeof h]

theorem recolor_layout (h : EnvRel σ a b e e') {m n : Ctypes.member} (hm : MemberRel σ a b m n) (p : Int) :
    Ctypes.layout_field e' p n = Ctypes.layout_field e p m := by
  cases hm <;> simp only [Ctypes.layout_field, Ctypes.bitalignof, recolor_alignof h]

/-- Results that agree up to the text of errors. -/
def Oks {α : Type} (x y : Res α) : Prop := ∀ r, x = .ok r ↔ y = .ok r

theorem Oks.refl {α : Type} (x : Res α) : Oks x x := fun _ => .rfl

theorem Oks.errors {α : Type} {x y : Errmsg} : Oks (.error x : Res α) (.error y) := by
  intro r; constructor <;> (intro h; cases h)

theorem member_name (hr : Recoloring σ a b) {m n : Ctypes.member} (hm : MemberRel σ a b m n) (f : String) :
    b f = Ctypes.name_member n ↔ a f = Ctypes.name_member m := by
  cases hm with
  | plain g | bits g => exact ⟨fun h => congrArg a (hr.right h), fun h => congrArg b (hr.left h)⟩

theorem recolor_offset (hr : Recoloring σ a b) (h : EnvRel σ a b e e') (f : String)
    {ms ns : List Ctypes.member} (hm : ListForall2 (MemberRel σ a b) ms ns) : ∀ p,
    Oks (Ctypes.field_offset_rec e (a f) ms p) (Ctypes.field_offset_rec e' (b f) ns p) := by
  induction hm with
  | nil => exact fun p => .errors
  | cons hd _ ih =>
    intro p
    simp only [Ctypes.field_offset_rec, member_name hr hd, recolor_next h hd, recolor_layout h hd]
    split
    · exact .refl _
    · exact ih _

theorem recolor_union_offset (hr : Recoloring σ a b) (h : EnvRel σ a b e e') (f : String)
    {ms ns : List Ctypes.member} (hm : ListForall2 (MemberRel σ a b) ms ns) :
    Oks (Ctypes.union_field_offset e (a f) ms) (Ctypes.union_field_offset e' (b f) ns) := by
  induction hm with
  | nil => exact .errors
  | cons hd _ ih =>
    simp only [Ctypes.union_field_offset, member_name hr hd, recolor_layout h hd]
    split
    · exact .refl _
    · exact ih

/-! ## Operators -/

section
variable (v w : Val) (s t : Ctypes.type) (m : Mem)

theorem recolor_cast (hr : Recoloring σ a b) :
    Cop.sem_cast v (recolor σ s) (recolor σ t) m = Cop.sem_cast v s t m := by
  have hi : ∀ i j, (σ i = σ j) ↔ i = j := fun i j => ⟨hr.tags, congrArg σ⟩
  cases s <;> cases t <;> first
    | rfl
    | (simp only [recolor, Cop.sem_cast, Cop.classify_cast, hi]; done)
    | (rename_i x _ _ _ _; cases x <;> rfl)
    | (rename_i x _ _ _ _ _; cases x <;> rfl)

theorem recolor_bool : Cop.bool_val v (recolor σ t) m = Cop.bool_val v t m := by
  unfold Cop.bool_val Cop.classify_bool
  rw [recolor_typeconv]
  cases Ctypes.typeconv t <;> rfl

theorem recolor_unary (op : Cop.unary_operation) :
    Cop.sem_unary_operation op v (recolor σ t) m = Cop.sem_unary_operation op v t m := by
  cases op <;> simp only [Cop.sem_unary_operation, Cop.sem_notbool, recolor_bool] <;>
    cases t <;> rfl

theorem recolor_binarith (hr : Recoloring σ a b) (f g h i) :
    Cop.sem_binarith f g h i v (recolor σ s) w (recolor σ t) m = Cop.sem_binarith f g h i v s w t m := by
  have hc : Cop.classify_binarith (recolor σ s) (recolor σ t) = Cop.classify_binarith s t := by
    cases s with
    | Tint z g x => cases z <;> cases g <;> (cases t with
      | Tint z g x => cases z <;> cases g <;> rfl
      | Tfloat z x => cases z <;> rfl
      | _ => rfl)
    | Tlong g x => cases g <;> (cases t with
      | Tint z g x => cases z <;> cases g <;> rfl
      | Tlong g x => cases g <;> rfl
      | Tfloat z x => cases z <;> rfl
      | _ => rfl)
    | Tfloat z x => cases z <;> (cases t with
      | Tint z g x => cases z <;> cases g <;> rfl
      | Tfloat z x => cases z <;> rfl
      | _ => rfl)
    | _ => cases t <;> rfl
  have ht : ∀ c, Cop.binarith_type c = recolor σ (Cop.binarith_type c) := fun c => by cases c <;> rfl
  have hv : ∀ u r c, Cop.sem_cast u (recolor σ r) (Cop.binarith_type c) m =
      Cop.sem_cast u r (Cop.binarith_type c) m := fun u r c => by
    have := recolor_cast u r (Cop.binarith_type c) m hr
    rwa [← ht] at this
  simp only [Cop.sem_binarith, hc, hv]

theorem recolor_add (hr : Recoloring σ a b) (h : EnvRel σ a b e e') :
    Cop.sem_add e' v (recolor σ s) w (recolor σ t) m = Cop.sem_add e v s w t m := by
  unfold Cop.sem_add Cop.classify_add
  rw [recolor_typeconv, recolor_typeconv]
  cases Ctypes.typeconv s <;> cases Ctypes.typeconv t <;> first
    | exact recolor_binarith v w s t m hr ..
    | simp only [recolor, Cop.sem_add_ptr_int, Cop.sem_add_ptr_long, recolor_sizeof h]

theorem recolor_sub (hr : Recoloring σ a b) (h : EnvRel σ a b e e') :
    Cop.sem_sub e' v (recolor σ s) w (recolor σ t) m = Cop.sem_sub e v s w t m := by
  unfold Cop.sem_sub Cop.classify_sub
  rw [recolor_typeconv, recolor_typeconv]
  cases Ctypes.typeconv s <;> cases Ctypes.typeconv t <;> first
    | exact recolor_binarith v w s t m hr ..
    | simp only [recolor, recolor_sizeof h]

theorem recolor_shift (f g) :
    Cop.sem_shift f g v (recolor σ s) w (recolor σ t) = Cop.sem_shift f g v s w t := by
  unfold Cop.sem_shift Cop.classify_shift
  rw [recolor_typeconv, recolor_typeconv]
  cases Ctypes.typeconv s with
  | Tint z g x => cases z <;> cases g <;> cases Ctypes.typeconv t <;> rfl
  | _ => cases Ctypes.typeconv t <;> rfl

theorem recolor_cmp (hr : Recoloring σ a b) (c : Comparison) :
    Cop.sem_cmp c v (recolor σ s) w (recolor σ t) m = Cop.sem_cmp c v s w t m := by
  unfold Cop.sem_cmp Cop.classify_cmp
  rw [recolor_typeconv, recolor_typeconv]
  cases Ctypes.typeconv s <;> cases Ctypes.typeconv t <;> first
    | exact recolor_binarith v w s t m hr ..
    | rfl

theorem recolor_binary (hr : Recoloring σ a b) (h : EnvRel σ a b e e') (op : Cop.binary_operation) :
    Cop.sem_binary_operation e' op v (recolor σ s) w (recolor σ t) m =
      Cop.sem_binary_operation e op v s w t m := by
  cases op <;> first
    | exact recolor_binarith v w s t m hr ..
    | exact recolor_add v w s t m hr h
    | exact recolor_sub v w s t m hr h
    | exact recolor_shift v w s t ..
    | exact recolor_cmp v w s t m hr _

theorem recolor_incrdecr (hr : Recoloring σ a b) (h : EnvRel σ a b e e') (d : Cop.incr_or_decr) :
    Cop.sem_incrdecr e' d v (recolor σ t) m = Cop.sem_incrdecr e d v t m := by
  cases d
  · exact recolor_add v _ t Ctypes.type_int32s m hr h
  · exact recolor_sub v _ t Ctypes.type_int32s m hr h

theorem recolor_incrdecr_type : Cop.incrdecr_type (recolor σ t) = recolor σ (Cop.incrdecr_type t) := by
  unfold Cop.incrdecr_type
  rw [recolor_typeconv]
  cases Ctypes.typeconv t <;> rfl

theorem recolor_switch : Cop.classify_switch (recolor σ t) = Cop.classify_switch t := by
  cases t <;> rfl

theorem recolor_switch_arg : Cop.sem_switch_arg v (recolor σ t) = Cop.sem_switch_arg v t := by
  simp only [Cop.sem_switch_arg, recolor_switch]

end

/-! ## Operators on operands -/

structure CompositesRel (σ : Ident → Ident) (a b : String → Ident) (K K' : Composites) : Prop where
  env : EnvRel σ a b K.env K'.env
  left : K.atom = a
  right : K'.atom = b

section
variable {K K' : Composites} (hr : Recoloring σ a b) (hK : CompositesRel σ a b K K')
include hK in
theorem recolor_size (t : Ctypes.type) : K'.size (recolor σ t) = K.size t := recolor_sizeof hK.env t

include hr hK

theorem recolor_fetch (t : Ctypes.type) (m : Mem) (i : Item) :
    fetch K' (recolor σ t) m i = fetch K t m i := by
  unfold fetch
  simp only [recolor_member_type, recolor_mode, recolor_volatile, recolor_size hK]

theorem recolor_assign (t : Ctypes.type) (c : Block) (o : Ptrofs) (v : Val) (m : Mem) :
    assign K' (recolor σ t) c o v m = assign K t c o v m := by
  unfold assign
  simp only [recolor_mode, recolor_volatile, recolor_size hK, recolor_blockcopy hK.env]

theorem recolor_store (t : Ctypes.type) (i : Item) (v : Val) (m : Mem) :
    store K' (recolor σ t) i v m = store K t i v m := by
  unfold store
  simp only [recolor_assign hr hK]

omit hr hK in
theorem recolor_item (t : Ctypes.type) (i : Item) : i.type (recolor σ t) = recolor σ (i.type t) := by
  cases i <;> rfl

theorem recolor_load (t : Ctypes.type) (r : Option (Out Item)) :
    load K' (recolor σ t) r = load K t r := by
  simp only [load, recolor_fetch hr hK]

omit hr hK in
theorem recolor_look (t : Ctypes.type) (v : Val) : look (recolor σ t) v = look t v := by
  simp only [look, recolor_mode]

omit hr hK in
theorem recolor_use (t : Ctypes.type) (o : Out Val) : use (recolor σ t) o = use t o := by
  simp only [use, recolor_look]

theorem recolor_rvalue (t : Ctypes.type) (r : Option (Out Item)) :
    rvalue K' (recolor σ t) r = rvalue K t r := by
  have e : use (recolor σ t) = use t := funext (recolor_use t)
  simp only [rvalue, recolor_load hr hK, e]

theorem recolor_stepped (d : Cop.incr_or_decr) (v : Val) (t : Ctypes.type) (m : Mem) :
    stepped K' d v (recolor σ t) m = stepped K d v t m := by
  simp only [stepped, recolor_incrdecr _ _ _ hr hK.env, recolor_incrdecr_type, recolor_cast _ _ _ _ hr]

theorem recolor_member (f : String) (t : Ctypes.type) (c : Block) (o : Ptrofs) :
    member K' f (recolor σ t) c o = member K f t c o := by
  have key : ∀ {x y : Res (Int × Ctypes.bitfield)}, Oks x y →
      (match y with
        | .ok (d, .Full) => some (Item.place c (POfs.add o (POfs.repr d)))
        | .ok (d, .Bits sz sg pos width) => some (.bits c (POfs.add o (POfs.repr d)) sz sg pos width)
        | _ => none) =
      (match x with
        | .ok (d, .Full) => some (Item.place c (POfs.add o (POfs.repr d)))
        | .ok (d, .Bits sz sg pos width) => some (.bits c (POfs.add o (POfs.repr d)) sz sg pos width)
        | _ => none) := by
    intro x y h
    cases x with
    | ok r => rw [(h r).mp rfl]
    | error _ =>
      cases y with
      | ok r => exact absurd ((h r).mpr rfl) (by simp)
      | error _ => rfl
  cases t with
  | Tstruct i x =>
    simp only [member, recolor]
    rcases hK.env.get i with ⟨h₁, h₂⟩ | ⟨p, q, h₁, h₂, h⟩ <;> rw [h₁, h₂]
    · rfl
    · simp only [Option.bind_eq_bind, Option.bind_some, hK.left, hK.right]
      exact key (recolor_offset hr hK.env f h.members 0)
  | Tunion i x =>
    simp only [member, recolor]
    rcases hK.env.get i with ⟨h₁, h₂⟩ | ⟨p, q, h₁, h₂, h⟩ <;> rw [h₁, h₂]
    · rfl
    · simp only [Option.bind_eq_bind, Option.bind_some, hK.left, hK.right]
      exact key (recolor_union_offset hr hK.env f h.members)
  | _ => rfl

theorem recolor_evalUnary (op : C.unary_operator) (t : Ctypes.type) (r : Option (Out Item)) :
    evalUnary K' op (recolor σ t) r = evalUnary K op t r := by
  unfold evalUnary
  split
  · simp only [recolor_load hr hK]
  · rfl
  · simp only [recolor_member hr hK]
  · simp only [recolor_load hr hK, recolor_typeconv]
    cases Ctypes.typeconv t <;> simp only [recolor, recolor_member hr hK]
  · simp only [recolor_load hr hK, recolor_rvalue hr hK, recolor_unary, recolor_fetch hr hK, recolor_stepped hr hK,
      recolor_store hr hK]

theorem recolor_evalSecond (t : Ctypes.type) (X : Log) (r : Option (Out Item)) :
    evalSecond K' (recolor σ t) X r = evalSecond K t X r := by
  simp only [evalSecond, recolor_rvalue hr hK, recolor_bool]

theorem recolor_evalBinary (op : C.binary_operator) (s t : Ctypes.type) (u : Option Ctypes.type)
    (l : Option (Out Item)) (r : Mem → Option (Out Item)) :
    evalBinary K' op (recolor σ s) (recolor σ t) (u.map (recolor σ)) l r = evalBinary K op s t u l r := by
  have hb := fun o v w m => recolor_binary (σ := σ) v w s t m hr hK.env o
  unfold evalBinary
  split
  · simp only [recolor_load hr hK, recolor_rvalue hr hK]
    have : ∀ v w m, Cop.sem_binary_operation K'.env .Oadd v (recolor σ s) w (recolor σ t) m =
      Cop.sem_binary_operation K.env .Oadd v s w t m := fun v w m => hb _ v w m
    simp only [this]
  · cases Scalars.binary op <;> cases u <;>
      simp only [recolor_load hr hK, recolor_rvalue hr hK, hb, recolor_evalSecond hr hK, recolor_bool, recolor_fetch hr hK,
        recolor_item, recolor_cast _ _ _ _ hr, recolor_store hr hK, Option.map_none, Option.map_some,
        Option.bind_eq_bind, Option.bind_none, Option.bind_some]

omit hr hK in
theorem recolor_isBool (t : Ctypes.type) : isBool (recolor σ t) = isBool t := by cases t <;> rfl

theorem recolor_operand (s t : Ctypes.type) (r : Option (Out Item)) :
    operand K' (recolor σ s) (recolor σ t) r = operand K s t r := by
  simp only [operand, recolor_isBool, recolor_load hr hK, recolor_rvalue hr hK]

theorem recolor_converted (s t : Ctypes.type) (r : Option (Out Item)) :
    converted K' (recolor σ s) (recolor σ t) r = converted K s t r := by
  simp only [converted, recolor_operand hr hK, recolor_cast _ _ _ _ hr]

theorem recolor_evalConditional (q s t u : Ctypes.type) (c : Option (Out Item))
    (x y : Mem → Option (Out Item)) :
    evalConditional K' (recolor σ q) (recolor σ s) (recolor σ t) (recolor σ u) c x y =
      evalConditional K q s t u c x y := by
  simp only [evalConditional, recolor_rvalue hr hK, recolor_bool, recolor_converted hr hK]

/-- Oracles for the two choices. -/
def OracleEq (σ : Ident → Ident) (φ ψ : Oracle) : Prop :=
  ∀ b t vs m, ψ b (recolor σ t) vs m = φ b t vs m

omit hr hK in
theorem recolor_fun (t : Ctypes.type) : Cop.classify_fun (recolor σ t) =
    match Cop.classify_fun t with
    | .fun_case_f ts r cc => .fun_case_f (recolorList σ ts) (recolor σ r) cc
    | .fun_default => .fun_default := by
  cases t with
  | Tpointer t x => cases t <;> rfl
  | _ => rfl

theorem recolor_evalCall {φ ψ : Oracle} (hφ : OracleEq σ φ ψ) (t : Ctypes.type)
    (f : Option (Out Item)) {x y : Mem → List Ctypes.type → Option (Out (List Val))}
    (ha : ∀ m ts, y m (recolorList σ ts) = x m ts) :
    evalCall K' ψ (recolor σ t) f y = evalCall K φ t f x := by
  have hψ : ∀ b ts r cc vs m, ψ b (.Tfunction (recolorList σ ts) (recolor σ r) cc) vs m =
      φ b (.Tfunction ts r cc) vs m := fun b ts r cc => hφ b (.Tfunction ts r cc)
  simp only [evalCall, recolor_load hr hK, recolor_fun]
  cases Cop.classify_fun t <;> simp only [ha, hψ]

end

/-! ## Names -/

/-- The same typedef with other atoms. -/
def Alias.recolor (σ : Ident → Ident) (A : Alias) : Alias := { A with type := Objects.recolor σ A.type }

/-- The names of the same declarations for two choices of atoms. -/
structure NamesRel (σ : Ident → Ident) (a b : String → Ident) (N N' : Names) : Prop where
  comps : CompositesRel σ a b N.toComposites N'.toComposites
  tag : ∀ n, N'.tag n = σ (N.tag n)
  types : ∀ n, N'.types.lookup n = (N.types.lookup n).map (Alias.recolor σ)
  zeros : ∀ n, N'.zeros.lookup n = N.zeros.lookup n
  volatiles : N'.volatiles = N.volatiles
  enums : N'.enums = N.enums

section
theorem recolor_aligned (x : C.attributes) (t : Ctypes.type) :
    recolor σ (aligned x t) = aligned x (recolor σ t) := by
  unfold aligned
  split
  · cases t <;> rfl
  · rfl

variable {N N' : Names} (hr : Recoloring σ a b) (hN : NamesRel σ a b N N')

section
include hN

omit hN in
theorem recolor_kind (k : C.ikind) : recolor σ (Scalars.kindType k) = Scalars.kindType k := by
  cases k <;> rfl

mutual
theorem NamesRel.type : ∀ t : C.typ, N'.type t = (N.type t).map (recolor σ)
  | .TVoid _ => rfl
  | .TInt k x => by simp only [Names.type]; split <;> simp [recolor_aligned, recolor_kind]
  | .TEnum _ x => by simp only [Names.type]; split <;> simp [recolor_aligned, recolor_kind]
  | .TFloat .FFloat x | .TFloat .FDouble x => by simp only [Names.type]; split <;> simp [recolor_aligned, recolor]
  | .TFloat .FLongDouble x | .TFloat .FFloat16 x => rfl
  | .TPtr t x => by
      simp only [Names.type, NamesRel.type t]
      cases (guard (plainAttr x = true) : Option Unit) <;> cases N.type t <;> simp [recolor_aligned, recolor]
  | .TArray t (some n) x => by
      simp only [Names.type, NamesRel.type t]
      cases (guard (plainAttr x = true) : Option Unit) <;> cases N.type t <;> simp [recolor_aligned, recolor]
  | .TArray t none x => by
      simp only [Names.type, NamesRel.type t]
      cases (guard (plainAttr x = true) : Option Unit) <;> cases N.type t <;> simp [recolor_aligned, recolor]
  | .TFun r (some ps) v x => by
      simp only [Names.type, NamesRel.type r, NamesRel.params ps]
      cases (guard (x.all hint = true) : Option Unit) <;> cases N.params ps <;> cases N.type r <;> simp [recolor]
  | .TFun r none _ x => by
      simp only [Names.type, NamesRel.type r]
      cases (guard (x.all hint = true) : Option Unit) <;> cases N.type r <;> simp [recolor, recolorList]
  | .TNamed id x => by
      simp only [Names.type, hN.types]
      cases (guard ((plainAttr x && (alignment x).isNone) = true) : Option Unit) <;> cases N.types.lookup id.stamp <;> simp [Alias.recolor]
  | .TStruct id x | .TUnion id x => by simp only [Names.type]; split <;> simp [recolor_aligned, recolor, hN.tag]

theorem NamesRel.params : ∀ ps, N'.params ps = (N.params ps).map (recolorList σ)
  | [] => rfl
  | (_, t) :: ps => by
      simp only [Names.params, NamesRel.type t, NamesRel.params ps]
      cases N.type t <;> cases N.params ps <;> simp [recolorList]
end

theorem NamesRel.unroll (t : C.typ) : N'.unroll t = N.unroll t := by
  cases t with
  | TNamed id x =>
      simp only [Names.unroll, hN.types]
      cases N.types.lookup id.stamp <;> rfl
  | _ => rfl

theorem NamesRel.const : ∀ t : C.typ, N'.const t = N.const t
  | .TArray t n x => by simp only [Names.const, NamesRel.const t]
  | .TNamed id x => by
      simp only [Names.const, hN.types]
      cases N.types.lookup id.stamp <;> rfl
  | .TInt .. | .TFloat .. | .TPtr .. | .TStruct .. | .TUnion .. | .TEnum .. | .TVoid _ | .TFun .. => rfl

theorem NamesRel.volatile : ∀ t : C.typ, N'.volatile t = N.volatile t
  | .TArray t n x => by simp only [Names.volatile, NamesRel.volatile t]
  | .TNamed id x => by simp only [Names.volatile, hN.volatiles]
  | .TInt .. | .TFloat .. | .TPtr .. | .TStruct .. | .TUnion .. | .TEnum .. | .TVoid _ | .TFun .. => rfl

theorem NamesRel.zero : ∀ t : C.typ, N'.zero t = N.zero t
  | .TArray t (some n) x => by
      funext path
      simp only [Names.zero, NamesRel.zero t]
  | .TArray t none x => rfl
  | .TNamed id x => by
      funext path
      simp only [Names.zero, hN.types]
      cases N.types.lookup id.stamp <;> rfl
  | .TStruct id x | .TUnion id x => by
      funext path
      simp only [Names.zero, hN.zeros]
  | .TInt .. | .TFloat .. | .TPtr .. | .TEnum .. | .TVoid _ | .TFun .. => rfl

theorem NamesRel.zeroFields (su : C.struct_or_union) (fs : List C.field) :
    N'.zeroFields su fs = N.zeroFields su fs := by
  funext path
  simp only [Names.zeroFields, hN.zero]

theorem NamesRel.carrier (t : C.typ) (n : Int) : N'.carrier t n = N.carrier t n := by
  simp only [Names.carrier, hN.unroll, hN.enums, hN.type]
  split
  · rfl
  · cases N.type t with
    | none => rfl
    | some u => cases u <;> rfl

theorem NamesRel.field (f : C.field) : OptRel (MemberRel σ a b) (field N f) (field N' f) := by
  simp only [Objects.field, hN.type, hN.carrier, hN.comps.left, hN.comps.right]
  split
  · cases (guard ((f.fld_name != "") = true) : Option Unit) with
    | none => exact .none
    | some _ =>
      cases N.type f.fld_typ with
      | none => exact .none
      | some t => exact .some (.plain _ _)
  · cases N.carrier f.fld_typ _ with
    | none => exact .none
    | some x => exact .some (.bits ..)

theorem NamesRel.members : ∀ fs,
    OptRel (ListForall2 (MemberRel σ a b)) (members N fs) (members N' fs)
  | [] => .some .nil
  | f :: fs => by
      simp only [Objects.members]
      have h₁ := hN.field f
      have h₂ := NamesRel.members fs
      revert h₁ h₂
      generalize Objects.field N f = x
      generalize Objects.field N' f = x'
      generalize Objects.members N fs = y
      generalize Objects.members N' fs = y'
      rintro (_ | h₁) (_ | h₂)
      · exact .none
      · exact .none
      · exact .none
      · exact .some (.cons h₁ h₂)

end

/-! ## Adding structures -/

theorem recolor_complete (h : EnvRel σ a b e e') : ∀ t,
    Ctypes.complete_type e' (recolor σ t) = Ctypes.complete_type e t
  | .Tarray t n x => by simp only [recolor, Ctypes.complete_type, recolor_complete h t]
  | .Tstruct i x | .Tunion i x => by
      simp only [recolor, Ctypes.complete_type]
      rcases h.get i with ⟨h₁, h₂⟩ | ⟨c, d, h₁, h₂, _⟩ <;> rw [h₁, h₂] <;> rfl
  | .Tint .. | .Tfloat .. | .Tvoid | .Tlong .. | .Tpointer .. | .Tfunction .. => rfl

section
variable (h : EnvRel σ a b e e') {ms ns : List Ctypes.member} (hm : ListForall2 (MemberRel σ a b) ms ns)
include h hm

theorem recolor_complete_members : Ctypes.complete_members e' ns = Ctypes.complete_members e ms := by
  induction hm with
  | nil => rfl
  | cons hd _ ih =>
    cases hd <;> simp only [Ctypes.complete_members, Ctypes.type_member, recolor_complete h, ih,
      Ctypes.complete_type]

theorem recolor_alignof_composite : Ctypes.alignof_composite e' ns = Ctypes.alignof_composite e ms := by
  induction hm with
  | nil => rfl
  | cons hd _ ih =>
    cases hd with
    | plain => simp only [Ctypes.alignof_composite, Ctypes.member_is_padding, Ctypes.type_member,
        recolor_alignof h, ih]
    | bits _ sz sg x n p =>
      have := recolor_alignof h (.Tint sz (if n < Ctypes.bitsize_intsize sz then .Signed else sg) x)
      simp only [recolor] at this
      simp only [Ctypes.alignof_composite, Ctypes.member_is_padding, Ctypes.type_member, this, ih]

theorem recolor_sizeof_union : Ctypes.sizeof_union e' ns = Ctypes.sizeof_union e ms := by
  induction hm with
  | nil => rfl
  | cons hd _ ih =>
    cases hd with
    | plain => simp only [Ctypes.sizeof_union, Ctypes.type_member, recolor_sizeof h, ih]
    | bits _ sz sg x n p =>
      have := recolor_sizeof h (.Tint sz (if n < Ctypes.bitsize_intsize sz then .Signed else sg) x)
      simp only [recolor] at this
      simp only [Ctypes.sizeof_union, Ctypes.type_member, this, ih]

theorem recolor_bitsizeof_struct : ∀ p,
    Ctypes.bitsizeof_struct e' p ns = Ctypes.bitsizeof_struct e p ms := by
  induction hm with
  | nil => exact fun _ => rfl
  | cons hd _ ih =>
    intro p
    simp only [Ctypes.bitsizeof_struct, recolor_next h hd, ih]

theorem recolor_sizeof_composite (su : Ctypes.struct_or_union) :
    Ctypes.sizeof_composite e' su ns = Ctypes.sizeof_composite e su ms := by
  cases su
  · simp only [Ctypes.sizeof_composite, Ctypes.sizeof_struct, recolor_bitsizeof_struct h hm]
  · simp only [Ctypes.sizeof_composite, recolor_sizeof_union h hm]

include hr in
/-- Defining a structure keeps the relation between the environments. -/
theorem recolor_define (i : Ident) (su : Ctypes.struct_or_union) (x : Ctypes.attr) :
    (∃ m m', Ctypes.add_composite_definitions e [.Composite i su ms x] = .error m ∧
      Ctypes.add_composite_definitions e' [.Composite (σ i) su ns x] = .error m') ∨
    ∃ f f', Ctypes.add_composite_definitions e [.Composite i su ms x] = .ok f ∧
      Ctypes.add_composite_definitions e' [.Composite (σ i) su ns x] = .ok f' ∧ EnvRel σ a b f f' := by
  simp only [Ctypes.add_composite_definitions, Ctypes.composite_of_def]
  rcases h.get i with ⟨h₁, h₂⟩ | ⟨c, d, h₁, h₂, _⟩
  · by_cases hc : Ctypes.complete_members e ms = true
    · rw [h₁, h₂]
      simp only [recolor_complete_members h hm, if_pos hc]
      refine .inr ⟨_, _, rfl, rfl, fun j => ?_⟩
      by_cases hj : j = i
      · subst hj
        rw [PTree.gss, PTree.gss]
        refine .some ⟨?_, ?_, hm⟩
        · simp only [recolor_sizeof_composite h hm, recolor_alignof_composite h hm]
        · simp only [recolor_alignof_composite h hm]
      · rw [PTree.gso _ _ _ _ hj, PTree.gso _ _ _ _ fun e => hj (hr.tags e)]
        exact h j
    · rw [h₁, h₂]
      simp only [recolor_complete_members h hm, if_neg hc]
      exact .inl ⟨_, _, rfl, rfl⟩
  · rw [h₁, h₂]
    exact .inl ⟨_, _, rfl, rfl⟩

end

include hr hN in
theorem NamesRel.add (g : C.globdecl) : OptRel (NamesRel σ a b) (N.add g) (N'.add g) := by
  obtain ⟨g, loc⟩ := g
  cases g with
  | Gtypedef id t =>
      simp only [Names.add, hN.type]
      cases N.type t with
      | none => exact .none
      | some u =>
        refine .some ⟨hN.comps, hN.tag, fun n => ?_, hN.zeros, by
          simp only [hN.volatile, hN.volatiles], hN.enums⟩
        simp only [List.lookup_cons, hN.unroll, hN.const, hN.zero]
        split
        · rfl
        · exact hN.types n
  | Gcompositedef su id x fs =>
      have hm := hN.members fs
      simp only [Names.add]
      cases (guard ((x.all fun a => aligning a || aliasing a) = true) : Option Unit) with
      | none => exact .none
      | some =>
        revert hm
        generalize Objects.members N fs = y
        generalize Objects.members N' fs = z
        rintro (_ | hm)
        · exact .none
        · simp only [Option.bind_eq_bind, Option.bind_some, hN.tag]
          cases su
          all_goals
            dsimp only
            rcases recolor_define hr hN.comps.env hm (N.tag id.stamp) _
                { Ctypes.noattr with attr_alignas := alignment x } with
              ⟨_, _, h₁, h₂⟩ | ⟨f, f', h₁, h₂, h⟩
            · rw [h₁, h₂]
              exact .none
            · rw [h₁, h₂]
              refine .some ⟨⟨h, hN.comps.left, hN.comps.right⟩, hN.tag, hN.types, fun n => ?_, hN.volatiles,
                hN.enums⟩
              simp only [List.lookup_cons, hN.zeroFields, hN.zeros]
  | Gdecl d =>
      obtain ⟨sto, id, t, i⟩ := d
      simp only [Names.add, hN.volatile]
      split
      · exact .none
      · exact .some hN
  | Genumdef => exact .some ⟨hN.comps, hN.tag, hN.types, hN.zeros, hN.volatiles, by simp only [hN.enums]⟩
  | Gfundef | Gcompositedecl | Gpragma => exact .some hN

include hr in
theorem NamesRel.names : ∀ (p : C.program) {N N' : Names}, NamesRel σ a b N N' →
    OptRel (NamesRel σ a b) (names p N) (Objects.names p N')
  | [], _, _, h => .some h
  | g :: p, N, N', h => by
      have := h.add hr g
      simp only [Objects.names, List.foldlM_cons]
      revert this
      generalize N.add g = x
      generalize N'.add g = y
      rintro (_ | h)
      · exact .none
      · exact NamesRel.names p h

end

end LCC.Cparser.CSemantics.Objects
