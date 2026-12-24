/-
  Types without `volatile`. The typed semantics leaves the qualifier out,
  and C2C keeps it. It changes no size, no conversion and no operator, and
  an access to an object that is not a volatile global is an ordinary one.
-/
import LCC.Cparser.ObjectRun
import LCC.Cfrontend.Csyntax

namespace LCC.Cfrontend.C2CProof.Objects
open Ctypes Cparser
open Cparser.CSemantics.Objects (Names plainAttr)

/-- The type without `volatile`. Function types stay as they are. -/
def calm : type → type
  | .Tvoid => .Tvoid
  | .Tint s g a => .Tint s g { a with attr_volatile := false }
  | .Tlong g a => .Tlong g { a with attr_volatile := false }
  | .Tfloat s a => .Tfloat s { a with attr_volatile := false }
  | .Tpointer t a => .Tpointer (calm t) { a with attr_volatile := false }
  | .Tarray t n a => .Tarray (calm t) n { a with attr_volatile := false }
  | .Tfunction ts r cc => .Tfunction ts r cc
  | .Tstruct i a => .Tstruct i { a with attr_volatile := false }
  | .Tunion i a => .Tunion i { a with attr_volatile := false }

theorem calm_mode (t : type) : access_mode (calm t) = access_mode t := by
  cases t with
  | Tint s g x => cases s <;> cases g <;> rfl
  | Tfloat s x => cases s <;> rfl
  | _ => rfl

theorem calm_typeconv (t : type) : typeconv (calm t) = calm (typeconv t) := by
  cases t with
  | Tint s g x => cases s <;> rfl
  | _ => rfl

theorem calm_noattr {s : intsize} {g : signedness} : calm (.Tint s g noattr) = .Tint s g noattr := rfl

/-! ## Layout -/

section
variable {e : composite_env}

theorem calm_sizeof : ∀ t, sizeof e (calm t) = sizeof e t
  | .Tarray t n x => by simp only [calm, sizeof, calm_sizeof t]
  | .Tstruct i x | .Tunion i x => rfl
  | .Tint s g x => by cases s <;> rfl
  | .Tfloat s x => by cases s <;> rfl
  | .Tvoid | .Tlong .. | .Tpointer .. | .Tfunction .. => rfl

theorem calm_alignof : ∀ t, alignof e (calm t) = alignof e t
  | .Tarray t n x => by
      rw [calm, alignof, alignof]
      simp only [calm_alignof t, attr_of_type]
      rfl
  | .Tstruct i x | .Tunion i x => by
      rw [calm, alignof, alignof]
      simp only [attr_of_type]
      rfl
  | .Tint s g x => by cases s <;> (simp only [calm, alignof]; rfl)
  | .Tfloat s x => by cases s <;> (simp only [calm, alignof]; rfl)
  | .Tvoid | .Tlong .. | .Tpointer .. | .Tfunction .. => by
      simp only [calm, alignof, attr_of_type]
      try rfl

theorem calm_blockcopy : ∀ t, alignof_blockcopy e (calm t) = alignof_blockcopy e t
  | .Tarray t n x => by simp only [calm, alignof_blockcopy, calm_blockcopy t]
  | .Tstruct i x | .Tunion i x => rfl
  | .Tint s g x => by cases s <;> rfl
  | .Tfloat s x => by cases s <;> rfl
  | .Tvoid | .Tlong .. | .Tpointer .. | .Tfunction .. => rfl
end

/-! ## Operators -/

section
variable (v w : Val) (s t : type) (m : Mem) {e : composite_env}

/-- All cases of a type, with its size and sign. -/
local macro "shapes" t:ident : tactic => `(tactic|
  rcases $t:ident with _ | ⟨_ | _ | _ | _, _ | _, _⟩ | ⟨_ | _, _⟩ | ⟨_ | _, _⟩ | _ | _ | _ | _ | _)

theorem calm_cast : Cop.sem_cast v (calm s) (calm t) m = Cop.sem_cast v s t m := by
  have hc : Cop.classify_cast (calm s) (calm t) = Cop.classify_cast s t := by
    shapes s <;> shapes t <;> rfl
  simp only [Cop.sem_cast, hc]

theorem calm_cast_left : Cop.sem_cast v (calm s) t m = Cop.sem_cast v s t m := by
  have hc : Cop.classify_cast (calm s) t = Cop.classify_cast s t := by
    shapes s <;> shapes t <;> rfl
  simp only [Cop.sem_cast, hc]

theorem calm_bool : Cop.bool_val v (calm t) m = Cop.bool_val v t m := by
  have hc : Cop.classify_bool (calm t) = Cop.classify_bool t := by shapes t <;> rfl
  simp only [Cop.bool_val, hc]

theorem calm_unary (op : Cop.unary_operation) :
    Cop.sem_unary_operation op v (calm t) m = Cop.sem_unary_operation op v t m := by
  cases op with
  | Onotbool => simp only [Cop.sem_unary_operation, Cop.sem_notbool, calm_bool]
  | _ => shapes t <;> rfl

theorem calm_binarith (f g h i) :
    Cop.sem_binarith f g h i v (calm s) w (calm t) m = Cop.sem_binarith f g h i v s w t m := by
  have hc : Cop.classify_binarith (calm s) (calm t) = Cop.classify_binarith s t := by
    shapes s <;> shapes t <;> rfl
  have ht : ∀ c, Cop.binarith_type c = calm (Cop.binarith_type c) := fun c => by cases c <;> rfl
  have hv : ∀ u r c, Cop.sem_cast u (calm r) (Cop.binarith_type c) m =
      Cop.sem_cast u r (Cop.binarith_type c) m := fun u r c => by
    have := calm_cast u r (Cop.binarith_type c) m
    rwa [← ht] at this
  simp only [Cop.sem_binarith, hc, hv]

theorem calm_binary (op : Cop.binary_operation) :
    Cop.sem_binary_operation e op v (calm s) w (calm t) m =
      Cop.sem_binary_operation e op v s w t m := by
  cases op with
  | Oadd =>
    change Cop.sem_add .. = Cop.sem_add ..
    unfold Cop.sem_add Cop.classify_add
    rw [calm_typeconv, calm_typeconv]
    generalize typeconv s = s', typeconv t = t'
    cases s' <;> cases t' <;> first
      | exact calm_binarith v w s t m ..
      | simp only [calm, Cop.sem_add_ptr_int, Cop.sem_add_ptr_long, calm_sizeof]
  | Osub =>
    change Cop.sem_sub .. = Cop.sem_sub ..
    unfold Cop.sem_sub Cop.classify_sub
    rw [calm_typeconv, calm_typeconv]
    generalize typeconv s = s', typeconv t = t'
    cases s' <;> cases t' <;> first
      | exact calm_binarith v w s t m ..
      | simp only [calm, calm_sizeof]
  | Oshl | Oshr =>
    have hc : Cop.classify_shift (calm s) (calm t) = Cop.classify_shift s t := by
      shapes s <;> shapes t <;> rfl
    simp only [Cop.sem_binary_operation, Cop.sem_shl, Cop.sem_shr, Cop.sem_shift, hc]
  | Omul | Odiv | Omod | Oand | Oor | Oxor => exact calm_binarith v w s t m ..
  | _ =>
    change Cop.sem_cmp .. = Cop.sem_cmp ..
    unfold Cop.sem_cmp Cop.classify_cmp
    rw [calm_typeconv, calm_typeconv]
    generalize typeconv s = s', typeconv t = t'
    cases s' <;> cases t' <;> first
      | exact calm_binarith v w s t m ..
      | rfl

theorem calm_incrdecr (d : Cop.incr_or_decr) :
    Cop.sem_incrdecr e d v (calm t) m = Cop.sem_incrdecr e d v t m := by
  cases d
  · exact calm_binary v _ t type_int32s m .Oadd
  · exact calm_binary v _ t type_int32s m .Osub

theorem calm_incrdecr_type : Cop.incrdecr_type (calm t) = calm (Cop.incrdecr_type t) := by
  shapes t <;> rfl

theorem calm_switch : Cop.classify_switch (calm t) = Cop.classify_switch t := by
  shapes t <;> rfl

theorem calm_switch_arg : Cop.sem_switch_arg v (calm t) = Cop.sem_switch_arg v t := by
  simp only [Cop.sem_switch_arg, calm_switch]

theorem calm_fun : Cop.classify_fun (calm t) = Cop.classify_fun t := by
  cases t with
  | Tpointer t x => cases t <;> rfl
  | _ => rfl
end

/-! ## The types of C2C -/

/-- Add the qualifier of a list of attributes. -/
def ripple (a : C.attributes) (t : type) : type :=
  if a.contains .AVolatile then change_attributes ({ · with attr_volatile := true }) t else t

/-- C2C's type with its qualifiers, as far as it is known. -/
def qualified (N : Names) : C.typ → Option type
  | .TInt k a => (N.type (.TInt k a)).map (ripple a)
  | .TFloat k a => (N.type (.TFloat k a)).map (ripple a)
  | .TPtr t a => do return ripple a (Cparser.CSemantics.Objects.aligned a (.Tpointer (← qualified N t) noattr))
  | .TArray t n a => do return ripple a (Cparser.CSemantics.Objects.aligned a (.Tarray (← qualified N t) (n.getD 0) noattr))
  | .TNamed id a => (N.type (.TNamed id a)).map (ripple a)
  | .TStruct id a => (N.type (.TStruct id a)).map (ripple a)
  | .TUnion id a => (N.type (.TUnion id a)).map (ripple a)
  | .TEnum id a => (N.type (.TEnum id a)).map (ripple a)
  | t => N.type t

/-- C2C's type for a type of the typed semantics. -/
def Names.ctype (N : Names) (t : C.typ) : Option type := do
  let u ← qualified N t
  guard (N.type t = some (calm u))
  return u

theorem Names.ctype_iff {N : Names} {t : C.typ} {u : type} (h : Names.ctype N t = some u) :
    N.type t = some (calm u) := by
  unfold Names.ctype at h
  obtain ⟨w, _, h⟩ := Option.bind_eq_some_iff.mp h
  by_cases hw : N.type t = some (calm w)
  · simp only [guard, hw, if_true] at h
    cases h; exact hw
  · rw [guard, if_neg hw] at h; cases h

end LCC.Cfrontend.C2CProof.Objects
