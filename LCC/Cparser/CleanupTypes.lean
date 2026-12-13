/-
  LCC — Lean C Compiler
  A type reference in a surviving declaration retains all of its providers.
-/
import LCC.Cparser.CleanupReachability

namespace LCC.Cparser.Cleanup
open LCC.C

mutual

/-- The names syntactically occurring as types in t. A parameter's binding
    identifier is distinct from the names occurring inside its type. -/
def typeUses (i : ident) : typ → Prop
  | .TPtr t _ | .TArray t _ _ | .TFun t none _ _ => typeUses i t
  | .TFun t (some params) _ _ => typeUses i t ∨ paramsUse i params
  | .TNamed j _ | .TStruct j _ | .TUnion j _ | .TEnum j _ => i = j
  | _ => False

def paramsUse (i : ident) : List (ident × typ) → Prop
  | [] => False
  | (_, t) :: ts => typeUses i t ∨ paramsUse i ts

end

theorem paramsUse_iff (i : ident) (ps : List (ident × typ)) :
    paramsUse i ps ↔ ∃ p ∈ ps, typeUses i p.2 := by
  induction ps with
  | nil => simp [paramsUse]
  | cons p ps ih =>
    rcases p with ⟨id, t⟩
    simp [paramsUse, ih]

private theorem addId_mem (j : ident) (r : IdSet) (i : ident) :
    i ∈ addId j r ↔ i ∈ r ∨ i = j := by
  simp [addId, idMem]
  split
  · simp_all
  · simp [or_comm]

mutual

theorem addTyp_mem (t : typ) (r : IdSet) (i : ident) :
    i ∈ addTyp t r ↔ i ∈ r ∨ typeUses i t := by
  cases t with
  | TVoid | TInt | TFloat => simp [addTyp, typeUses]
  | TPtr t _ | TArray t _ _ => exact addTyp_mem t r i
  | TNamed j _ | TStruct j _ | TUnion j _ | TEnum j _ => exact addId_mem j r i
  | TFun t ps _ _ =>
    cases ps with
    | none => exact addTyp_mem t r i
    | some ps =>
      rw [addTyp, addVars_mem ps, addTyp_mem t, typeUses, or_assoc]

theorem addVars_mem (ps : List (ident × typ)) (r : IdSet) (i : ident) :
    i ∈ addVars ps r ↔ i ∈ r ∨ paramsUse i ps := by
  rcases ps with _ | ⟨⟨_, t⟩, rest⟩
  · simp [addVars, paramsUse]
  · rw [addVars, addVars_mem rest, addTyp_mem t, paramsUse, or_assoc]

end

theorem type_resolution {p : C.program} {d : C.decl} {loc : C.location}
    (hd : ⟨.Gdecl d, loc⟩ ∈ program p) {i : ident} (hi : typeUses i d.ty) :
    (program p).filter (supplies i) = p.reverse.filter (supplies i) := by
  apply dependency_resolution p hd
  have h := (addTyp_mem d.ty [] i).mpr (Or.inr hi)
  change i ∈ addDecl d []
  unfold addDecl
  split
  · exact h
  · rename_i init _
    exact ((addInit_spec init).extend _).subset h

/-- The callback may take arbitrarily many parameters. A name used even
    inside the last parameter's type retains every one of its providers. -/
theorem callback_resolution {p : C.program} {sto : storage} {id : ident}
    {ret : typ} {ps : List (ident × typ)} {va : Bool} {fa pa : attributes}
    {init : Option C.init} {loc : C.location}
    (hd : ⟨.Gdecl ⟨sto, id, .TPtr (.TFun ret (some ps) va fa) pa, init⟩, loc⟩ ∈ program p)
    {j i : ident} {t : typ} (hp : (j, t) ∈ ps) (hi : typeUses i t) :
    (program p).filter (supplies i) = p.reverse.filter (supplies i) :=
  type_resolution hd (Or.inr ((paramsUse_iff _ _).mpr ⟨(j, t), hp, hi⟩))

end LCC.Cparser.Cleanup
