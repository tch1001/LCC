/-
  The initializers of a compound literal as a list: what each part of the new
  object is set to, in order. `Temp.initial` runs this list (`parts_initial`).
-/
import LCC.Cparser.ObjectTemp

namespace LCC.Cparser.CSemantics.Objects.Temp.Literal

/-- A part of the object at `path` gets the value of an expression, or `e`
    sets it to zero. -/
inductive Part where
  | give (path e : C.exp)
  | zero (e : C.exp)

mutual
def parts (N : Names) (path : C.exp) : C.init → Option (List Part)
  | .Init_single e => some [.give path e]
  | .Init_array is =>
      match N.unroll path.etyp with
      | .TArray t (some n) _ => elementParts N path t n.toNat 0 is
      | _ => none
  | .Init_struct _ fs => fieldParts N path fs
  | .Init_union _ f i => parts N (dot path f) i

def elementParts (N : Names) (path : C.exp) (t : C.typ) (n k : Nat) :
    List C.init → Option (List Part)
  | [] => do
      let zs ← (List.range (n - k)).mapM fun i => N.zero t (index path (k + i) t)
      return zs.flatten.map .zero
  | i :: is => do
      guard (decide (k < n))
      return (← parts N (index path k t) i) ++ (← elementParts N path t n (k + 1) is)

def fieldParts (N : Names) (path : C.exp) : List (C.field × C.init) → Option (List Part)
  | [] => some []
  | (f, i) :: fs => do return (← parts N (dot path f) i) ++ (← fieldParts N path fs)
end

/-- The values come from `Γ`, and `Γ₀` knows the object. -/
def Part.set (Γ Γ₀ : Ctx) (m : Mem) : Part → Option (Out Unit)
  | .give p e => do
      let (_, m, X) ← evalBinary Γ.names.toComposites .Oassign (← Γ₀.type p) (← Γ.type e)
        (Γ₀.type p) (Objects.eval Γ₀ m p) fun m => eval Γ m e
      return ((), m, X)
  | .zero e => do
      let (_, m, X) ← Objects.value Γ₀ m e
      return ((), m, X)

def setAll (Γ Γ₀ : Ctx) : List Part → Mem → Option (Out Unit)
  | [], m => some ((), m, [])
  | p :: ps, m => do
      let (_, m, X) ← p.set Γ Γ₀ m
      after X (setAll Γ Γ₀ ps m)

variable {Γ Γ₀ : Ctx}

theorem after_nil {α} (r : Option (Out α)) : after [] r = r := by
  rcases r with _ | ⟨a, m, Z⟩ <;> rfl

theorem after_empty {α} (a : α) (m : Mem) (X : Log) : after X (some (a, m, [])) = some (a, m, X) := by
  simp [after]

theorem setAll_append (ps qs : List Part) (m : Mem) : setAll Γ Γ₀ (ps ++ qs) m = (do
    let (_, m, X) ← setAll Γ Γ₀ ps m
    after X (setAll Γ Γ₀ qs m)) := by
  induction ps generalizing m with
  | nil => simp [setAll, after_nil]
  | cons p ps ih =>
      simp only [List.cons_append, setAll, ih, bind]
      rcases p.set Γ Γ₀ m with _ | ⟨_, m₁, X⟩
      · rfl
      · simp only [Option.bind_some]
        rcases setAll Γ Γ₀ ps m₁ with _ | ⟨_, m₂, Y⟩
        · rfl
        · simp only [Option.bind_some, after]
          cases h : setAll Γ Γ₀ qs m₂ <;> simp [h]

theorem setAll_zeros (es : List C.exp) (m : Mem) :
    setAll Γ Γ₀ (es.map .zero) m = Objects.perform Γ₀ es m := by
  induction es generalizing m with
  | nil => rfl
  | cons e es ih =>
      simp only [List.map_cons, setAll, Part.set, Objects.perform, ih, bind]
      cases Objects.value Γ₀ m e <;> rfl

mutual
theorem parts_initial (hN : Γ₀.names = Γ.names) {path : C.exp} {ps : List Part} :
    ∀ (i : C.init) (m : Mem), parts Γ.names path i = some ps →
      initial Γ Γ₀ m path i = setAll Γ Γ₀ ps m
  | .Init_single e, m, h => by
      cases h
      rw [initial, setAll, Part.set]
      simp only [setAll, bind, pure, Option.bind_assoc, Option.bind_some, after_empty]
  | .Init_array is, m, h => by
      rw [parts] at h
      rw [initial]
      split at h
      · rename_i eq; simp only [eq]; exact elementParts_initial hN is m h
      · cases h
  | .Init_struct _ fs, m, h => by
      rw [parts] at h
      rw [initial]
      exact fieldParts_initial hN fs m h
  | .Init_union _ f i, m, h => by
      rw [parts] at h
      rw [initial]
      exact parts_initial hN i m h

theorem elementParts_initial (hN : Γ₀.names = Γ.names) {path : C.exp} {t : C.typ} {n k : Nat}
    {ps : List Part} : ∀ (is : List C.init) (m : Mem),
      elementParts Γ.names path t n k is = some ps →
      elements Γ Γ₀ m path t n k is = setAll Γ Γ₀ ps m
  | [], m, h => by
      simp only [elementParts, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
      obtain ⟨zs, hz, rfl⟩ := h
      rw [elements, setAll_zeros, hz]; rfl
  | i :: is, m, h => by
      simp only [elementParts, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
      obtain ⟨_, hk, ps, hp, qs, hq, rfl⟩ := h
      rw [elements, setAll_append, hk, parts_initial hN i m hp]
      simp only [bind, Option.bind_some, elementParts_initial hN is _ hq]

theorem fieldParts_initial (hN : Γ₀.names = Γ.names) {path : C.exp} {ps : List Part} :
    ∀ (fs : List (C.field × C.init)) (m : Mem), fieldParts Γ.names path fs = some ps →
      fields Γ Γ₀ m path fs = setAll Γ Γ₀ ps m
  | [], m, h => by cases h; rfl
  | (f, i) :: fs, m, h => by
      simp only [fieldParts, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
      obtain ⟨ps, hp, qs, hq, rfl⟩ := h
      rw [fields, setAll_append, parts_initial hN i m hp]
      simp only [bind, fieldParts_initial hN fs _ hq]
end

end LCC.Cparser.CSemantics.Objects.Temp.Literal
