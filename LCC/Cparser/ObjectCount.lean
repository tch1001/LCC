/-
  Counting statements: `x++;`, `x--;`, `++x;` and `--x;` on a variable of type
  `int` or `long`. Nothing uses the value, so the log has one update instead
  of a read and a write (`Objects.discard`).

  This file has what such a statement does, in closed form.
-/
import LCC.Cparser.ObjectLocalRun

namespace LCC.Cparser.CSemantics.Objects

open Ctypes

/-- The chunk of an additive type. -/
def chunkOf : Ctypes.type → MemoryChunk
  | .Tlong .. => .Mint64
  | _ => .Mint32

theorem additive_mode {t : Ctypes.type} (h : additive t = true) :
    access_mode t = .By_value (chunkOf t) ∧ type_is_volatile t = false := by
  cases t with
  | Tint sz sg a =>
    cases sz <;> simp only [additive, Bool.false_eq_true] at h
    cases sg <;> exact ⟨rfl, by simpa [type_is_volatile, attr_of_type, access_mode] using h⟩
  | Tlong sg a => exact ⟨rfl, by simpa [type_is_volatile, attr_of_type, access_mode, additive] using h⟩
  | _ => simp [additive] at h

theorem fuse_pair (b : Block) (lo hi : Int) :
    fuse [.bytes .read b lo hi, .bytes .pending b lo hi] = [.bytes .update b lo hi] := by
  simp [fuse]

/-- The form of a counting expression. -/
theorem counts_iff {N : Names} {e : C.exp} : counts N e = true ↔ ∃ op x t ty d first τ,
    e = .mk (.EUnop op (.mk (.EVar x) t)) ty ∧ Scalars.unary op = .step d first ∧ N.type t = some τ ∧
      additive τ = true := by
  constructor
  · intro h
    rcases e with ⟨d, ty⟩
    cases d <;> try (simp [counts] at h; done)
    rename_i op a
    rcases a with ⟨da, t⟩
    cases da <;> try (simp [counts] at h; done)
    rename_i x
    simp only [counts, Bool.and_eq_true] at h
    obtain ⟨hop, ht⟩ := h
    cases hu : Scalars.unary op with
    | step d first =>
      cases hτ : N.type t with
      | none => simp [hτ] at ht
      | some τ => exact ⟨op, x, t, ty, d, first, τ, rfl, hu, hτ, by simpa [hτ] using ht⟩
    | _ => simp [hu] at hop
  · rintro ⟨op, x, t, ty, d, first, τ, rfl, hop, ht, ha⟩
    simp [counts, hop, ht, ha]

variable {Γ : Ctx}

private theorem failure_none {α : Type} : (failure : Option α) = none := rfl

set_option hygiene false in
local macro "count_simp" : tactic => `(tactic| (
  cases op <;> simp [Scalars.unary] at hop <;> obtain ⟨rfl, rfl⟩ := hop <;>
    simp [value, Ctx.type, eval, evalUnary, load, fetch, store, assign, Scalars.unary, apart, effects, guard,
      failure_none, *]))

/-- What a counting expression does: one load, one store. -/
theorem value_counts {op : C.unary_operator} {x : C.ident} {t ty : C.typ} {d : Cop.incr_or_decr} {first : Bool}
    {τ : Ctypes.type} (hop : Scalars.unary op = .step d first) (ht : Γ.names.type t = some τ)
    (ha : additive τ = true) (m : Mem) :
    value Γ m (.mk (.EUnop op (.mk (.EVar x) t)) ty) =
      (Γ.names.type ty).bind fun _ => (Γ.find x.stamp).bind fun b =>
        (Mem.loadv (chunkOf τ) m (.Vptr b POfs.zero)).bind fun old =>
          if old = .Vundef then none else
          (stepped Γ.names.toComposites d old τ m).bind fun new =>
            (Mem.storev (chunkOf τ) m (.Vptr b POfs.zero) new).bind fun m₁ =>
              some (if first then new else old, m₁,
                span .read b POfs.zero (size_chunk (chunkOf τ)) ++
                  span .pending b POfs.zero (size_chunk (chunkOf τ))) := by
  obtain ⟨hm, hvol⟩ := additive_mode ha
  cases hσ : Γ.names.type ty with
  | none => simp [value, Ctx.type, hσ]
  | some σ =>
    cases hb : Γ.find x.stamp with
    | none => count_simp
    | some b =>
      cases hl : Mem.loadv (chunkOf τ) m (.Vptr b POfs.zero) with
      | none => count_simp
      | some old =>
        by_cases ho : old = .Vundef
        · count_simp
        · cases hs : stepped Γ.names.toComposites d old τ m with
          | none => count_simp
          | some new =>
            cases hst : Mem.storev (chunkOf τ) m (.Vptr b POfs.zero) new with
            | none => count_simp
            | some m₁ => count_simp

/-- The size of the object that a counting expression updates. -/
def width (N : Names) : C.exp → Int
  | .mk (.EUnop _ (.mk _ t)) _ =>
      match N.type t with
      | some τ => size_chunk (chunkOf τ)
      | none => 0
  | _ => 0

/-- The log of a counting expression: a read and a write of its variable. -/
theorem counts_log {e : C.exp} (hc : counts Γ.names e = true) {m m₁ : Mem} {v : Val} {X : Log}
    (h : value Γ m e = some (v, m₁, X)) :
    ∃ b, X = span .read b POfs.zero (width Γ.names e) ++ span .pending b POfs.zero (width Γ.names e) := by
  obtain ⟨op, x, t, ty, d, first, τ, rfl, hop, ht, ha⟩ := counts_iff.mp hc
  rw [value_counts hop ht ha] at h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨b, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨old, _, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · cases h
  · obtain ⟨new, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨m', _, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    exact ⟨b, by simp only [width, ht]⟩

theorem fuse_spans (b : Block) (o : Ptrofs) (n : Int) :
    fuse (span .read b o n ++ span .pending b o n) = span .update b o n := fuse_pair ..

/-- An expression statement runs as its expression does. -/
theorem discard_run {e : C.exp} {m m₁ : Mem} {v : Val} {X : Log} (h : value Γ m e = some (v, m₁, X)) :
    discard Γ m e = some (v, m₁, if counts Γ.names e then fuse X else X) := by
  simp only [discard, h, Option.bind_eq_bind, Option.bind_some, Option.pure_def]

theorem discard_iff {e : C.exp} {m m₁ : Mem} {v : Val} {L : Log} :
    discard Γ m e = some (v, m₁, L) ↔
      ∃ X, value Γ m e = some (v, m₁, X) ∧ L = if counts Γ.names e then fuse X else X := by
  constructor
  · intro h
    obtain ⟨⟨v', m', X⟩, h₁, h₂⟩ := Option.bind_eq_some_iff.mp h
    cases h₂
    exact ⟨X, h₁, rfl⟩
  · rintro ⟨X, h, rfl⟩
    exact discard_run h

end LCC.Cparser.CSemantics.Objects
