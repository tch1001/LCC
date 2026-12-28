/-
  Counting statements: `x++;`, `x--;`, `++x;` and `--x;` on a variable of type
  `int` or `long`. Nothing uses the value, so the log has one update instead
  of a read and a write (`Objects.discard`).

  This file has what such a statement does, in closed form, and that it is
  local (`drop_local`): in a memory where the variable is greater by `d`, it
  leaves the variable greater by `d`.
-/
import LCC.Cparser.ObjectLocal
import LCC.Cparser.ObjectSolid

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

variable {Γ : Ctx} {calm : Calm}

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

theorem width_pos {e : C.exp} (hc : counts Γ.names e = true) : 0 < width Γ.names e := by
  obtain ⟨op, x, t, ty, d, first, τ, rfl, hop, ht, ha⟩ := counts_iff.mp hc
  simp only [width, ht]
  exact size_chunk_pos _

theorem fuse_spans (b : Block) (o : Ptrofs) (n : Int) :
    fuse (span .read b o n ++ span .pending b o n) = span .update b o n := fuse_pair ..

/-- An expression statement runs as its expression does. -/
theorem discard_run {e : C.exp} {m m₁ : Mem} {v : Val} {X : Log} (h : value Γ m e = some (v, m₁, X)) :
    discard Γ m e = some (v, m₁, if counts Γ.names e && solid m X then fuse X else X) := by
  simp only [discard, h, Option.bind_eq_bind, Option.bind_some, Option.pure_def]

theorem discard_iff {e : C.exp} {m m₁ : Mem} {v : Val} {L : Log} :
    discard Γ m e = some (v, m₁, L) ↔
      ∃ X, value Γ m e = some (v, m₁, X) ∧ L = if counts Γ.names e && solid m X then fuse X else X := by
  constructor
  · intro h
    obtain ⟨⟨v', m', X⟩, h₁, h₂⟩ := Option.bind_eq_some_iff.mp h
    cases h₂
    exact ⟨X, h₁, rfl⟩
  · rintro ⟨X, h, rfl⟩
    exact discard_run h


/-! ## The statement is local -/

open Mem (num Holds Stored Still Near Within Agree Frame)

/-- What one step adds. -/
def delta : Cop.incr_or_decr → Int
  | .Incr => 1
  | .Decr => -1

theorem chunkOf_cases (τ : Ctypes.type) : chunkOf τ = .Mint32 ∨ chunkOf τ = .Mint64 := by
  cases τ <;> simp [chunkOf]

theorem num_defined (τ : Ctypes.type) (x : Int) : num (chunkOf τ) x ≠ .Vundef := by
  rcases chunkOf_cases τ with h | h <;> rw [h] <;> exact fun h => nomatch h

theorem num_result (τ : Ctypes.type) (x : Int) :
    Val.load_result (chunkOf τ) (num (chunkOf τ) x) = num (chunkOf τ) x := by
  rcases chunkOf_cases τ with h | h <;> rw [h] <;> rfl

/-- A step of an integer, in every memory. -/
theorem stepped_num {K : Composites} {τ : Ctypes.type} (ha : additive τ = true) (d : Cop.incr_or_decr)
    (y : Int) (m : Mem) :
    stepped K d (num (chunkOf τ) y) τ m = some (num (chunkOf τ) (y + delta d)) := by
  cases τ with
  | Tint sz sg a =>
    cases sz <;> simp only [additive, Bool.false_eq_true] at ha
    cases d
    · have : stepped K .Incr (.Vint (I32.repr y)) (.Tint .I32 sg a) m =
          some (.Vint (I32.add (I32.repr y) I32.one)) := by cases sg <;> rfl
      refine this.trans ?_
      show some (Val.Vint (BitVec.ofInt 32 y + BitVec.ofInt 32 1)) = some (Val.Vint (BitVec.ofInt 32 (y + 1)))
      rw [BitVec.ofInt_add]
    · have : stepped K .Decr (.Vint (I32.repr y)) (.Tint .I32 sg a) m =
          some (.Vint (I32.sub (I32.repr y) I32.one)) := by cases sg <;> rfl
      refine this.trans ?_
      show some (Val.Vint (BitVec.ofInt 32 y - BitVec.ofInt 32 1)) = some (Val.Vint (BitVec.ofInt 32 (y + -1)))
      rw [BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.sub_eq_add_neg]
  | Tlong sg a =>
    cases d
    · have : stepped K .Incr (.Vlong (I64.repr y)) (.Tlong sg a) m =
          some (.Vlong (I64.add (I64.repr y) I64.one)) := by cases sg <;> rfl
      refine this.trans ?_
      show some (Val.Vlong (BitVec.ofInt 64 y + BitVec.ofInt 64 1)) = some (Val.Vlong (BitVec.ofInt 64 (y + 1)))
      rw [BitVec.ofInt_add]
    · have : stepped K .Decr (.Vlong (I64.repr y)) (.Tlong sg a) m =
          some (.Vlong (I64.sub (I64.repr y) I64.one)) := by cases sg <;> rfl
      refine this.trans ?_
      show some (Val.Vlong (BitVec.ofInt 64 y - BitVec.ofInt 64 1)) = some (Val.Vlong (BitVec.ofInt 64 (y + -1)))
      rw [BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.sub_eq_add_neg]
  | _ => simp [additive] at ha

/-- What a step accepts from a load is an integer. -/
theorem num_of_load {K : Composites} {τ : Ctypes.type} (ha : additive τ = true) {d : Cop.incr_or_decr}
    {v new : Val} {m : Mem} (hv : Val.has_type v (type_of_chunk (chunkOf τ))) (hu : v ≠ .Vundef)
    (hs : stepped K d v τ m = some new) : ∃ x, v = num (chunkOf τ) x := by
  cases τ with
  | Tint sz sg a =>
    cases sz <;> simp only [additive, Bool.false_eq_true] at ha
    cases v with
    | Vundef => exact absurd rfl hu
    | Vint n => exact ⟨I32.unsigned n, congrArg Val.Vint (I32.repr_unsigned n).symm⟩
    | Vptr b o => exact absurd hv (by show ¬ (Archi.ptr64 = false); decide)
    | _ => exact hv.elim
  | Tlong sg a =>
    cases v with
    | Vundef => exact absurd rfl hu
    | Vlong n => exact ⟨I64.unsigned n, congrArg Val.Vlong (I64.repr_unsigned n).symm⟩
    | Vptr b o =>
      have : stepped K d (.Vptr b o) (.Tlong sg a) m = none := by cases sg <;> cases d <;> rfl
      rw [this] at hs
      cases hs
    | _ => exact hv.elim
  | _ => simp [additive] at ha

theorem loadv_zero (τ : Ctypes.type) (m : Mem) (b : Block) :
    Mem.loadv (chunkOf τ) m (.Vptr b POfs.zero) = Mem.load (chunkOf τ) m b 0 := by
  have hz : POfs.unsigned POfs.zero = 0 := by decide
  have : (0 : Int) + size_chunk (chunkOf τ) ≤ I64.modulus := by
    rcases chunkOf_cases τ with h | h <;> rw [h] <;> decide
  simp only [Mem.loadv, hz, if_pos this]

theorem storev_zero (τ : Ctypes.type) (m : Mem) (b : Block) (v : Val) :
    Mem.storev (chunkOf τ) m (.Vptr b POfs.zero) v = Mem.store (chunkOf τ) m b 0 v := by
  have hz : POfs.unsigned POfs.zero = 0 := by decide
  have : (0 : Int) + size_chunk (chunkOf τ) ≤ I64.modulus := by
    rcases chunkOf_cases τ with h | h <;> rw [h] <;> decide
  simp only [Mem.storev, hz, if_pos this]

/-- The chunk of a range that holds an integer. -/
theorem chunk_unique {c c' : MemoryChunk} (h : c = .Mint32 ∨ c = .Mint64) (h' : c' = .Mint32 ∨ c' = .Mint64)
    (hs : size_chunk c = size_chunk c') : c = c' := by
  rcases h with rfl | rfl <;> rcases h' with rfl | rfl <;> first | rfl | (revert hs; decide)

/-- What a counting expression loads from its variable: an `int` or a `long`. -/
theorem counts_load {e : C.exp} (hc : counts Γ.names e = true) {m m₁ : Mem} {v : Val} {X : Log}
    (h : value Γ m e = some (v, m₁, X)) :
    ∃ b c old, ((c = .Mint32 ∧ ∃ i, old = .Vint i) ∨ (c = .Mint64 ∧ ∃ i, old = .Vlong i)) ∧
      Mem.load c m b 0 = some old ∧
      X = [.bytes .read b 0 (0 + size_chunk c), .bytes .pending b 0 (0 + size_chunk c)] := by
  obtain ⟨op, x, t, ty, d, first, τ, rfl, hop, ht, ha⟩ := counts_iff.mp hc
  rw [value_counts hop ht ha] at h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨b, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨old, hl, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · cases h
  · rename_i ho
    obtain ⟨new, hs, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨m', _, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    rw [loadv_zero] at hl
    obtain ⟨z, rfl⟩ := num_of_load ha (Mem.load_type _ _ _ _ _ hl) ho hs
    refine ⟨b, chunkOf τ, _, ?_, hl, ?_⟩
    · rcases chunkOf_cases τ with hc | hc <;> rw [hc] <;>
        first | exact .inl ⟨rfl, _, rfl⟩ | exact .inr ⟨rfl, _, rfl⟩
    · simp [Objects.span, show POfs.unsigned POfs.zero = 0 by decide]

/-- A counting statement in closed form: one load, one step, one store, and one update in the log. -/
theorem count_iff {op : C.unary_operator} {x : C.ident} {t ty : C.typ} {d : Cop.incr_or_decr} {first : Bool}
    {τ : Ctypes.type} (hop : Scalars.unary op = .step d first) (ht : Γ.names.type t = some τ)
    (ha : additive τ = true) {β : Type} (r : β) {m m₁ : Mem} {a : β} {L : Log} :
    ((discard Γ m (.mk (.EUnop op (.mk (.EVar x) t)) ty)).bind fun o =>
        match o with
        | (_, m, X) => some (r, m, X)) = some (a, m₁, L) ↔
      ∃ b old new, (Γ.names.type ty).isSome = true ∧ Γ.find x.stamp = some b ∧
        Mem.load (chunkOf τ) m b 0 = some old ∧ old ≠ .Vundef ∧
        stepped Γ.names.toComposites d old τ m = some new ∧
        Mem.store (chunkOf τ) m b 0 new = some m₁ ∧ a = r ∧
        L = if solid m [.bytes .read b 0 (size_chunk (chunkOf τ))] then
            [.bytes .update b 0 (size_chunk (chunkOf τ))]
          else [.bytes .read b 0 (size_chunk (chunkOf τ)), .bytes .pending b 0 (size_chunk (chunkOf τ))] := by
  have hc : counts Γ.names (.mk (.EUnop op (.mk (.EVar x) t)) ty) = true :=
    counts_iff.mpr ⟨op, x, t, ty, d, first, τ, rfl, hop, ht, ha⟩
  have hz : POfs.unsigned POfs.zero = 0 := by decide
  simp only [discard, hc, Bool.true_and, value_counts hop ht ha, loadv_zero, storev_zero, Option.bind_eq_bind,
    Option.pure_def]
  cases hσ : Γ.names.type ty with
  | none => simp
  | some σ =>
    simp only [Option.bind_some]
    cases hb : Γ.find x.stamp with
    | none => simp
    | some b =>
      simp only [Option.bind_some]
      cases hl : Mem.load (chunkOf τ) m b 0 with
      | none => simp [hl]
      | some old =>
        simp only [Option.bind_some]
        by_cases ho : old = .Vundef
        · simp [ho, hl]
        · rw [if_neg ho]
          cases hs : stepped Γ.names.toComposites d old τ m with
          | none => simp [hl, hs]
          | some new =>
            simp only [Option.bind_some]
            cases hst : Mem.store (chunkOf τ) m b 0 new with
            | none => simp [hl, hs, hst]
            | some m₂ =>
              simp only [Option.bind_some, Objects.span, List.cons_append, List.nil_append, fuse_pair, hz, Int.zero_add,
                Option.some.injEq, Prod.mk.injEq, Option.isSome_some, true_and, exists_and_left, exists_eq_left',
                solid_head (X := [_])]
              constructor
              · rintro ⟨rfl, rfl, rfl⟩
                exact ⟨old, hl, ho, new, hs, hst, rfl, rfl⟩
              · rintro ⟨old', hl', -, new', hs', hst', rfl, rfl⟩
                cases hl.symm.trans hl'
                cases hs.symm.trans hs'
                cases hst.symm.trans hst'
                exact ⟨rfl, rfl, rfl⟩

/-- A store keeps the ranges that it does not write. -/
theorem store_still {c : MemoryChunk} {m m₁ : Mem} {b : Block} {v : Val} (h : Mem.store c m b 0 v = some m₁)
    {b' : Block} {lo hi : Int} (hd : b' = b → lo < size_chunk c → 0 < hi → False) : Still m m₁ b' lo hi := by
  have hp := Mem.store_put h
  have hlen : ((encode_val c v).length : Int) = size_chunk c := by rw [encode_val_length, size_chunk_conv]
  intro o h₁ h₂
  refine ⟨by rw [hp.access], ?_⟩
  rw [hp.get]
  split
  · rename_i he
    subst he
    refine Mem.setN_outside _ _ _ _ ?_
    by_cases h₃ : o < 0
    · exact .inl h₃
    · exact .inr (Int.not_lt.mp fun h₄ => hd rfl (by omega) (by omega))
  · rfl

/-- Memories that agree on a range give the same answer to the test of its bytes. -/
theorem _root_.LCC.Mem.Agree.solid {F : Block → Int → Prop} {m m' : Mem} (g : Agree F m m') {k : Touch} {b : Block}
    {lo hi : Int} {X : Log} (hF : ∀ o, lo ≤ o → o < hi → F b o) :
    solid m' (.bytes k b lo hi :: X) = solid m (.bytes k b lo hi :: X) :=
  solid_congr (fun o h₁ h₂ => g.byte b o (hF o h₁ h₂)) fun o h₁ h₂ hp =>
    g.contents b o (Mem.perm_max _ _ _ _ _ (Mem.perm_implies _ _ _ _ _ _ hp (.perm_any_N _))) (hF o h₁ h₂)

/-- An expression statement whose log is not fused runs as its expression does. -/
theorem drop_of_value {e : C.exp} {β : Type} {r a : β} {m m₁ : Mem} {L : Log}
    (h : ((value Γ m e).bind fun o =>
        match o with
        | (_, m, X) => some (r, m, X)) = some (a, m₁, L))
    (hs : (counts Γ.names e && solid m L) = false) :
    ((discard Γ m e).bind fun o =>
        match o with
        | (_, m, X) => some (r, m, X)) = some (a, m₁, L) := by
  obtain ⟨⟨v, m', X⟩, hv, hd⟩ := Option.bind_eq_some_iff.mp h
  cases hd
  rw [discard_run hv, hs]
  rfl

/-- A counting statement is local. In a memory where its variable is greater by `d`, it leaves the
    variable greater by `d`: the proof of the clause about `Near`. If the variable does not have the
    bytes of an integer, the log is that of the expression, and so is the proof (`hv`). -/
theorem count_local {op : C.unary_operator} {x : C.ident} {t ty : C.typ} {d : Cop.incr_or_decr} {first : Bool}
    {τ : Ctypes.type} (hop : Scalars.unary op = .step d first) (ht : Γ.names.type t = some τ)
    (ha : additive τ = true) {β : Type} (r : β) {calm : Calm}
    (hv : Local (fun m => (value Γ m (.mk (.EUnop op (.mk (.EVar x) t)) ty)).bind fun o =>
        match o with
        | (_, m, X) => some (r, m, X)) calm) :
    Local (fun m => (discard Γ m (.mk (.EUnop op (.mk (.EVar x) t)) ty)).bind fun o =>
        match o with
        | (_, m, X) => some (r, m, X)) calm := by
  intro m a m₁ L h
  obtain ⟨b, old, new, hσ, hb, hl, ho, hs, hst, e, hL⟩ := (count_iff hop ht ha r).mp h
  have e := e.symm
  subst e
  have hcnt : counts Γ.names (.mk (.EUnop op (.mk (.EVar x) t)) ty) = true :=
    counts_iff.mpr ⟨op, x, t, ty, d, first, τ, rfl, hop, ht, ha⟩
  by_cases hsol : solid m [.bytes .read b 0 (size_chunk (chunkOf τ))] = true
  case neg =>
    -- the log is the read and the write of the expression
    rw [if_neg hsol] at hL
    subst hL
    have hsol' : solid m [Access.bytes .read b 0 (size_chunk (chunkOf τ)),
        Access.bytes .pending b 0 (size_chunk (chunkOf τ))] = false := by
      rw [solid_head (X := [_])]; exact Bool.not_eq_true _ ▸ hsol
    have h₁ : ((value Γ m (.mk (.EUnop op (.mk (.EVar x) t)) ty)).bind fun o =>
        match o with
        | (_, m, X) => some (r, m, X)) = some (r, m₁, [Access.bytes .read b 0 (size_chunk (chunkOf τ)),
          Access.bytes .pending b 0 (size_chunk (chunkOf τ))]) := by
      obtain ⟨⟨v, m', X⟩, hd, hx⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨X', hv', rfl⟩ := discard_iff.mp hd
      obtain ⟨b', rfl⟩ := counts_log hcnt hv'
      have hx' := hx
      simp only [hcnt, Bool.true_and, Option.some.injEq, Prod.mk.injEq] at hx'
      obtain ⟨-, rfl, hX⟩ := hx'
      rw [hv']
      by_cases hsb : solid m (span .read b' POfs.zero (width Γ.names (.mk (.EUnop op (.mk (.EVar x) t)) ty)) ++
          span .pending b' POfs.zero (width Γ.names (.mk (.EUnop op (.mk (.EVar x) t)) ty))) = true
      · rw [if_pos hsb, fuse_spans] at hX
        simp [Objects.span] at hX
      · rw [if_neg hsb] at hX
        simp only [Option.bind_some, hX]
    obtain ⟨r1, w1, f1, s1, d1, ag1, fr1, nr1, ct1⟩ := hv m r m₁ _ h₁
    have hrd : ∀ o, 0 ≤ o → o < size_chunk (chunkOf τ) → Reads [Access.bytes .read b 0 (size_chunk (chunkOf τ)),
        Access.bytes .pending b 0 (size_chunk (chunkOf τ))] b o := fun o h₁ h₂ =>
      ⟨0, _, List.mem_cons_self .., h₁, h₂⟩
    refine ⟨r1, w1, f1, s1, d1, fun F m' hs hF => ?_, fr1, fun F P m' hn hF hP => ?_, ct1⟩
    · obtain ⟨m₁', e', g⟩ := ag1 F m' hs hF
      refine ⟨m₁', drop_of_value e' ?_, g⟩
      rw [hcnt, Bool.true_and, hs.solid fun o h₁ h₂ => hF b o (.inl (hrd o h₁ h₂))]
      exact hsol'
    · obtain ⟨m₁', e', g⟩ := nr1 F P m' hn hF hP
      refine ⟨m₁', drop_of_value e' ?_, g⟩
      rw [hcnt, Bool.true_and, hn.agree.solid fun o h₁ h₂ => ⟨hF b o (.inl (hrd o h₁ h₂)),
        fun ⟨lo, hi, d', hP', h₃, h₄⟩ => (hP b lo hi d' hP').reads h₃ h₄ (hrd o h₁ h₂)⟩]
      exact hsol'
  rw [if_pos hsol] at hL
  subst hL
  clear h
  have hbytes : ∀ {μ : Mem}, solid μ [Access.bytes .read b 0 (size_chunk (chunkOf τ))] = true →
      ∃ bs, proj_bytes (Mem.getN (size_chunk_nat (chunkOf τ)) 0 (PMap.get b μ.mem_contents)) = some bs := by
    intro μ hμ
    have := (solid_iff.mp hμ).2
    rwa [Int.sub_zero] at this
  have hc := chunkOf_cases τ
  have hpos := size_chunk_pos (chunkOf τ)
  have hp := Mem.store_put hst
  have hW : ∀ c o, Writes [Access.bytes .update b 0 (size_chunk (chunkOf τ))] c o ↔
      c = b ∧ 0 ≤ o ∧ o < size_chunk (chunkOf τ) := by
    intro c o
    simp only [Writes, List.mem_singleton, Access.bytes.injEq]
    constructor
    · rintro ⟨_, _, _, _, ⟨rfl, rfl, rfl, rfl⟩, hr⟩; exact ⟨rfl, hr⟩
    · rintro ⟨hcb, hr⟩; exact ⟨.update, _, _, by decide, ⟨rfl, hcb, rfl, rfl⟩, hr⟩
  have hfree : ∀ {c lo hi}, Free [Access.bytes .update b 0 (size_chunk (chunkOf τ))] c lo hi → c = b →
      lo < size_chunk (chunkOf τ) → 0 < hi → lo = 0 ∧ hi = size_chunk (chunkOf τ) := by
    intro c lo hi hf hcb h₁ h₂
    obtain ⟨-, h₃, h₄⟩ := free_one.mp hf hcb.symm h₂ h₁
    exact ⟨h₃.symm, h₄.symm⟩
  have frame : ∀ {μ μ₁ : Mem} {v : Val} (n : Block), Mem.store (chunkOf τ) μ b 0 v = some μ₁ →
      Frame n (Writes [Access.bytes .update b 0 (size_chunk (chunkOf τ))]) μ μ₁ := fun n h =>
    (Mem.store_put h).frame fun i h₁ h₂ => (hW b i).mpr ⟨rfl, h₁, by
      rw [encode_val_length, ← size_chunk_conv] at h₂; omega⟩
  obtain ⟨z, rfl⟩ := num_of_load ha (Mem.load_type _ _ _ _ _ hl) ho hs
  have hnew : new = num (chunkOf τ) (z + delta d) := by
    rw [stepped_num ha] at hs
    exact (Option.some.inj hs).symm
  subst hnew
  -- the statement in another memory
  have run : ∀ m' y m₁', Mem.load (chunkOf τ) m' b 0 = some (num (chunkOf τ) y) →
      Mem.store (chunkOf τ) m' b 0 (num (chunkOf τ) (y + delta d)) = some m₁' →
      solid m' [Access.bytes .read b 0 (size_chunk (chunkOf τ))] = true →
      ((discard Γ m' (.mk (.EUnop op (.mk (.EVar x) t)) ty)).bind fun o =>
        match o with
        | (_, m, X) => some (r, m, X)) =
          some (r, m₁', [Access.bytes .update b 0 (size_chunk (chunkOf τ))]) := fun m' y m₁' hl' hst' hso =>
    (count_iff hop ht ha r).mpr ⟨b, _, _, hσ, hb, hl', num_defined τ y, stepped_num ha d y m', hst', rfl, by
      rw [if_pos hso]⟩
  -- what the variable holds after the store
  have stored : ∀ {μ μ₁ : Mem} {y : Int}, Mem.store (chunkOf τ) μ b 0 (num (chunkOf τ) y) = some μ₁ →
      Stored μ₁ b 0 (size_chunk (chunkOf τ)) y := by
    intro μ μ₁ y hst'
    refine ⟨chunkOf τ, hc, by omega, ?_, ?_⟩
    · rw [Mem.load_store_same _ _ _ _ _ _ hst', num_result]
    · rw [Mem.store_mem_contents _ _ _ _ _ _ hst', PMap.gss,
        ← encode_val_length (chunkOf τ) (num (chunkOf τ) y)]
      exact Mem.getN_setN_same _ _ _
  -- equal integers stay equal after a step
  have step_eq : ∀ {u w : Int}, num (chunkOf τ) u = num (chunkOf τ) w →
      num (chunkOf τ) (u + delta d) = num (chunkOf τ) (w + delta d) := by
    intro u w e
    have h₁ := stepped_num (K := Γ.names.toComposites) ha d u m
    rw [e, stepped_num ha d w m] at h₁
    exact (Option.some.inj h₁).symm
  have near : ∀ F P m', Near F P m m' →
      (∀ c o, Reads [Access.bytes .update b 0 (size_chunk (chunkOf τ))] c o ∨
        Writes [Access.bytes .update b 0 (size_chunk (chunkOf τ))] c o → F c o) →
      (∀ c lo hi d, P c lo hi d → Free [Access.bytes .update b 0 (size_chunk (chunkOf τ))] c lo hi) →
      ∃ m₁', ((discard Γ m' (.mk (.EUnop op (.mk (.EVar x) t)) ty)).bind fun o =>
        match o with
        | (_, m, X) => some (r, m, X)) =
          some (r, m₁', [Access.bytes .update b 0 (size_chunk (chunkOf τ))]) ∧ Near F P m₁ m₁' := by
    intro F P m' hn hF hP
    by_cases hw : ∃ lo hi d₀, P b lo hi d₀ ∧ lo < size_chunk (chunkOf τ) ∧ 0 < hi
    · -- the variable is one of the ranges
      obtain ⟨lo, hi, d₀, hP₀, h₁, h₂⟩ := hw
      obtain ⟨rfl, rfl⟩ := hfree (hP b lo hi d₀ hP₀) rfl h₁ h₂
      have at_var : ∀ d', P b 0 (size_chunk (chunkOf τ)) d' → ∃ w,
          Mem.load (chunkOf τ) m b 0 = some (num (chunkOf τ) w) ∧
          Mem.load (chunkOf τ) m' b 0 = some (num (chunkOf τ) (w + d')) ∧
          solid m' [Access.bytes .read b 0 (size_chunk (chunkOf τ))] = true := by
        intro d' hP'
        obtain ⟨-, -, w, ⟨c₁, hc₁, hs₁, hl₁, -⟩, ⟨c₂, hc₂, hs₂, hl₂, hb₂⟩⟩ := hn.moved _ _ _ _ hP'
        have e₁ : c₁ = chunkOf τ := chunk_unique hc₁ hc (by omega)
        have e₂ : c₂ = chunkOf τ := chunk_unique hc₂ hc (by omega)
        subst e₁
        subst e₂
        have hr := (Mem.load_valid_access _ _ _ _ _ hl₂).1
        rw [Int.zero_add] at hr
        refine ⟨w, hl₁, hl₂, solid_iff.mpr ⟨hr, ?_⟩⟩
        rwa [Int.sub_zero]
      obtain ⟨w₀, hl₀, hl₀', hso₀⟩ := at_var d₀ hP₀
      have hperm := (hn.moved _ _ _ _ hP₀).2.1
      have hva : Mem.valid_access m' (chunkOf τ) b 0 .Writable := by
        have hv := Mem.store_valid_access_3 _ _ _ _ _ _ hst
        refine ⟨fun o ho => ?_, hv.2⟩
        have := hv.1 o ho
        unfold Mem.perm at this ⊢
        rwa [hperm o ho.1 (by omega)]
      obtain ⟨m₁', hst'⟩ := Mem.valid_access_store m' (chunkOf τ) b 0 (num (chunkOf τ) (w₀ + d₀ + delta d)) hva
      have hp' := Mem.store_put hst'
      have kept : ∀ {c lo hi}, (c = b → lo < size_chunk (chunkOf τ) → 0 < hi → False) →
          Still m m₁ c lo hi ∧ Still m' m₁' c lo hi := fun hd => ⟨store_still hst hd, store_still hst' hd⟩
      refine ⟨m₁', run m' _ m₁' hl₀' hst' hso₀, by rw [hp.next, hp'.next, hn.next],
        fun c o hc => by rw [hp.access, hp'.access]; exact hn.byte c o hc,
        fun c hc => by rw [hp.access, hp'.access]; exact hn.block c hc,
        fun c o hperm' hFc hwi => ?_, fun c lo hi d' hP' => ?_⟩
      · obtain ⟨k, k'⟩ := kept (c := c) (lo := o) (hi := o + 1) fun hcb h₁ h₂ =>
          hwi ⟨0, _, d₀, hcb ▸ hP₀, by omega, h₁⟩
        rw [(k' o (Int.le_refl _) (by omega)).2, (k o (Int.le_refl _) (by omega)).2]
        exact hn.contents c o (by unfold Mem.perm at hperm' ⊢; rwa [← hp.access]) hFc hwi
      · obtain ⟨h₀, hpm, w, hx, hx'⟩ := hn.moved c lo hi d' hP'
        have hacc : ∀ o, lo ≤ o → o < hi → PMap.get c m₁'.mem_access o = PMap.get c m₁.mem_access o :=
          fun o h₁ h₂ => by rw [hp.access, hp'.access]; exact hpm o h₁ h₂
        by_cases hov : c = b ∧ lo < size_chunk (chunkOf τ) ∧ 0 < hi
        · obtain ⟨hcb, h₁, h₂⟩ := hov
          subst hcb
          obtain ⟨rfl, rfl⟩ := hfree (hP _ _ _ _ hP') rfl h₁ h₂
          obtain ⟨w', hl₁, hl₂, -⟩ := at_var d' hP'
          have e₁ := step_eq (Option.some.inj (hl.symm.trans hl₁))
          have e₂ := step_eq (Option.some.inj (hl₀'.symm.trans hl₂))
          refine ⟨h₀, hacc, w' + delta d, (stored hst).holds.of_num hc (by omega) ?_,
            (stored hst').holds.of_num hc (by omega) ?_⟩
          · rw [Mem.load_store_same _ _ _ _ _ _ hst, num_result, e₁]
          · rw [Mem.load_store_same _ _ _ _ _ _ hst', num_result, e₂,
              show w' + d' + delta d = w' + delta d + d' by omega]
        · obtain ⟨k, k'⟩ := kept (c := c) (lo := lo) (hi := hi) fun hcb h₁ h₂ => hov ⟨hcb, h₁, h₂⟩
          exact ⟨h₀, hacc, w, k.holds hx, k'.holds hx'⟩
    · -- no range at the variable
      have hin : ∀ c o, Within P c o → ¬ Writes [Access.bytes .update b 0 (size_chunk (chunkOf τ))] c o := by
        rintro c o ⟨lo, hi, d', hP', h₁, h₂⟩ hwr
        obtain ⟨rfl, h₃, h₄⟩ := (hW c o).mp hwr
        exact hw ⟨lo, hi, d', hP', by omega, by omega⟩
      have g := hn.agree
      have hG : ∀ i, 0 ≤ i → i < 0 + size_chunk (chunkOf τ) → F b i ∧ ¬ Within P b i := fun i h₁ h₂ =>
        ⟨hF b i (.inr ((hW b i).mpr ⟨rfl, h₁, by omega⟩)), fun hwi =>
          hin b i hwi ((hW b i).mpr ⟨rfl, h₁, by omega⟩)⟩
      have hl' : Mem.load (chunkOf τ) m' b 0 = some (num (chunkOf τ) z) := by rw [g.load hG]; exact hl
      obtain ⟨m₁', hst', g₁⟩ := g.store hst hG
      have hso' : solid m' [Access.bytes .read b 0 (size_chunk (chunkOf τ))] = true := by
        rw [g.solid fun o h₁ h₂ => hG o h₁ (by omega)]; exact hsol
      refine ⟨m₁', run m' z m₁' hl' hst' hso', hn.rest g₁ (Mem.Frame.rest (frame m.nextblock hst))
        (Mem.Frame.rest (frame m.nextblock hst')) (fun c lo hi d' hP' => ?_) hin⟩
      obtain ⟨-, -, w, hx, -⟩ := hn.moved c lo hi d' hP'
      exact hx.valid
  refine ⟨fun _ _ h => absurd h Reads.nil, fun _ _ h => absurd h Writes.nil,
    fun n _ => Mem.Frame.rest (frame n hst), fun _ => .of_access hp.access, fun _ => .of_access hp.access,
    fun F m' hs hF => ?_, fun _ _ _ _ => Free.nil, near, fun c lo hi hv hfr => ?_⟩
  · obtain ⟨m₁', e, g⟩ := near F _ m' hs.near hF fun _ _ _ _ h => h.elim
    exact ⟨m₁', e, g.to_agree⟩
  · by_cases hov : c = b ∧ lo < size_chunk (chunkOf τ) ∧ 0 < hi
    · obtain ⟨hcb, h₁, h₂⟩ := hov
      subst hcb
      obtain ⟨rfl, rfl⟩ := hfree hfr rfl h₁ h₂
      exact .inl ⟨Int.le_refl _, fun o _ _ => by rw [hp.access], z, z + delta d,
        ⟨chunkOf τ, hc, by omega, hl, hbytes hsol⟩, stored hst⟩
    · refine .inr ⟨store_still hst fun hcb h₁ h₂ => hov ⟨hcb, h₁, h₂⟩, fun o h₁ h₂ hwr => ?_⟩
      obtain ⟨rfl, h₃, h₄⟩ := (hW c o).mp hwr
      exact absurd ⟨rfl, by omega, by omega⟩ hov

/-- An expression statement is local. Its value is dropped: a counting statement gives another
    value in a memory where its variable is moved. -/
theorem drop_local (hφ : LocalOracle Γ.call calm) (e : C.exp) {β : Type} (r : β) :
    Local (fun m => (discard Γ m e).bind fun o =>
        match o with
        | (_, m, X) => some (r, m, X)) calm := by
  cases hc : counts Γ.names e with
  | false =>
    have : (fun m => (discard Γ m e).bind fun o =>
        match o with
        | (_, m, X) => some (r, m, X)) = fun m => (value Γ m e).bind fun o =>
        match o with
        | (_, m, X) => some (r, m, X) := by
      funext m; rw [discard_value hc]
    rw [this]
    exact After.bind (value_local hφ e) fun _ _ => by logs
  | true =>
    obtain ⟨op, x, t, ty, d, first, τ, rfl, hop, ht, ha⟩ := counts_iff.mp hc
    exact count_local hop ht ha r (After.bind (value_local hφ _) fun _ _ => by logs)

end LCC.Cparser.CSemantics.Objects
