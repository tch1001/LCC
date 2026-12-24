/-
  Models of external functions that read and write memory, such as `memcpy`
  and `strcpy`. A function reads bytes at its pointer arguments, as a
  `Reader`, and then decides what to write there. It can write bytes, or copy
  a piece of memory without looking at it, with its pointers and indeterminate
  bytes. It can return a number, a null pointer or a pointer next to one of its
  arguments. A `Library` is the case without writes.
-/
import LCC.Cparser.ObjectModel

namespace LCC.Cparser.CSemantics.Objects
open Mem (Agree)

/-! ## Effects -/

/-- What goes to a place in memory. -/
inductive Piece where
  | bytes (xs : List Byte)
  /-- The `n` bytes at offset `o` from argument `i`. -/
  | copy (i : Nat) (o : Int) (n : Nat)

inductive Result where
  | number (v : Val)
  /-- Offset `o` from argument `i`. -/
  | pointer (i : Nat) (o : Int)

/-- A result, pieces for places at offsets from pointer arguments, in this
    order, and a line for the outside. -/
structure Effect where
  value : Result
  writes : List (Nat × Int × Piece) := []
  output : Option (String × List Eventval) := none

/-- External functions by name, signature and arguments. -/
abbrev Writer := String → Signature → List Arg → Reader Effect

/-- The place at offset `o` from argument `i`. -/
def target (vs : List Val) (i : Nat) (o : Int) : Option (Block × Int) :=
  match vs[i]? with
  | some (.Vptr b p) => some (b, POfs.unsigned (POfs.add p (POfs.repr o)))
  | _ => none

def Piece.fetch (vs : List Val) (m : Mem) : Piece → Option (List Memval × Log)
  | .bytes xs => some (inj_bytes xs, [])
  | .copy _ _ 0 => some ([], [])
  | .copy i o (n+1) => do
      let (b, q) ← target vs i o
      let ys ← Mem.loadbytes m b q (n+1 : Nat)
      return (ys, [.bytes .read b q (q + (n+1 : Nat))])

/-- Write one piece. An empty piece needs no valid place. -/
def deposit (vs : List Val) (w : Nat × Int × Piece) (m : Mem) : Option (Mem × Log) := do
  let (ys, X) ← w.2.2.fetch vs m
  match ys with
  | [] => return (m, X)
  | y :: ys =>
    let (b, q) ← target vs w.1 w.2.1
    let m' ← Mem.storebytes m b q (y :: ys)
    return (m', X ++ [.bytes .write b q (q + (y :: ys).length)])

def deposits (vs : List Val) : List (Nat × Int × Piece) → Mem → Option (Mem × Log)
  | [], m => some (m, [])
  | w :: ws, m => do
      let (m₁, X) ← deposit vs w m
      let (m₂, Y) ← deposits vs ws m₁
      return (m₂, X ++ Y)

/-- The result has the type of the function. -/
def Result.get (vs : List Val) (t : Xtype) : Result → Option Val
  | .number v => if numeric v t || (v == Vnullptr && t == .Xptr) then some v else none
  | .pointer i o =>
      match vs[i]?, t with
      | some (.Vptr b p), .Xptr => some (.Vptr b (POfs.add p (POfs.repr o)))
      | _, _ => none

def Effect.log (e : Effect) : Log := (e.output.map fun a => .event (.Event_annot a.1 a.2)).toList

def Writer.model (W : Writer) : Model := fun name sg vs m => do
  let as ← vs.mapM Arg.of
  let (e, X) ← (W name sg as).run vs m
  let v ← e.value.get vs sg.sig_res
  let (m', Y) ← deposits vs e.writes m
  return (v, m', X ++ Y ++ e.log)

theorem Writer.model_iff {W : Writer} {name : String} {sg : Signature} {vs : List Val} {m m' : Mem}
    {v : Val} {Z : Log} : W.model name sg vs m = some (v, m', Z) ↔ ∃ as e X Y, vs.mapM Arg.of = some as ∧
      (W name sg as).run vs m = some (e, X) ∧ e.value.get vs sg.sig_res = some v ∧
      deposits vs e.writes m = some (m', Y) ∧ Z = X ++ Y ++ e.log := by
  unfold Writer.model
  constructor
  · intro h
    obtain ⟨as, has, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨e, X⟩, hr, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨m', Y⟩, hd, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    exact ⟨as, e, X, Y, has, hr, hv, hd, rfl⟩
  · rintro ⟨as, e, X, Y, has, hr, hv, hd, rfl⟩
    simp only [has, hr, hv, hd, Option.bind_eq_bind, Option.bind_some]
    rfl

/-! ## One piece, as steps of the memory model -/

theorem target_iff {vs : List Val} {i : Nat} {o : Int} {b : Block} {q : Int} :
    target vs i o = some (b, q) ↔ ∃ p, vs[i]? = some (.Vptr b p) ∧ q = POfs.unsigned (POfs.add p (POfs.repr o)) := by
  unfold target
  constructor
  · intro h
    split at h
    · rename_i b p hv; cases h; exact ⟨p, hv, rfl⟩
    · cases h
  · rintro ⟨p, hv, rfl⟩
    rw [hv]

/-- What a piece holds, with the accesses. -/
inductive Piece.Holds (vs : List Val) (m : Mem) : Piece → List Memval → Log → Prop where
  | bytes (xs : List Byte) : Holds vs m (.bytes xs) (inj_bytes xs) []
  | none (i : Nat) (o : Int) : Holds vs m (.copy i o 0) [] []
  | copy {i : Nat} {o : Int} {n : Nat} {b : Block} {q : Int} {ys : List Memval} : target vs i o = some (b, q) →
      Mem.loadbytes m b q (n+1 : Nat) = some ys →
      Holds vs m (.copy i o (n+1)) ys [.bytes .read b q (q + (n+1 : Nat))]

theorem Piece.fetch_iff {vs : List Val} {m : Mem} {w : Piece} {ys : List Memval} {X : Log} :
    w.fetch vs m = some (ys, X) ↔ w.Holds vs m ys X := by
  constructor
  · intro h
    unfold fetch at h
    split at h
    · cases h; exact .bytes _
    · cases h; exact .none _ _
    · obtain ⟨⟨b, q⟩, hp, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨ys, hl, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      exact .copy hp hl
  · intro h
    cases h with
    | bytes => rfl
    | none => rfl
    | copy hp hl =>
      simp only [fetch, hp, Option.bind_eq_bind, Option.bind_some, hl]
      rfl

/-- One write: nothing, or some bytes at a place. -/
inductive Deposit (vs : List Val) (w : Nat × Int × Piece) (m : Mem) : Mem → Log → Prop where
  | none {X : Log} : w.2.2.Holds vs m [] X → Deposit vs w m m X
  | some {b : Block} {q : Int} {ys : List Memval} {m' : Mem} {X : Log} : w.2.2.Holds vs m ys X → 0 < ys.length →
      target vs w.1 w.2.1 = some (b, q) → Mem.storebytes m b q ys = some m' →
      Deposit vs w m m' (X ++ [.bytes .write b q (q + ys.length)])

theorem deposit_iff {vs : List Val} {w : Nat × Int × Piece} {m m' : Mem} {X : Log} :
    deposit vs w m = some (m', X) ↔ Deposit vs w m m' X := by
  constructor
  · intro h
    unfold deposit at h
    obtain ⟨⟨ys, Y⟩, hf, h⟩ := Option.bind_eq_some_iff.mp h
    have hf := Piece.fetch_iff.mp hf
    dsimp only at h
    split at h
    · cases h; exact .none hf
    · obtain ⟨⟨b, q⟩, hp, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨m₁, hs, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      exact .some hf (Nat.succ_pos _) hp hs
  · intro h
    cases h with
    | none hf =>
      simp only [deposit, Piece.fetch_iff.mpr hf, Option.bind_eq_bind, Option.bind_some]
      rfl
    | @some b q ys _ Y hf hn hp hs =>
      cases ys with
      | nil => cases hn
      | cons y ys =>
        simp only [deposit, Piece.fetch_iff.mpr hf, Option.bind_eq_bind, Option.bind_some, hp, hs]
        rfl

theorem deposits_cons {vs : List Val} {w : Nat × Int × Piece} {ws : List (Nat × Int × Piece)} {m m' : Mem}
    {Z : Log} : deposits vs (w :: ws) m = some (m', Z) ↔ ∃ m₁ X Y, Deposit vs w m m₁ X ∧
      deposits vs ws m₁ = some (m', Y) ∧ Z = X ++ Y := by
  simp only [deposits, Option.bind_eq_bind, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨⟨m₁, X⟩, h, ⟨m₂, Y⟩, h', eq⟩
    cases eq
    exact ⟨m₁, X, Y, deposit_iff.mp h, h', rfl⟩
  · rintro ⟨m₁, X, Y, h, h', rfl⟩
    exact ⟨(m₁, X), deposit_iff.mpr h, (m', Y), h', rfl⟩

/-- Writes keep the blocks and all permissions. -/
structure Kept (m m' : Mem) : Prop where
  next : m'.nextblock = m.nextblock
  perm : ∀ b o k p, Mem.perm m' b o k p ↔ Mem.perm m b o k p

theorem Kept.refl (m : Mem) : Kept m m := ⟨rfl, fun _ _ _ _ => .rfl⟩

theorem Kept.trans {m m₁ m₂ : Mem} (h : Kept m m₁) (k : Kept m₁ m₂) : Kept m m₂ :=
  ⟨k.next.trans h.next, fun b o q p => (k.perm b o q p).trans (h.perm b o q p)⟩

theorem Kept.store {m m' : Mem} {b : Block} {q : Int} {ys : List Memval} (h : Mem.storebytes m b q ys = some m') :
    Kept m m' :=
  ⟨Mem.nextblock_storebytes _ _ _ _ _ h,
    fun _ _ _ _ => ⟨Mem.perm_storebytes_2 _ _ _ _ _ h _ _ _ _, Mem.perm_storebytes_1 _ _ _ _ _ h _ _ _ _⟩⟩

theorem Deposit.kept {vs : List Val} {w : Nat × Int × Piece} {m m' : Mem} {X : Log} (h : Deposit vs w m m' X) :
    Kept m m' := by
  cases h with
  | none => exact .refl m
  | some _ _ _ hs => exact .store hs

/-- Nothing changes at places without the permission to write. -/
theorem Deposit.unchanged {vs : List Val} {w : Nat × Int × Piece} {m m' : Mem} {X : Log} (h : Deposit vs w m m' X)
    {P : Block → Int → Prop} (hP : ∀ b o, P b o → ¬ Mem.perm m b o .Cur .Writable) : Mem.unchanged_on P m m' := by
  cases h with
  | none => exact Mem.unchanged_on_refl _ _
  | some _ _ _ hs =>
    exact Mem.storebytes_unchanged_on P hs fun i h₁ h₂ hp =>
      hP _ _ hp (Mem.storebytes_range_perm _ _ _ _ _ hs i ⟨h₁, h₂⟩)

theorem deposits_kept {vs : List Val} : ∀ {ws : List (Nat × Int × Piece)} {m m' : Mem} {X : Log},
    deposits vs ws m = some (m', X) → Kept m m'
  | [], _, _, _, h => by cases h; exact .refl _
  | w :: ws, _, _, _, h => by
      obtain ⟨_, _, _, h₁, h₂, _⟩ := deposits_cons.mp h
      exact h₁.kept.trans (deposits_kept h₂)

theorem deposits_unchanged {vs : List Val} {P : Block → Int → Prop} :
    ∀ {ws : List (Nat × Int × Piece)} {m m' : Mem} {X : Log}, deposits vs ws m = some (m', X) →
      (∀ b o, P b o → ¬ Mem.perm m b o .Cur .Writable) → Mem.unchanged_on P m m'
  | [], _, _, _, h, _ => by cases h; exact Mem.unchanged_on_refl _ _
  | w :: ws, _, _, _, h, hP => by
      obtain ⟨_, _, _, h₁, h₂, _⟩ := deposits_cons.mp h
      exact Mem.unchanged_on_trans (h₁.unchanged hP)
        (deposits_unchanged h₂ fun b o hp h => hP b o hp ((h₁.kept.perm b o _ _).mp h))

/-! ## Events -/

theorem Piece.Holds.events {vs : List Val} {m : Mem} {w : Piece} {ys : List Memval} {X : Log}
    (h : w.Holds vs m ys X) : Objects.events X = [] := by cases h <;> rfl

theorem Deposit.events {vs : List Val} {w : Nat × Int × Piece} {m m' : Mem} {X : Log} (h : Deposit vs w m m' X) :
    Objects.events X = [] := by
  cases h with
  | none hf => exact hf.events
  | some hf => rw [events_append, hf.events]; rfl

theorem deposits_events {vs : List Val} : ∀ {ws : List (Nat × Int × Piece)} {m m' : Mem} {X : Log},
    deposits vs ws m = some (m', X) → events X = []
  | [], _, _, _, h => by cases h; rfl
  | w :: ws, _, _, _, h => by
      obtain ⟨_, _, _, h₁, h₂, rfl⟩ := deposits_cons.mp h
      rw [events_append, h₁.events, deposits_events h₂]; rfl

/-! ## Injected memories -/

/-- The same accesses in the blocks of an injected memory. -/
inductive Shifted (f : Val.Meminj) : Access → Access → Prop where
  | mk {k : Touch} {b b' : Block} {d lo hi : Int} : f b = some (b', d) →
      Shifted f (.bytes k b lo hi) (.bytes k b' (lo + d) (hi + d))

abbrev Shifts (f : Val.Meminj) : Log → Log → Prop := ListForall2 (Shifted f)

theorem Shifts.append {f : Val.Meminj} {X X' Y Y' : Log} (h : Shifts f X X') (k : Shifts f Y Y') :
    Shifts f (X ++ Y) (X' ++ Y') := by
  induction h with
  | nil => exact k
  | cons ha _ ih => exact .cons ha ih

variable {f : Val.Meminj} {vs vs' : List Val} {m m' : Mem}

theorem target_inject (hm : Mem.inject f m m') (hvs : ListForall2 (Val.inject f) vs vs') {i : Nat} {o : Int}
    {b : Block} {q : Int} (h : target vs i o = some (b, q)) (hp : Mem.perm m b q .Cur .Nonempty) :
    ∃ b' d, f b = some (b', d) ∧ target vs' i o = some (b', q + d) := by
  obtain ⟨p, hv, rfl⟩ := target_iff.mp h
  obtain ⟨v', hv', hi⟩ := forall2_get hvs hv
  cases hi with
  | inject_ptr _ _ b' p' d hf he =>
    refine ⟨b', d, hf, target_iff.mpr ⟨p', hv', ?_⟩⟩
    rw [he, POfs.add_assoc, POfs.add_commut (POfs.repr d), ← POfs.add_assoc]
    exact (Mem.address_inject hm hp hf).symm

theorem Piece.Holds.inject (hm : Mem.inject f m m') (hvs : ListForall2 (Val.inject f) vs vs') {w : Piece}
    {ys : List Memval} {X : Log} (h : w.Holds vs m ys X) :
    ∃ ys' X', w.Holds vs' m' ys' X' ∧ ListForall2 (memval_inject f) ys ys' ∧ Shifts f X X' := by
  cases h with
  | bytes xs => exact ⟨_, _, .bytes xs, inj_bytes_inject f xs, .nil⟩
  | none i o => exact ⟨_, _, .none i o, .nil, .nil⟩
  | @copy i o n b q ys ht hl =>
    obtain ⟨b', d, hf, ht'⟩ := target_inject hm hvs ht (Mem.perm_implies _ _ _ _ _ _
      (Mem.loadbytes_range_perm _ _ _ _ _ hl q (by omega)) (.perm_any_N _))
    obtain ⟨ys', hl', hy⟩ := Mem.loadbytes_inject hm hl hf
    refine ⟨ys', _, .copy ht' hl', hy, .cons ?_ .nil⟩
    rw [Int.add_right_comm]
    exact .mk hf

theorem forall2_length {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β} (h : ListForall2 R xs ys) :
    ys.length = xs.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem Deposit.inject (hm : Mem.inject f m m') (hvs : ListForall2 (Val.inject f) vs vs')
    {w : Nat × Int × Piece} {m₁ : Mem} {X : Log} (h : Deposit vs w m m₁ X) :
    ∃ m₁' X', Deposit vs' w m' m₁' X' ∧ Mem.inject f m₁ m₁' ∧ Shifts f X X' ∧
      Mem.unchanged_on (loc_unmapped f) m m₁ ∧ Mem.unchanged_on (loc_out_of_reach f m) m' m₁' := by
  cases h with
  | none hf =>
    obtain ⟨ys', X', hf', hy, hX⟩ := hf.inject hm hvs
    cases hy
    exact ⟨m', X', .none hf', hm, hX, Mem.unchanged_on_refl _ _, Mem.unchanged_on_refl _ _⟩
  | @some b q ys _ Y hh hn ht hs =>
    have hw := Mem.storebytes_range_perm _ _ _ _ _ hs
    have hp : ∀ i, q ≤ i → i < q + ys.length → Mem.perm m b i .Cur .Nonempty := fun i h₁ h₂ =>
      Mem.perm_implies _ _ _ _ _ _ (hw i ⟨h₁, h₂⟩) (.perm_any_N _)
    obtain ⟨ys', X', hh', hy, hX⟩ := hh.inject hm hvs
    obtain ⟨b', d, hf, ht'⟩ := target_inject hm hvs ht (hp q (by omega) (by omega))
    obtain ⟨m₁', hs', hi⟩ := Mem.storebytes_mapped_inject hm hs hf hy
    have hl := forall2_length hy
    refine ⟨m₁', _, .some hh' (by omega) ht' hs', hi, hX.append (.cons ?_ .nil), ?_, ?_⟩
    · rw [hl, Int.add_right_comm]; exact .mk hf
    · refine Mem.storebytes_unchanged_on _ hs fun i _ _ hu => ?_
      rw [loc_unmapped, hf] at hu; contradiction
    · refine Mem.storebytes_unchanged_on _ hs' fun i h₁ h₂ hu => ?_
      exact hu b d hf (Mem.perm_cur_max _ _ _ _ (hp (i - d) (by omega) (by omega)))

theorem deposits_inject (hvs : ListForall2 (Val.inject f) vs vs') : ∀ {ws : List (Nat × Int × Piece)}
    {m m' m₁ : Mem} {X : Log}, Mem.inject f m m' → deposits vs ws m = some (m₁, X) →
    ∃ m₁' X', deposits vs' ws m' = some (m₁', X') ∧ Mem.inject f m₁ m₁' ∧ Shifts f X X' ∧
      Mem.unchanged_on (loc_unmapped f) m m₁ ∧ Mem.unchanged_on (loc_out_of_reach f m) m' m₁'
  | [], _, m', _, _, hm, h => by
      cases h
      exact ⟨m', [], rfl, hm, .nil, Mem.unchanged_on_refl _ _, Mem.unchanged_on_refl _ _⟩
  | w :: ws, m, m', _, _, hm, h => by
      obtain ⟨m₂, X, Y, h₁, h₂, rfl⟩ := deposits_cons.mp h
      obtain ⟨m₂', X', h₁', hm₂, hX, hu, hr⟩ := h₁.inject hm hvs
      obtain ⟨m₁', Y', h₂', hm₁, hY, hu', hr'⟩ := deposits_inject hvs hm₂ h₂
      refine ⟨m₁', _, deposits_cons.mpr ⟨m₂', X', Y', h₁', h₂', rfl⟩, hm₁, hX.append hY,
        Mem.unchanged_on_trans hu hu', Mem.unchanged_on_trans hr (Mem.unchanged_on_implies _ _ _ _ hr' ?_)⟩
      intro b o hb _ b₀ d hf hp
      exact hb b₀ d hf ((h₁.kept.perm _ _ _ _).mp hp)

theorem Result.get_inject (hvs : ListForall2 (Val.inject f) vs vs') {t : Xtype} {r : Result} {v : Val}
    (h : r.get vs t = some v) : ∃ v', r.get vs' t = some v' ∧ Val.inject f v v' := by
  cases r with
  | number x =>
    unfold get at h
    dsimp only at h
    split at h
    · rename_i hn
      cases h
      refine ⟨v, by unfold get; dsimp only; rw [if_pos hn], ?_⟩
      rcases Bool.or_eq_true_iff.mp hn with hn | hn
      · exact numeric_inject hn
      · cases eq_of_beq (Bool.and_eq_true_iff.mp hn).1
        exact .inject_long _
    · cases h
  | pointer i o =>
    unfold get at h ⊢
    dsimp only at h ⊢
    split at h
    · rename_i b p hv
      cases h
      obtain ⟨v', hv', hi⟩ := forall2_get hvs hv
      cases hi with
      | inject_ptr _ _ b' p' d hf he =>
        rw [hv']
        refine ⟨_, rfl, .inject_ptr _ _ _ _ d hf ?_⟩
        rw [he, POfs.add_assoc, POfs.add_commut (POfs.repr d), ← POfs.add_assoc]
    · cases h

theorem Result.get_type {t : Xtype} {r : Result} {v : Val} (h : r.get vs t = some v) : Val.has_rettype v t := by
  cases r with
  | number x =>
    unfold get at h
    dsimp only at h
    split at h
    · rename_i hn
      cases h
      rcases Bool.or_eq_true_iff.mp hn with hn | hn
      · exact numeric_type hn
      · obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp hn
        cases eq_of_beq h₁
        cases t <;> first | exact absurd h₂ (by decide) | trivial
    · cases h
  | pointer i o =>
    unfold get at h
    dsimp only at h
    split at h
    · cases h; trivial
    · cases h

/-- A run of the tree in an injected memory. -/
theorem Reader.run_inject {α : Type} (hm : Mem.inject f m m') (hvs : ListForall2 (Val.inject f) vs vs') :
    ∀ (r : Reader α) {a : α} {X : Log}, r.run vs m = some (a, X) →
      ∃ X', r.run vs' m' = some (a, X') ∧ Shifts f X X'
  | .done _, _, _, h => by cases h; exact ⟨[], rfl, .nil⟩
  | .fail, _, _, h => by cases h
  | .read i o k, a, X, h => by
      obtain ⟨x, c, Y, h₁, h₂, rfl⟩ := Reader.run_iff.mp h
      obtain ⟨b, b', q, d, rfl, hf, h₁'⟩ := byte_inject hm hvs h₁
      obtain ⟨Y', h₂', hY⟩ := run_inject hm hvs (k x) h₂
      refine ⟨_, Reader.run_iff.mpr ⟨x, _, Y', h₁', h₂', rfl⟩, .cons ?_ hY⟩
      rw [Int.add_right_comm]
      exact .mk hf

/-- The complete call in an injected memory. -/
theorem Writer.model_inject {W : Writer} {name : String} {sg : Signature} {m₁ : Mem} {v : Val} {Z : Log}
    (hm : Mem.inject f m m') (hvs : ListForall2 (Val.inject f) vs vs') (h : W.model name sg vs m = some (v, m₁, Z)) :
    ∃ v' m₁' X X' e, W.model name sg vs' m' = some (v', m₁', X' ++ Effect.log e) ∧ Z = X ++ e.log ∧ Shifts f X X' ∧
      Val.inject f v v' ∧ Mem.inject f m₁ m₁' ∧ Kept m m₁ ∧ Kept m' m₁' ∧
      Mem.unchanged_on (loc_unmapped f) m m₁ ∧ Mem.unchanged_on (loc_out_of_reach f m) m' m₁' := by
  obtain ⟨as, e, X, Y, has, hr, hv, hd, rfl⟩ := Writer.model_iff.mp h
  obtain ⟨X', hr', hX⟩ := Reader.run_inject hm hvs _ hr
  obtain ⟨v', hv', hi⟩ := Result.get_inject hvs hv
  obtain ⟨m₁', Y', hd', hm₁, hY, hu, hu'⟩ := deposits_inject hvs hm hd
  exact ⟨v', m₁', _, _, e, Writer.model_iff.mpr ⟨as, e, X', Y', args_inject has hvs, hr', hv', hd', rfl⟩, rfl,
    hX.append hY, hi, hm₁, deposits_kept hd, deposits_kept hd', hu, hu'⟩

/-! ## Related memories of the typed semantics -/

theorem Shifts.log {w : World} {X X' : Log} (h : Shifts w.map X X') : LogRel w X X' := by
  induction h with
  | nil => exact .nil
  | cons ha _ ih =>
    refine .cons ?_ ih
    cases ha with
    | mk hf =>
      cases w.ren.delta hf
      rw [Int.add_zero, Int.add_zero]
      exact .bytes hf

theorem LogRel.effect {w : World} (e : Effect) : LogRel w e.log e.log := by
  unfold Effect.log
  cases e.output with
  | none => exact .nil
  | some e => exact .cons .event .nil

/-- These functions treat related memories alike. -/
theorem Writer.natural (W : Writer) : W.model.Natural := by
  rintro name sg w vs vs' hvs ⟨v, m, Z⟩ h
  obtain ⟨v', m', X, X', e, h', rfl, hX, hv, hm, hk, hk', -, -⟩ := Writer.model_inject w.inj hvs h
  obtain ⟨u, hu, hmap, rfl, rfl⟩ := w.write hm hk.next hk'.next fun b o k p => (hk'.perm b o k p)
  exact ⟨(v', u.right, X' ++ e.log), h', u, hu, rfl, rfl, (hX.log.append (.effect e)).mono hu,
    by unfold World.rel; rw [hmap]; exact hv⟩

/-! ## Extended memories -/

theorem target_extends (hvs : Val.lessdef_list vs vs') {i : Nat} {o : Int} {r : Block × Int}
    {as : List Arg} (has : vs.mapM Arg.of = some as) (h : target vs i o = some r) : target vs' i o = some r := by
  rwa [args_lessdef has hvs]

theorem Piece.Holds.extends (hm : Mem.extends m m') {w : Piece} {ys : List Memval} {X : Log}
    (h : w.Holds vs m ys X) : ∃ ys', w.Holds vs m' ys' X ∧ ListForall2 memval_lessdef ys ys' := by
  cases h with
  | bytes xs => exact ⟨_, .bytes xs, inj_bytes_inject _ xs⟩
  | none i o => exact ⟨_, .none i o, .nil⟩
  | copy ht hl =>
    obtain ⟨ys', hl', hy⟩ := Mem.loadbytes_extends hm hl
    exact ⟨ys', .copy ht hl', hy⟩

theorem Deposit.extends (hm : Mem.extends m m') {w : Nat × Int × Piece} {m₁ : Mem} {X : Log}
    (h : Deposit vs w m m₁ X) : ∃ m₁', Deposit vs w m' m₁' X ∧ Mem.extends m₁ m₁' ∧
      Mem.unchanged_on (loc_out_of_bounds m) m' m₁' := by
  cases h with
  | none hh =>
    obtain ⟨ys', hh', hy⟩ := hh.extends hm
    cases hy
    exact ⟨m', .none hh', hm, Mem.unchanged_on_refl _ _⟩
  | @some b q ys _ Y hh hn ht hs =>
    obtain ⟨ys', hh', hy⟩ := hh.extends hm
    obtain ⟨m₁', hs', he⟩ := Mem.storebytes_within_extends hm hs hy
    have hl := forall2_length hy
    refine ⟨m₁', by rw [← hl]; exact .some hh' (by omega) ht hs', he, ?_⟩
    refine Mem.storebytes_unchanged_on _ hs' fun i h₁ h₂ hu => hu ?_
    exact Mem.perm_cur_max _ _ _ _ (Mem.perm_implies _ _ _ _ _ _
      (Mem.storebytes_range_perm _ _ _ _ _ hs i ⟨h₁, by omega⟩) (.perm_any_N _))

theorem deposits_extends : ∀ {ws : List (Nat × Int × Piece)} {m m' m₁ : Mem} {X : Log}, Mem.extends m m' →
    deposits vs ws m = some (m₁, X) → ∃ m₁', deposits vs ws m' = some (m₁', X) ∧ Mem.extends m₁ m₁' ∧
      Mem.unchanged_on (loc_out_of_bounds m) m' m₁'
  | [], _, m', _, _, hm, h => by cases h; exact ⟨m', rfl, hm, Mem.unchanged_on_refl _ _⟩
  | w :: ws, m, m', _, _, hm, h => by
      obtain ⟨m₂, X, Y, h₁, h₂, rfl⟩ := deposits_cons.mp h
      obtain ⟨m₂', h₁', hm₂, hu⟩ := h₁.extends hm
      obtain ⟨m₁', h₂', hm₁, hu'⟩ := deposits_extends hm₂ h₂
      refine ⟨m₁', deposits_cons.mpr ⟨m₂', X, Y, h₁', h₂', rfl⟩, hm₁,
        Mem.unchanged_on_trans hu (Mem.unchanged_on_implies _ _ _ _ hu' fun b o hb _ hp => ?_)⟩
      exact hb ((h₁.kept.perm _ _ _ _).mp hp)

/-! ## Locality -/

theorem Piece.Holds.agree {F : Block → Int → Prop} (hs : Agree F m m') {w : Piece} {ys : List Memval} {X : Log}
    (h : w.Holds vs m ys X) (hF : ∀ b o, Reads X b o → F b o) : w.Holds vs m' ys X := by
  cases h with
  | bytes xs => exact .bytes xs
  | none i o => exact .none i o
  | copy ht hl =>
    refine .copy ht ?_
    rw [← hl]
    exact hs.loadbytes fun j h₁ h₂ => hF _ j ⟨_, _, by simp, h₁, h₂⟩

theorem Piece.Holds.silent {w : Piece} {ys : List Memval} {X : Log} (h : w.Holds vs m ys X) (b : Block) (o : Int) :
    ¬ Writes X b o := by
  cases h with
  | copy =>
    rintro ⟨_, _, _, hk, hm, _⟩
    simp only [List.mem_singleton, Access.bytes.injEq] at hm
    exact hk hm.1
  | _ => exact Writes.nil

/-- What the locality of a call needs from its writes. -/
structure Kin (X : Log) (m m₁ : Mem) : Prop where
  frame : ∀ n, Mem.Frame n (Writes X) m m₁
  access : m₁.mem_access = m.mem_access

theorem Deposit.local {w : Nat × Int × Piece} {m₁ : Mem} {X : Log} (h : Deposit vs w m m₁ X) :
    Kin X m m₁ ∧ ∀ F m', Agree F m m' → (∀ b o, Reads X b o → F b o) →
      ∃ m₁', Deposit vs w m' m₁' X ∧ Agree (grow F X) m₁ m₁' := by
  cases h with
  | none hh =>
    exact ⟨⟨fun _ => .refl, rfl⟩, fun F m' hs hF => ⟨m', .none (hh.agree hs hF),
      hs.mono fun b o _ h => h.elim id fun h => absurd h (hh.silent b o)⟩⟩
  | @some b q ys _ Y hh hn ht hs =>
    have hp := Mem.storebytes_put hs
    have hw : ∀ i, q ≤ i → i < q + ys.length → Writes (Y ++ [.bytes .write b q (q + ys.length)]) b i :=
      fun i h₁ h₂ => ⟨.write, _, _, by decide, by simp, h₁, h₂⟩
    refine ⟨⟨fun n => hp.frame fun i h₁ h₂ => hw i h₁ h₂, hp.access⟩, fun F m' ha hF => ?_⟩
    obtain ⟨m₁', hs'⟩ := ha.storebytes hs
    refine ⟨m₁', .some (hh.agree ha fun b o h => hF b o (Reads.append.mpr (.inl h))) hn ht hs',
      hp.same (Mem.storebytes_put hs') ha fun c i hc => hc.imp id fun hc => ?_⟩
    rcases Writes.append.mp hc with hc | ⟨_, _, _, _, hm, h₁, h₂⟩
    · exact absurd hc (hh.silent c i)
    · simp only [List.mem_singleton, Access.bytes.injEq] at hm
      obtain ⟨_, rfl, rfl, rfl⟩ := hm
      exact ⟨rfl, h₁, h₂⟩

theorem deposits_local : ∀ {ws : List (Nat × Int × Piece)} {m m₁ : Mem} {X : Log}, deposits vs ws m = some (m₁, X) →
    Kin X m m₁ ∧ ∀ F m', Agree F m m' → (∀ b o, Reads X b o → F b o) →
      ∃ m₁', deposits vs ws m' = some (m₁', X) ∧ Agree (grow F X) m₁ m₁'
  | [], _, _, _, h => by
      cases h
      exact ⟨⟨fun _ => .refl, rfl⟩, fun F m' hs _ => ⟨m', rfl, hs.mono fun b o _ h => h.elim id fun h =>
        absurd h Writes.nil⟩⟩
  | w :: ws, m, m₁, _, h => by
      obtain ⟨m₂, X, Y, h₁, h₂, rfl⟩ := deposits_cons.mp h
      obtain ⟨k₁, s₁⟩ := h₁.local
      obtain ⟨k₂, s₂⟩ := deposits_local h₂
      refine ⟨⟨fun n => ((k₁.frame n).trans (k₂.frame n)).mono fun _ _ _ => Writes.append.mpr,
        k₂.access.trans k₁.access⟩, fun F m' hs hF => ?_⟩
      obtain ⟨m₂', h₁', hs₂⟩ := s₁ F m' hs fun b o h => hF b o (Reads.append.mpr (.inl h))
      obtain ⟨m₁', h₂', hs₁⟩ := s₂ _ m₂' hs₂ fun b o h => .inl (hF b o (Reads.append.mpr (.inr h)))
      refine ⟨m₁', deposits_cons.mpr ⟨m₂', X, Y, h₁', h₂', rfl⟩, hs₁.mono fun b o _ h => ?_⟩
      rcases h with h | h
      · exact .inl (.inl h)
      · exact (Writes.append.mp h).elim (fun h => .inl (.inr h)) .inr

theorem Effect.log_silent (e : Effect) : (∀ b j, ¬ Reads e.log b j) ∧ ∀ b j, ¬ Writes e.log b j :=
  Answer.log_silent ⟨.Vundef, e.output⟩

/-- These functions change what their logs say, and nothing else matters to them than what they read. -/
theorem Writer.local (W : Writer) : W.model.Local := by
  intro name sg vs m v m₁ Z h
  obtain ⟨as, e, X, Y, has, hr, hv, hd, rfl⟩ := Writer.model_iff.mp h
  obtain ⟨k, s⟩ := deposits_local hd
  have silent := (Reader.run_agree (F := fun _ _ => True) (m' := m) ⟨rfl, fun _ => rfl, fun _ _ _ _ => rfl⟩ _ hr
    fun _ _ _ => trivial).2
  refine ⟨fun _ _ h => absurd h Reads.nil, fun _ _ h => absurd h Writes.nil,
    fun n _ => (k.frame n).rest.mono fun b o _ h => Writes.append.mpr (.inl (Writes.append.mpr (.inr h))),
    fun _ => .of_access k.access, fun _ => .of_access k.access, fun F m' hs hF _ => ?_⟩
  obtain ⟨hr', -⟩ := Reader.run_agree hs _ hr fun b j h =>
    hF b j (Reads.append.mpr (.inl (Reads.append.mpr (.inl h))))
  obtain ⟨m₁', hd', hs'⟩ := s F m' hs fun b j h => hF b j (Reads.append.mpr (.inl (Reads.append.mpr (.inr h))))
  refine ⟨m₁', Writer.model_iff.mpr ⟨as, e, X, Y, has, hr', hv, hd', rfl⟩, hs'.mono fun b o _ h => h.imp id fun h => ?_⟩
  rcases Writes.append.mp h with h | h
  · exact (Writes.append.mp h).elim (fun h => absurd h (silent _ _)) id
  · exact absurd h (e.log_silent.2 _ _)

/-! ## The laws of external calls -/

/-- The relation that CompCert expects of an external function. -/
def Writer.sem (W : Writer) (name : String) (sg : Signature) : ExtcallSem :=
  fun _ vs m t v m' => ∃ X, W.model name sg vs m = some (v, m', X) ∧ t = events X

/-- The visible part of a call is its line. -/
theorem Writer.sem_iff {W : Writer} {name : String} {sg : Signature} {ge : Senv.T} {t : Trace} {v : Val} :
    W.sem name sg ge vs m t v m' ↔ ∃ as e X Y, vs.mapM Arg.of = some as ∧
      (W name sg as).run vs m = some (e, X) ∧ e.value.get vs sg.sig_res = some v ∧
      deposits vs e.writes m = some (m', Y) ∧ t = events e.log := by
  constructor
  · rintro ⟨Z, h, rfl⟩
    obtain ⟨as, e, X, Y, has, hr, hv, hd, rfl⟩ := Writer.model_iff.mp h
    exact ⟨as, e, X, Y, has, hr, hv, hd,
      by rw [events_append, events_append, Reader.run_events _ hr, deposits_events hd]; rfl⟩
  · rintro ⟨as, e, X, Y, has, hr, hv, hd, rfl⟩
    exact ⟨_, Writer.model_iff.mpr ⟨as, e, X, Y, has, hr, hv, hd, rfl⟩,
      by rw [events_append, events_append, Reader.run_events _ hr, deposits_events hd]; rfl⟩

theorem effect_output {ge : Senv.T} {e : Effect} {t : Trace} (h : MatchTraces ge (events e.log) t) :
    t = events e.log :=
  answer_output (a := ⟨.Vundef, e.output⟩) h

/-- These functions satisfy everything that CompCert assumes of external functions. -/
theorem Writer.properties (W : Writer) (name : String) (sg : Signature) :
    ExtcallProperties (W.sem name sg) sg where
  ec_well_typed := by
    intro _ _ _ _ _ _ h
    obtain ⟨_, _, _, _, _, _, hv, _, _⟩ := Writer.sem_iff.mp h
    exact Result.get_type hv
  ec_symbols_preserved := fun _ _ _ _ _ _ _ _ h => h
  ec_valid_block := by
    intro _ _ _ _ _ _ b h hb
    obtain ⟨_, _, _, _, _, _, _, hd, _⟩ := Writer.sem_iff.mp h
    unfold Mem.valid_block at hb ⊢
    rwa [(deposits_kept hd).next]
  ec_max_perm := by
    intro _ _ _ _ _ _ _ _ _ h _ hp
    obtain ⟨_, _, _, _, _, _, _, hd, _⟩ := Writer.sem_iff.mp h
    exact ((deposits_kept hd).perm _ _ _ _).mp hp
  ec_readonly := by
    intro _ _ m _ _ _ _ _ _ _ h hb hl hn
    obtain ⟨_, _, _, _, _, _, _, hd, _⟩ := Writer.sem_iff.mp h
    exact unchanged_on_readonly
      (deposits_unchanged hd (P := loc_not_writable m) fun _ _ hw hp => hw (Mem.perm_cur_max _ _ _ _ hp)) hb hl hn
  ec_mem_extends := by
    intro ge vs m t v m₂ m' vs' h he hvs
    obtain ⟨as, e, X, Y, has, hr, hv, hd, rfl⟩ := Writer.sem_iff.mp h
    cases args_lessdef has hvs
    obtain ⟨X', hr'⟩ := Reader.run_of_byte (m' := m') (vs' := vs) (fun hb => by
      obtain ⟨b, p, hv, hl, rfl⟩ := Reader.byte_iff.mp hb
      exact ⟨_, Reader.byte_iff.mpr ⟨b, p, hv, loadbytes_byte (Mem.loadbytes_extends he hl), rfl⟩⟩) _ hr
    obtain ⟨m₂', hd', he', hu⟩ := deposits_extends he hd
    exact ⟨v, m₂', Writer.sem_iff.mpr ⟨as, e, X', Y, has, hr', hv, hd', rfl⟩, .lessdef_refl _, he', hu⟩
  ec_mem_inject := by
    intro ge₁ ge₂ vs m t v m₂ f m' vs' _ h hm hvs
    obtain ⟨Z, h, rfl⟩ := h
    obtain ⟨v', m₂', X, X', e, h', rfl, hX, hv, hm₂, -, -, hu, hu'⟩ :=
      Writer.model_inject hm (inject_list_forall2 hvs) h
    refine ⟨f, v', m₂', ⟨_, h', ?_⟩, hv, hm₂, hu, hu', LCC.inject_incr_refl f, fun _ _ _ h₁ h₂ => ?_⟩
    · rw [events_append, events_append]
      congr 1
      clear h' h
      induction hX with
      | nil => rfl
      | cons ha _ ih => cases ha; exact ih
    · rw [h₁] at h₂; contradiction
  ec_trace_length := by
    intro _ _ _ _ _ _ h
    obtain ⟨_, e, _, _, _, _, _, _, rfl⟩ := Writer.sem_iff.mp h
    unfold Effect.log
    cases e.output <;> simp [events]
  ec_receptive := by
    intro ge vs m t₁ v m₁ t₂ h ht
    obtain ⟨_, e, _, _, _, _, _, _, rfl⟩ := Writer.sem_iff.mp h
    cases effect_output ht
    exact ⟨_, _, h⟩
  ec_determ := by
    intro ge vs m t₁ v₁ m₁ t₂ v₂ m₂ h₁ h₂
    obtain ⟨_, e, _, _, _, _, _, _, ht⟩ := Writer.sem_iff.mp h₁
    obtain ⟨X, h₁, rfl⟩ := h₁
    obtain ⟨X', h₂, rfl⟩ := h₂
    rw [h₁] at h₂
    cases h₂
    refine ⟨?_, fun _ => ⟨rfl, rfl⟩⟩
    rw [ht]
    unfold Effect.log
    cases e.output with
    | none => exact .match_traces_E0
    | some e => exact .match_traces_annot _ _

/-- An instance for CompCert's semantics. Inline assembly has no behavior. -/
@[reducible] def Writer.calls (W : Writer) : ExternalCalls where
  external_functions_sem := W.sem
  external_functions_properties := W.properties
  inline_assembly_sem _ _ := fun _ _ _ _ _ _ => False
  inline_assembly_properties _ _ := by constructor <;> intros <;> contradiction

/-! ## Functions that only read -/

theorem Reader.run_map {α β : Type} (g : α → β) (vs : List Val) (m : Mem) : ∀ r : Reader α,
    (r.bind fun a => .done (g a)).run vs m = (r.run vs m).map fun x => (g x.1, x.2)
  | .done _ => rfl
  | .fail => rfl
  | .read i o k => by
      simp only [Reader.bind, Reader.run]
      cases byte vs m i o with
      | none => rfl
      | some x =>
        simp only [Option.bind_eq_bind, Option.bind_some, run_map g vs m (k x.1)]
        cases (k x.1).run vs m <;> rfl

/-- A library as a writer that never writes. -/
def Library.writer (L : Library) : Writer := fun name sg as =>
  (L name sg as).bind fun a => .done { value := .number a.value, output := a.output }

end LCC.Cparser.CSemantics.Objects
