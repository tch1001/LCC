/-
  One simulation for the semantics of objects in memory. Two runs of the
  same tree are related by a renaming of blocks (`Mem.Renaming`): the
  right one may know more, own more memory, use other blocks for the
  globals, and have a larger budget. Its results are the renamed ones.

  This file has the relations and the operators.
-/
import LCC.Cparser.ObjectSemantics
import LCC.Cparser.ObjectCount
import LCC.Cparser.ScalarMono

namespace LCC.Cparser.CSemantics.Objects
open Mem (Renaming perm valid_block)
open Ctypes (access_mode type_is_volatile)
open Scalars (Fits)

/-! ## Worlds -/

/-- Two memories and a renaming of the blocks of the left one. -/
structure World where
  map : Val.Meminj
  left : Mem
  right : Mem
  ren : Renaming map
  inj : Mem.inject map left right

/-- A later world has more blocks. The right side has no blocks with inner
    lifetimes, so old objects of functions keep their permissions. Only
    blocks from `malloc` lose them. -/
structure World.Le (w u : World) : Prop where
  incr : ∀ {b b' d}, w.map b = some (b', d) → u.map b = some (b', d)
  fresh : ∀ {b b' d}, w.map b = none → u.map b = some (b', d) →
    ¬ valid_block w.left b ∧ ¬ valid_block w.right b'
  left : ∀ {b}, valid_block w.left b → valid_block u.left b
  right : ∀ {b}, valid_block w.right b → valid_block u.right b
  keeps : ∀ {b n}, valid_block w.right b → Mem.Owns w.right b n → Mem.Owns u.right b n

instance : LE World := ⟨World.Le⟩

theorem World.le_refl (w : World) : w ≤ w :=
  ⟨fun h => h, fun h k => by rw [h] at k; contradiction, fun h => h, fun h => h, fun _ h => h⟩

theorem World.le_trans {w u v : World} (h : w ≤ u) (k : u ≤ v) : w ≤ v where
  incr e := k.incr (h.incr e)
  fresh {b b' d} e f := by
    cases hu : u.map b with
    | none =>
      have := k.fresh hu f
      exact ⟨fun hv => this.1 (h.left hv), fun hv => this.2 (h.right hv)⟩
    | some x =>
      rcases x with ⟨c, d'⟩
      have := k.incr hu
      rw [f] at this
      cases this
      exact h.fresh e hu
  left hv := k.left (h.left hv)
  right hv := k.right (h.right hv)
  keeps hv hp := k.keeps (h.right hv) (h.keeps hv hp)

/-- Block `b` on the left is block `b'` on the right. -/
def World.maps (w : World) (b b' : Block) : Prop := w.map b = some (b', 0)

theorem World.maps.mono {w u : World} (h : w ≤ u) {b b' : Block} (hb : w.maps b b') : u.maps b b' :=
  h.incr hb

abbrev World.rel (w : World) : Val → Val → Prop := Val.inject w.map

theorem World.rel_mono {w u : World} (h : w ≤ u) {v v' : Val} (hv : w.rel v v') : u.rel v v' := by
  cases hv with
  | inject_ptr b o b' o' d hj he => exact .inject_ptr b o b' o' d (h.incr hj) he
  | _ => constructor

private theorem add_zero (o : Ptrofs) : POfs.add o (POfs.repr 0) = o := by
  simp [POfs.add, POfs.repr, I64.add, I64.repr]

theorem World.rel_ptr {w : World} {b b' : Block} (h : w.maps b b') (o : Ptrofs) :
    w.rel (.Vptr b o) (.Vptr b' o) :=
  .inject_ptr b o b' o 0 h ((add_zero o).symm)

theorem World.ptr_rel {w : World} {b : Block} {o : Ptrofs} {v : Val} (h : w.rel (.Vptr b o) v) :
    ∃ b', v = .Vptr b' o ∧ w.maps b b' := by
  cases h with
  | inject_ptr _ _ b' _ d hj he =>
    cases w.ren.delta hj
    exact ⟨b', by rw [he, add_zero], hj⟩

theorem World.maps_inj {w : World} {b c b' : Block} (h : w.maps b b') (k : w.maps c b') : b = c :=
  w.ren.inj h k

theorem World.maps_beq {w : World} {b c b' c' : Block} (h : w.maps b b') (k : w.maps c c') :
    (b' == c') = (b == c) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  constructor
  · rintro rfl; exact w.maps_inj h k
  · rintro rfl; have := h.symm.trans k; cases this; rfl

/-! ## Logs -/

inductive AccessRel (w : World) : Access → Access → Prop where
  | bytes {k b b' lo hi} : w.maps b b' → AccessRel w (.bytes k b lo hi) (.bytes k b' lo hi)
  | event {e} : AccessRel w (.event e) (.event e)

theorem AccessRel.mono {w u : World} (h : ∀ {b b'}, w.maps b b' → u.maps b b') {a b : Access}
    (k : AccessRel w a b) : AccessRel u a b := by
  cases k with
  | bytes hb => exact .bytes (h hb)
  | event => exact .event

/-- The same accesses in renamed blocks. -/
def LogRel (w : World) : Log → Log → Prop := ListForall2 (AccessRel w)

theorem LogRel.mono {w u : World} (h : w ≤ u) {X Y : Log} (hX : LogRel w X Y) : LogRel u X Y := by
  induction hX with
  | nil => exact .nil
  | cons ha _ ih => exact .cons (ha.mono fun k => k.mono h) ih

theorem LogRel.append {w : World} {X X' Y Y' : Log} (h : LogRel w X X') (k : LogRel w Y Y') :
    LogRel w (X ++ Y) (X' ++ Y') := by
  induction h with
  | nil => exact k
  | cons ha _ ih => exact .cons ha ih

theorem LogRel.span {w : World} {b b' : Block} (h : w.maps b b') (k : Touch) (o : Ptrofs) (n : Int) :
    LogRel w (span k b o n) (span k b' o n) := .cons (.bytes h) .nil

theorem AccessRel.clash {w : World} {a a' b b' : Access} (h : AccessRel w a a')
    (k : AccessRel w b b') : a'.clash b' = a.clash b := by
  cases h <;> cases k <;> simp only [Access.clash]
  rename_i h _ _ _ _ _ k
  rw [World.maps_beq h k]

theorem LogRel.apart {w : World} {X X' Y Y' : Log} (h : LogRel w X X') (k : LogRel w Y Y') :
    apart X' Y' = apart X Y := by
  unfold Objects.apart
  induction h with
  | nil => rfl
  | cons ha _ ih =>
    simp only [List.all_cons, ih]
    congr 1
    clear ih
    induction k with
    | nil => rfl
    | cons hb _ ih => simp only [List.all_cons, ih, ha.clash hb]

theorem LogRel.settle {w : World} {X X' : Log} (h : LogRel w X X') :
    LogRel w (settle X) (settle X') := by
  induction h with
  | nil => exact .nil
  | cons ha _ ih =>
    refine .cons ?_ ih
    cases ha with
    | @bytes k b b' lo hi hb => cases k <;> exact .bytes hb
    | event => exact .event

theorem LogRel.reverse {w : World} {X X' : Log} (h : LogRel w X X') : LogRel w X.reverse X'.reverse := by
  induction h with
  | nil => exact .nil
  | cons ha _ ih => rw [List.reverse_cons, List.reverse_cons]; exact ih.append (.cons ha .nil)

/-- The same update on both sides. -/
theorem LogRel.fuse {w : World} {X X' : Log} (h : LogRel w X X') : LogRel w (fuse X) (fuse X') := by
  have hr := h.reverse
  unfold Objects.fuse
  revert hr
  generalize X.reverse = R
  generalize X'.reverse = R'
  intro hr
  cases hr with
  | nil => exact h
  | cons ha hr =>
    cases ha with
    | event => exact h
    | @bytes k b b' lo hi hbb =>
      cases hr with
      | nil => cases k <;> exact h
      | cons hb hr =>
        cases hb with
        | event => cases k <;> exact h
        | @bytes k₂ c c' lo₂ hi₂ hcc =>
          cases k <;> cases k₂ <;> try exact h
          dsimp only
          by_cases he : b = c ∧ lo = lo₂ ∧ hi = hi₂
          · obtain ⟨rfl, rfl, rfl⟩ := he
            have hc : b' = c' := by have := hbb.symm.trans hcc; cases this; rfl
            subst hc
            rw [if_pos ⟨rfl, rfl, rfl⟩, if_pos ⟨rfl, rfl, rfl⟩]
            exact LogRel.reverse (.cons (.bytes hbb) hr)
          · have he' : ¬ (b' = c' ∧ lo = lo₂ ∧ hi = hi₂) := fun he' => he ⟨w.maps_inj hbb (he'.1 ▸ hcc), he'.2⟩
            rw [if_neg he, if_neg he']
            exact h

/-- A filter that answers alike for related accesses. -/
theorem LogRel.filter {w : World} {p q : Access → Bool} (hp : ∀ a b, AccessRel w a b → q b = p a)
    {X X' : Log} (h : LogRel w X X') : LogRel w (X.filter p) (X'.filter q) := by
  induction h with
  | nil => exact .nil
  | cons ha _ ih =>
    simp only [List.filter_cons, hp _ _ ha]
    split
    · exact .cons ha ih
    · exact ih

theorem LogRel.effects {w : World} {X X' : Log} (h : LogRel w X X') :
    LogRel w (effects X) (effects X') :=
  h.filter fun a b hab => by
    cases hab with
    | @bytes k => cases k <;> rfl
    | event => rfl

/-- What the caller sees of a log depends on its own blocks. -/
theorem LogRel.before {w u : World} (hw : w ≤ u) {X X' : Log} (h : LogRel u X X') :
    LogRel u (before w.left.nextblock X) (before w.right.nextblock X') :=
  h.filter fun a a' hab => by
    cases hab with
    | event => rfl
    | @bytes _ b b' _ _ hb =>
      show decide (Pos.lt b' w.right.nextblock) = decide (Pos.lt b w.left.nextblock)
      cases hm : w.map b with
      | none =>
        have := hw.fresh hm hb
        simp only [valid_block] at this
        simp [this.1, this.2]
      | some x =>
        rcases x with ⟨c, d⟩
        have he := hw.incr hm
        rw [hb] at he
        cases he
        have h₁ : Pos.lt b w.left.nextblock := Mem.valid_block_inject_1 hm w.inj
        have h₂ : Pos.lt b' w.right.nextblock := Mem.valid_block_inject_2 hm w.inj
        simp [h₁, h₂]

/-- Related logs have the same events. -/
theorem LogRel.events {w : World} {X X' : Log} (h : LogRel w X X') : events X' = events X := by
  induction h with
  | nil => rfl
  | cons ha _ ih => cases ha <;> simp_all [Objects.events]

/-! ## Related results -/

/-- Renamed items. -/
inductive ItemRel (w : World) : Item → Item → Prop
  | place {b b' o} : w.maps b b' → ItemRel w (.place b o) (.place b' o)
  | bits {b b' o sz sg pos width} : w.maps b b' →
      ItemRel w (.bits b o sz sg pos width) (.bits b' o sz sg pos width)
  | value {v v'} : w.rel v v' → ItemRel w (.value v) (.value v')

theorem ItemRel.mono {w u : World} (h : w ≤ u) {i i' : Item} (hi : ItemRel w i i') :
    ItemRel u i i' := by
  cases hi with
  | place hb => exact .place (hb.mono h)
  | bits hb => exact .bits (hb.mono h)
  | value hv => exact .value (w.rel_mono h hv)

/-- Results in a world that follows `w`. -/
def Later {α β} (w : World) (P : World → α → β → Prop) (x : Out α) (y : Out β) : Prop :=
  ∃ u, w ≤ u ∧ x.2.1 = u.left ∧ y.2.1 = u.right ∧ LogRel u x.2.2 y.2.2 ∧ P u x.1 y.1

/-- Every result of `x` has a related one of `y`. -/
abbrev Sim {α β} (w : World) (P : World → α → β → Prop) (x : Option (Out α))
    (y : Option (Out β)) : Prop := Fits (Later w P) x y

def Same {α} (_ : World) (a b : α) : Prop := a = b

theorem Later.trans {α β} {w u : World} (h : w ≤ u) {P : World → α → β → Prop} {x : Out α}
    {y : Out β} (k : Later u P x y) : Later w P x y := by
  obtain ⟨v, hv, r⟩ := k
  exact ⟨v, w.le_trans h hv, r⟩

theorem Sim.trans {α β} {w u : World} (h : w ≤ u) {P : World → α → β → Prop}
    {x : Option (Out α)} {y : Option (Out β)} (k : Sim u P x y) : Sim w P x y :=
  k.mono fun _ _ => Later.trans h

/-- Both results are given. -/
theorem Sim.done {α β} {w u : World} (h : w ≤ u) {P : World → α → β → Prop} {a : α} {b : β}
    {X Y : Log} (hX : LogRel u X Y) (hp : P u a b) :
    Sim w P (some (a, u.left, X)) (some (b, u.right, Y)) :=
  .some ⟨u, h, rfl, rfl, hX, hp⟩

/-- An operator computes related values from related ones. -/
theorem keep_fits {α β γ δ} {r : α → β → Prop} {s : γ → δ → Prop} {x : Option α} {y : Option β}
    {f : α → Option γ} {g : β → Option δ} (h : ∀ a, x = some a → ∃ b, y = some b ∧ r a b)
    (k : ∀ a b, r a b → Fits s (f a) (g b)) : Fits s (x >>= f) (y >>= g) := Fits.bind h k

theorem guard_fits {γ δ} {s : γ → δ → Prop} {p q : Bool} (h : p → q)
    {f : Unit → Option γ} {g : Unit → Option δ} (k : p → Fits s (f ()) (g ())) :
    Fits s (guard (p = true) >>= f) (guard (q = true) >>= g) := by
  cases p
  · exact .none
  · have := h rfl
    subst this
    exact k rfl

/-! ## Loads and stores -/

variable {K : Composites} {w : World} {t : Ctypes.type}

theorem carrier_fits {b b' : Block} (hb : w.maps b b') (o : Ptrofs) (sz : Ctypes.intsize) :
    Fits Eq (carrier w.left b o sz) (carrier w.right b' o sz) := by
  intro c hc
  unfold carrier at hc
  split at hc
  · rename_i h
    cases hc
    obtain ⟨v, hv, hr⟩ := Mem.loadv_inject w.inj h (w.rel_ptr hb o)
    cases hr
    exact ⟨_, by simp [carrier, hv], rfl⟩
  · cases hc

theorem fetch_fits {i i' : Item} (h : ItemRel w i i') :
    Fits (fun x y => w.rel x.1 y.1 ∧ LogRel w x.2 y.2) (fetch K t w.left i) (fetch K t w.right i') := by
  cases h with
  | value hv => exact .some ⟨hv, .nil⟩
  | bits hb =>
    refine guard_fits (fun h => h) fun _ => ?_
    refine (carrier_fits hb _ _).bind ?_
    rintro c _ rfl
    exact .some ⟨.inject_int _, .span hb ..⟩
  | place hb =>
    unfold fetch
    dsimp only
    split
    · refine guard_fits (fun h => h) fun _ => ?_
      refine keep_fits (r := w.rel) (fun v hv => ?_) fun v v' hv => ?_
      · exact Mem.loadv_inject w.inj hv (w.rel_ptr hb _)
      · refine guard_fits ?_ fun _ => .some ⟨hv, .span hb ..⟩
        cases hv <;> simp
    · exact .some ⟨w.rel_ptr hb _, .nil⟩
    · exact .some ⟨w.rel_ptr hb _, .span hb ..⟩
    · exact .none

theorem separate_rel {b b' c c' : Block} (hb : w.maps b b') (hc : w.maps c c') (o q : Ptrofs) (n : Int) :
    separate b' o c' q n = separate b o c q n := by
  simp only [separate, bne, World.maps_beq hc hb]

/-- The world after a change of the contents of both memories. -/
theorem World.write (w : World) {m m' : Mem} (h : Mem.inject w.map m m')
    (hl : m.nextblock = w.left.nextblock) (hr : m'.nextblock = w.right.nextblock)
    (hp : ∀ b ofs k p, perm m' b ofs k p ↔ perm w.right b ofs k p) :
    ∃ u : World, w ≤ u ∧ u.map = w.map ∧ m = u.left ∧ m' = u.right :=
  ⟨⟨w.map, m, m', w.ren, h⟩, ⟨fun h => h, fun h k => by rw [h] at k; contradiction,
    fun h => by simpa [valid_block, hl] using h, fun h => by simpa [valid_block, hr] using h,
    fun _ h => h.of_iff fun _ _ _ => hp _ _ _ _⟩, rfl, rfl, rfl⟩

theorem assign_sim {b b' : Block} (hb : w.maps b b') (o : Ptrofs) {v v' : Val} (hv : w.rel v v') :
    Sim w Same (assign K t b o v w.left) (assign K t b' o v' w.right) := by
  unfold assign
  split
  · rename_i chunk _
    refine guard_fits (fun h => h) fun _ => ?_
    refine keep_fits (r := fun m m' => ∃ u : World, w ≤ u ∧ u.map = w.map ∧ m = u.left ∧ m' = u.right)
      (fun m hm => ?_) ?_
    · obtain ⟨m', hm', hi⟩ := Mem.storev_mapped_inject w.inj hm (w.rel_ptr hb o) hv
      refine ⟨m', hm', w.write hi ?_ ?_ ?_⟩
      · exact Mem.nextblock_store _ _ _ _ _ _ (Mem.storev_store _ _ _ _ _ _ hm)
      · exact Mem.nextblock_store _ _ _ _ _ _ (Mem.storev_store _ _ _ _ _ _ hm')
      · exact fun b o k p => ⟨Mem.perm_store_2 _ _ _ _ _ _ (Mem.storev_store _ _ _ _ _ _ hm') b o k p,
            Mem.perm_store_1 _ _ _ _ _ _ (Mem.storev_store _ _ _ _ _ _ hm') b o k p⟩
    · rintro m m' ⟨u, hu, _, rfl, rfl⟩
      exact Sim.done hu (.span (hb.mono hu) ..) rfl
  · cases hv with
    | inject_ptr c q c' q' d hc he =>
      obtain ⟨_, h, hc⟩ := w.ptr_rel (.inject_ptr c q c' q' d hc he)
      cases h
      dsimp only
      refine guard_fits (fun h => by rwa [separate_rel hb hc]) fun _ => ?_
      refine keep_fits (fun bytes h => by simpa using Mem.loadbytes_inject w.inj h hc)
        fun bytes bytes' hbytes => ?_
      refine keep_fits (r := fun m m' => ∃ u : World, w ≤ u ∧ u.map = w.map ∧ m = u.left ∧ m' = u.right)
        (fun m hm => ?_) ?_
      · obtain ⟨m', hm', hi⟩ := Mem.storebytes_mapped_inject w.inj hm hb hbytes
        rw [Int.add_zero] at hm'
        refine ⟨m', hm', w.write hi ?_ ?_ ?_⟩
        · exact Mem.nextblock_storebytes _ _ _ _ _ hm
        · exact Mem.nextblock_storebytes _ _ _ _ _ hm'
        · exact fun b o k p => ⟨Mem.perm_storebytes_2 _ _ _ _ _ hm' b o k p, Mem.perm_storebytes_1 _ _ _ _ _ hm' b o k p⟩
      · rintro m m' ⟨u, hu, _, rfl, rfl⟩
        exact Sim.done hu (.append (.span (hc.mono hu) ..) (.span (hb.mono hu) ..)) rfl
    | _ => exact .none
  · exact .none

theorem ItemRel.type {i i' : Item} (h : ItemRel w i i') (t : Ctypes.type) : i'.type t = i.type t := by
  cases h <;> rfl

theorem store_sim {i i' : Item} (hi : ItemRel w i i') {v v' : Val} (hv : w.rel v v') :
    Sim w World.rel (store K t i v w.left) (store K t i' v' w.right) := by
  cases hi with
  | value => exact .none
  | place hb =>
    refine (assign_sim hb _ hv).bind ?_
    rintro ⟨_, _, Z⟩ ⟨_, _, Z'⟩ ⟨u, hu, rfl, rfl, hZ, _⟩
    exact Sim.done hu hZ (w.rel_mono hu hv)
  | @bits b b' o sz _ _ _ hb =>
    cases hv with
    | inject_int n =>
      refine guard_fits (fun h => h) fun _ => ?_
      refine (carrier_fits hb _ _).bind ?_
      rintro c _ rfl
      refine keep_fits (r := fun m m' => ∃ u : World, w ≤ u ∧ u.map = w.map ∧ m = u.left ∧ m' = u.right)
        (fun m hm => ?_) ?_
      · obtain ⟨m', hm', hi⟩ := Mem.storev_mapped_inject w.inj hm (w.rel_ptr hb o) (.inject_int _)
        refine ⟨m', hm', w.write hi ?_ ?_ ?_⟩
        · exact Mem.nextblock_store _ _ _ _ _ _ (Mem.storev_store _ _ _ _ _ _ hm)
        · exact Mem.nextblock_store _ _ _ _ _ _ (Mem.storev_store _ _ _ _ _ _ hm')
        · exact fun b o k p => ⟨Mem.perm_store_2 _ _ _ _ _ _ (Mem.storev_store _ _ _ _ _ _ hm') b o k p,
            Mem.perm_store_1 _ _ _ _ _ _ (Mem.storev_store _ _ _ _ _ _ hm') b o k p⟩
      · rintro m m' ⟨u, hu, _, rfl, rfl⟩
        exact Sim.done hu (.append (.span (hb.mono hu) ..) (.span (hb.mono hu) ..)) (.inject_int _)
    | _ => exact .none

theorem look_fits {v v' : Val} (h : w.rel v v') : Fits (LogRel w) (look t v) (look t v') := by
  unfold look
  split
  · exact .some .nil
  · exact .some .nil
  · cases h with
    | inject_ptr b o b' o' d hj he =>
      obtain ⟨_, h, hb⟩ := w.ptr_rel (.inject_ptr b o b' o' d hj he)
      cases h
      exact .some (.cons (.bytes hb) .nil)
    | val_inject_undef => exact .none
    | _ => exact .some .nil

theorem load_sim {r r' : Option (Out Item)} (h : Sim w ItemRel r r') :
    Sim w World.rel (load K t r) (load K t r') := by
  refine h.bind ?_
  rintro ⟨i, _, X⟩ ⟨i', _, X'⟩ ⟨u, hu, rfl, rfl, hX, hi⟩
  refine (fetch_fits hi).bind ?_
  rintro ⟨v, Y⟩ ⟨v', Y'⟩ ⟨hv, hY⟩
  exact Sim.done hu (hX.append hY) hv

theorem rvalue_sim {r r' : Option (Out Item)} (h : Sim w ItemRel r r') :
    Sim w World.rel (rvalue K t r) (rvalue K t r') := by
  refine (load_sim h).bind ?_
  rintro ⟨v, _, X⟩ ⟨v', _, X'⟩ ⟨u, hu, rfl, rfl, hX, hv⟩
  unfold use
  rw [Option.map_eq_bind, Option.map_eq_bind]
  exact (look_fits hv).bind fun Z Z' hZ => Sim.done hu (hX.append hZ) hv

/-! ## Operators -/

theorem cast_fits {v v' : Val} (h : w.rel v v') (s t : Ctypes.type) :
    Fits w.rel (Cop.sem_cast v s t w.left) (Cop.sem_cast v' s t w.right) := fun _ hr =>
  Cop.sem_cast_inject _ _ _ _ _ _ _ _ hr h w.inj

theorem binary_fits {v v' x x' : Val} (h : w.rel v v') (k : w.rel x x') (ce : Ctypes.composite_env)
    (op : Cop.binary_operation) (s t : Ctypes.type) :
    Fits w.rel (Cop.sem_binary_operation ce op v s x t w.left)
      (Cop.sem_binary_operation ce op v' s x' t w.right) := fun _ hr =>
  Cop.sem_binary_operation_inject _ _ _ _ _ _ _ _ _ _ _ _ hr h k w.inj

theorem truth_fits {v v' : Val} (h : w.rel v v') (t : Ctypes.type) :
    Fits Eq (Cop.bool_val v t w.left) (Cop.bool_val v' t w.right) := fun b hr =>
  ⟨b, Cop.bool_val_inject _ _ _ _ _ _ _ hr h w.inj, rfl⟩

theorem pointer_fits {v v' : Val} (h : w.rel v v') : Fits (ItemRel w) (pointer v) (pointer v') := by
  cases v with
  | Vptr b o =>
    obtain ⟨b', rfl, hb⟩ := w.ptr_rel h
    exact .some (.place hb)
  | _ => exact .none

theorem member_fits {b b' : Block} (h : w.maps b b') (f : String) (t : Ctypes.type) (o : Ptrofs) :
    Fits (ItemRel w) (member K f t b o) (member K f t b' o) := by
  unfold member
  split
  · refine Fits.step fun co _ => ?_
    dsimp only; split
    · exact .some (.place h)
    · exact .some (.bits h)
    · exact .none
  · refine Fits.step fun co _ => ?_
    dsimp only; split
    · exact .some (.place h)
    · exact .some (.bits h)
    · exact .none
  · exact .none

/-- Related items are at related places. -/
theorem base_fits {i i' : Item} (h : ItemRel w i i') :
    Fits (fun p p' => w.maps p.1 p'.1 ∧ p'.2 = p.2) i.base i'.base := by
  cases h with
  | place hb => exact .some ⟨hb, rfl⟩
  | bits => exact .none
  | @value v v' hv =>
    cases v with
    | Vptr b o =>
      obtain ⟨b', rfl, hb⟩ := w.ptr_rel hv
      exact .some ⟨hb, rfl⟩
    | _ => exact .none

theorem stepped_fits {v v' : Val} (h : w.rel v v') (d : Cop.incr_or_decr) (t : Ctypes.type) :
    Fits w.rel (stepped K d v t w.left) (stepped K d v' t w.right) := by
  unfold stepped
  refine Fits.bind (r := w.rel) ?_ fun _ _ hr => cast_fits hr _ _
  unfold Cop.sem_incrdecr
  cases d
  · exact binary_fits h (.inject_int _) _ .Oadd _ _
  · exact binary_fits h (.inject_int _) _ .Osub _ _

theorem evalUnary_sim (op : C.unary_operator) {r r' : Option (Out Item)} (h : Sim w ItemRel r r') :
    Sim w ItemRel (evalUnary K op t r) (evalUnary K op t r') := by
  unfold evalUnary
  split
  · refine (load_sim h).bind ?_
    rintro ⟨v, _, X⟩ ⟨v', _, X'⟩ ⟨u, hu, rfl, rfl, hX, hv⟩
    exact (pointer_fits hv).bind fun _ _ hi => Sim.done hu hX hi
  · refine h.bind ?_
    rintro ⟨i, _, X⟩ ⟨i', _, X'⟩ ⟨u, hu, rfl, rfl, hX, hi⟩
    cases hi with
    | place hb => exact Sim.done hu hX (.value (u.rel_ptr hb _))
    | bits | value => exact .none
  · refine h.bind ?_
    rintro ⟨i, _, X⟩ ⟨i', _, X'⟩ ⟨u, hu, rfl, rfl, hX, hi⟩
    refine (base_fits hi).bind ?_
    rintro ⟨b, o⟩ ⟨b', _⟩ ⟨hb, rfl⟩
    exact (member_fits hb _ _ _).bind fun _ _ hi => Sim.done hu hX hi
  · refine (load_sim h).bind ?_
    rintro ⟨v, _, X⟩ ⟨v', _, X'⟩ ⟨u, hu, rfl, rfl, hX, hv⟩
    cases v with
    | Vptr b o =>
      obtain ⟨b', rfl, hb⟩ := u.ptr_rel hv
      dsimp only
      split
      · exact (member_fits hb _ _ _).bind fun _ _ hi => Sim.done hu hX hi
      · exact .none
    | _ => exact .none
  · split
    · refine (rvalue_sim h).bind ?_
      rintro ⟨v, _, X⟩ ⟨v', _, X'⟩ ⟨u, hu, rfl, rfl, hX, hv⟩
      refine keep_fits (r := u.rel)
        (fun _ hr => Cop.sem_unary_operation_inject _ _ _ _ _ _ _ _ hr hv u.inj) ?_
      exact fun _ _ hr => Sim.done hu hX (.value hr)
    · refine (load_sim h).bind ?_
      rintro ⟨v, _, X⟩ ⟨v', _, X'⟩ ⟨u, hu, rfl, rfl, hX, hv⟩
      exact Sim.done hu hX (.value hv)
    · refine h.bind ?_
      rintro ⟨i, _, X⟩ ⟨i', _, X'⟩ ⟨u, hu, rfl, rfl, hX, hi⟩
      refine (fetch_fits hi).bind ?_
      rintro ⟨old, Y⟩ ⟨old', Y'⟩ ⟨ho, hY⟩
      refine (stepped_fits ho _ _).bind fun new new' hn => ?_
      refine (store_sim hi hn).bind ?_
      rintro ⟨_, _, Z⟩ ⟨_, _, Z'⟩ ⟨u₂, hu₂, rfl, rfl, hZ, hz⟩
      refine guard_fits (fun h => by rwa [(hX.mono hu₂).effects.apart hZ]) fun _ => ?_
      refine Sim.done (w.le_trans hu hu₂) (((hX.append hY).mono hu₂).append hZ) (.value ?_)
      split
      · exact hz
      · exact u.rel_mono hu₂ ho
    · exact .none

/-- An operand that is evaluated in a later world. -/
abbrev Next {α β} (w : World) (P : World → α → β → Prop) (r : Mem → Option (Out α))
    (r' : Mem → Option (Out β)) : Prop := ∀ u, w ≤ u → Sim u P (r u.left) (r' u.right)

theorem Next.mono {α β} {w u : World} (h : w ≤ u) {P : World → α → β → Prop}
    {r : Mem → Option (Out α)} {r' : Mem → Option (Out β)} (k : Next w P r r') : Next u P r r' :=
  fun v hv => k v (w.le_trans h hv)

theorem evalSecond_sim {X X' : Log} (hX : LogRel w X X') {r r' : Option (Out Item)}
    (h : Sim w ItemRel r r') : Sim w ItemRel (evalSecond K t X r) (evalSecond K t X' r') := by
  refine (rvalue_sim h).bind ?_
  rintro ⟨v, _, Y⟩ ⟨v', _, Y'⟩ ⟨u, hu, rfl, rfl, hY, hv⟩
  refine (truth_fits hv t).bind ?_
  rintro b _ rfl
  refine Sim.done hu ((hX.mono hu).settle.append hY) (.value ?_)
  cases b <;> constructor

theorem operand_sim {s t : Ctypes.type} {r r' : Option (Out Item)} (h : Sim w ItemRel r r') :
    Sim w World.rel (operand K s t r) (operand K s t r') := by
  unfold operand
  split
  · exact rvalue_sim h
  · exact load_sim h

theorem converted_sim {s t : Ctypes.type} {r r' : Option (Out Item)} (h : Sim w ItemRel r r') :
    Sim w World.rel (converted K s t r) (converted K s t r') := by
  refine (operand_sim h).bind ?_
  rintro ⟨v, _, X⟩ ⟨v', _, X'⟩ ⟨u, hu, rfl, rfl, hX, hv⟩
  exact (cast_fits hv _ _).bind fun _ _ hr => Sim.done hu hX hr

theorem evalBinary_sim (op : C.binary_operator) {s t : Ctypes.type} {q : Option Ctypes.type}
    {l l' : Option (Out Item)} {r r' : Mem → Option (Out Item)} (hl : Sim w ItemRel l l')
    (hr : Next w ItemRel r r') :
    Sim w ItemRel (evalBinary K op s t q l r) (evalBinary K op s t q l' r') := by
  unfold evalBinary
  split
  · refine (load_sim hl).bind ?_
    rintro ⟨v, _, X⟩ ⟨v', _, X'⟩ ⟨u, hu, rfl, rfl, hX, hv⟩
    refine (rvalue_sim (hr u hu)).bind ?_
    rintro ⟨x, _, Y⟩ ⟨x', _, Y'⟩ ⟨u₂, hu₂, rfl, rfl, hY, hx⟩
    refine guard_fits (fun h => by rwa [(hX.mono hu₂).apart hY]) fun _ => ?_
    refine (binary_fits (u.rel_mono hu₂ hv) hx _ _ _ _).bind fun _ _ hr => ?_
    exact (pointer_fits hr).bind fun _ _ hi =>
      Sim.done (w.le_trans hu hu₂) ((hX.mono hu₂).append hY) hi
  · split
    · refine (rvalue_sim hl).bind ?_
      rintro ⟨v, _, X⟩ ⟨v', _, X'⟩ ⟨u, hu, rfl, rfl, hX, hv⟩
      refine (rvalue_sim (hr u hu)).bind ?_
      rintro ⟨x, _, Y⟩ ⟨x', _, Y'⟩ ⟨u₂, hu₂, rfl, rfl, hY, hx⟩
      refine guard_fits (fun h => by rwa [(hX.mono hu₂).apart hY]) fun _ => ?_
      exact (binary_fits (u.rel_mono hu₂ hv) hx _ _ _ _).bind fun _ _ hr =>
        Sim.done (w.le_trans hu hu₂) ((hX.mono hu₂).append hY) (.value hr)
    · refine (load_sim hl).bind ?_
      rintro ⟨v, _, X⟩ ⟨v', _, X'⟩ ⟨u, hu, rfl, rfl, hX, hv⟩
      refine (load_sim (hr u hu)).bind ?_
      rintro ⟨x, _, Y⟩ ⟨x', _, Y'⟩ ⟨u₂, hu₂, rfl, rfl, hY, hx⟩
      exact Sim.done (w.le_trans hu hu₂) ((hX.mono hu₂).settle.append hY) (.value hx)
    · refine (rvalue_sim hl).bind ?_
      rintro ⟨v, _, X⟩ ⟨v', _, X'⟩ ⟨u, hu, rfl, rfl, hX, hv⟩
      refine (truth_fits hv s).bind ?_
      rintro b _ rfl
      cases b
      · exact Sim.done hu hX.settle (.value (.inject_int _))
      · exact (evalSecond_sim hX (hr u hu)).trans hu
    · refine (rvalue_sim hl).bind ?_
      rintro ⟨v, _, X⟩ ⟨v', _, X'⟩ ⟨u, hu, rfl, rfl, hX, hv⟩
      refine (truth_fits hv s).bind ?_
      rintro b _ rfl
      cases b
      · exact (evalSecond_sim hX (hr u hu)).trans hu
      · exact Sim.done hu hX.settle (.value (.inject_int _))
    · refine hl.bind ?_
      rintro ⟨i, _, X⟩ ⟨i', _, X'⟩ ⟨u, hu, rfl, rfl, hX, hi⟩
      refine (rvalue_sim (hr u hu)).bind ?_
      rintro ⟨x, _, Y⟩ ⟨x', _, Y'⟩ ⟨u₂, hu₂, rfl, rfl, hY, hx⟩
      have hX := hX.mono hu₂
      refine guard_fits (fun h => by rwa [hX.apart hY]) fun _ => ?_
      dsimp only
      rw [hi.type]
      refine (cast_fits hx _ _).bind fun z z' hz => ?_
      refine (store_sim (hi.mono hu₂) hz).bind ?_
      rintro ⟨_, _, Z⟩ ⟨_, _, Z'⟩ ⟨u₃, hu₃, rfl, rfl, hZ, hz⟩
      have hXY := (hX.append hY).mono hu₃
      refine guard_fits (fun h => by rwa [hXY.effects.apart hZ]) fun _ => ?_
      exact Sim.done (w.le_trans hu (u.le_trans hu₂ hu₃)) (hXY.append hZ) (.value hz)
    · refine hl.bind ?_
      rintro ⟨i, _, X⟩ ⟨i', _, X'⟩ ⟨u, hu, rfl, rfl, hX, hi⟩
      refine (rvalue_sim (hr u hu)).bind ?_
      rintro ⟨x, _, Y⟩ ⟨x', _, Y'⟩ ⟨u₂, hu₂, rfl, rfl, hY, hx⟩
      have hX := hX.mono hu₂
      have hi := hi.mono hu₂
      refine (fetch_fits hi).bind ?_
      rintro ⟨old, R⟩ ⟨old', R'⟩ ⟨ho, hR⟩
      refine guard_fits (fun h => by rwa [(hX.append hR).apart hY]) fun _ => ?_
      refine (binary_fits ho hx _ _ _ _).bind fun a a' ha => ?_
      refine Fits.step fun q _ => ?_
      refine (cast_fits ha _ _).bind fun z z' hz => ?_
      refine (store_sim hi hz).bind ?_
      rintro ⟨_, _, Z⟩ ⟨_, _, Z'⟩ ⟨u₃, hu₃, rfl, rfl, hZ, hz⟩
      refine guard_fits (fun h => by rwa [((hX.append hY).mono hu₃).effects.apart hZ]) fun _ => ?_
      exact Sim.done (w.le_trans hu (u.le_trans hu₂ hu₃))
        ((((hX.append hR).append hY).mono hu₃).append hZ) (.value hz)
    · exact .none

theorem evalConditional_sim {q s t u : Ctypes.type} {c c' : Option (Out Item)}
    {a a' b b' : Mem → Option (Out Item)} (hc : Sim w ItemRel c c') (ha : Next w ItemRel a a')
    (hb : Next w ItemRel b b') :
    Sim w ItemRel (evalConditional K q s t u c a b) (evalConditional K q s t u c' a' b') := by
  refine (rvalue_sim hc).bind ?_
  rintro ⟨v, _, X⟩ ⟨v', _, X'⟩ ⟨w₁, hw, rfl, rfl, hX, hv⟩
  refine (truth_fits hv q).bind ?_
  rintro z _ rfl
  have hk : ∀ {r r' : Option (Out Val)}, Sim w₁ World.rel r r' →
      Sim w ItemRel (do let (x, m, Y) ← r; return (.value x, m, settle X ++ Y))
        (do let (x, m, Y) ← r'; return (.value x, m, settle X' ++ Y)) := by
    intro r r' h
    refine h.bind ?_
    rintro ⟨x, _, Y⟩ ⟨x', _, Y'⟩ ⟨w₂, hw₂, rfl, rfl, hY, hx⟩
    exact Sim.done (w.le_trans hw hw₂) ((hX.mono hw₂).settle.append hY) (.value hx)
  cases z
  · exact hk (converted_sim (hb w₁ hw))
  · exact hk (converted_sim (ha w₁ hw))

/-! ## Calls -/

def ListRel (w : World) : List Val → List Val → Prop := ListForall2 w.rel

theorem ListRel.mono {w u : World} (h : w ≤ u) {vs vs' : List Val} (hv : ListRel w vs vs') :
    ListRel u vs vs' := by
  induction hv with
  | nil => exact .nil
  | cons hv _ ih => exact .cons (w.rel_mono h hv) ih

/-- Corresponding functions give corresponding results from now on. -/
def OracleRel (w : World) (φ ψ : Oracle) : Prop := ∀ u, w ≤ u → ∀ b b', u.maps b b' → ∀ t vs vs',
  ListRel u vs vs' → Sim u World.rel (φ b t vs u.left) (ψ b' t vs' u.right)

theorem OracleRel.mono {w u : World} (h : w ≤ u) {φ ψ : Oracle} (k : OracleRel w φ ψ) :
    OracleRel u φ ψ := fun v hv => k v (w.le_trans h hv)

theorem evalCall_sim {φ ψ : Oracle} (hφ : OracleRel w φ ψ) {t : Ctypes.type}
    {f f' : Option (Out Item)} {as as' : Mem → List Ctypes.type → Option (Out (List Val))}
    (hf : Sim w ItemRel f f') (ha : ∀ ts, Next w ListRel (as · ts) (as' · ts)) :
    Sim w ItemRel (evalCall K φ t f as) (evalCall K ψ t f' as') := by
  refine (load_sim hf).bind ?_
  rintro ⟨v, _, X⟩ ⟨v', _, X'⟩ ⟨u, hu, rfl, rfl, hX, hv⟩
  cases v with
  | Vptr b o =>
    obtain ⟨b', rfl, hb⟩ := u.ptr_rel hv
    refine guard_fits (fun h => h) fun _ => ?_
    split
    · refine (ha _ u hu).bind ?_
      rintro ⟨vs, _, Y⟩ ⟨vs', _, Y'⟩ ⟨u₂, hu₂, rfl, rfl, hY, hvs⟩
      have hX := hX.mono hu₂
      refine guard_fits (fun h => by rwa [hX.apart hY]) fun _ => ?_
      refine (hφ u₂ (w.le_trans hu hu₂) b b' (hb.mono hu₂) _ vs vs' hvs).bind ?_
      rintro ⟨x, _, Z⟩ ⟨x', _, Z'⟩ ⟨u₃, hu₃, rfl, rfl, hZ, hx⟩
      exact Sim.done (w.le_trans hu (u.le_trans hu₂ hu₃))
        (((hX.append hY).mono hu₃).settle.append hZ) (.value hx)
    · exact .none
  | _ => exact .none

theorem evalMore_sim {r r' : Option (Out Val)} {rs rs' : Mem → Option (Out (List Val))}
    (h : Sim w World.rel r r') (hs : Next w ListRel rs rs') :
    Sim w ListRel (evalMore r rs) (evalMore r' rs') := by
  refine h.bind ?_
  rintro ⟨v, _, X⟩ ⟨v', _, X'⟩ ⟨u, hu, rfl, rfl, hX, hv⟩
  refine (hs u hu).bind ?_
  rintro ⟨vs, _, Y⟩ ⟨vs', _, Y'⟩ ⟨u₂, hu₂, rfl, rfl, hY, hvs⟩
  refine guard_fits (fun h => by rwa [(hX.mono hu₂).apart hY]) fun _ => ?_
  exact Sim.done (w.le_trans hu hu₂) ((hX.mono hu₂).append hY) (.cons (u.rel_mono hu₂ hv) hvs)

/-! ## Expressions -/

/-- The same names in renamed blocks. -/
structure LayoutRel (w : World) (Λ Λ' : Layout) : Prop where
  symbol : ∀ i b, Λ.symbol i = some b → ∃ b', Λ'.symbol i = some b' ∧ w.maps b b'
  literal : ∀ c b, Λ.literal c = some b → ∃ b', Λ'.literal c = some b' ∧ w.maps b b'

theorem LayoutRel.mono {w u : World} (h : w ≤ u) {Λ Λ' : Layout} (k : LayoutRel w Λ Λ') :
    LayoutRel u Λ Λ' where
  symbol i b e := let ⟨b', h', hb⟩ := k.symbol i b e; ⟨b', h', hb.mono h⟩
  literal i b e := let ⟨b', h', hb⟩ := k.literal i b e; ⟨b', h', hb.mono h⟩

/-- Local objects with their sizes. The right side owns them all. -/
def SlotRel (w : World) (s s' : Nat × Block × Int) : Prop :=
  s.1 = s'.1 ∧ w.maps s.2.1 s'.2.1 ∧ s.2.2 = s'.2.2 ∧
    Mem.Owns w.right s'.2.1 s.2.2

theorem SlotRel.mono {w u : World} (h : w ≤ u) {s s' : Nat × Block × Int} (k : SlotRel w s s') :
    SlotRel u s s' :=
  ⟨k.1, k.2.1.mono h, k.2.2.1, h.keeps (Mem.valid_block_inject_2 k.2.1 w.inj) k.2.2.2⟩

def SlotsRel (w : World) : List (Nat × Block × Int) → List (Nat × Block × Int) → Prop :=
  ListForall2 (SlotRel w)

theorem SlotsRel.mono {w u : World} (h : w ≤ u) {E E' : List (Nat × Block × Int)}
    (k : SlotsRel w E E') : SlotsRel u E E' := by
  induction k with
  | nil => exact .nil
  | cons hs _ ih => exact .cons (hs.mono h) ih

theorem SlotsRel.lookup {w : World} {E E' : List (Nat × Block × Int)} (h : SlotsRel w E E')
    (i : Nat) : (E.lookup i = none ∧ E'.lookup i = none) ∨
      ∃ s s', E.lookup i = some s ∧ E'.lookup i = some s' ∧ SlotRel w (i, s) (i, s') := by
  induction h with
  | nil => exact .inl ⟨rfl, rfl⟩
  | cons hs _ ih =>
    rename_i a a' _ _ _
    rcases a with ⟨k, s⟩
    rcases a' with ⟨k', s'⟩
    obtain ⟨he, hs⟩ := hs
    cases he
    simp only [List.lookup_cons]
    cases hk : i == k
    · exact ih
    · rw [beq_iff_eq] at hk; subst hk
      exact .inr ⟨s, s', rfl, rfl, rfl, hs⟩

/-- Two activations of functions with the same names. -/
structure CtxRel (w : World) (Γ Γ' : Ctx) : Prop where
  names : Γ.names = Γ'.names
  layout : LayoutRel w Γ.layout Γ'.layout
  call : OracleRel w Γ.call Γ'.call
  slots : SlotsRel w Γ.slots Γ'.slots

theorem CtxRel.mono {w u : World} (h : w ≤ u) {Γ Γ' : Ctx} (k : CtxRel w Γ Γ') : CtxRel u Γ Γ' :=
  ⟨k.names, k.layout.mono h, k.call.mono h, k.slots.mono h⟩

variable {Γ Γ' : Ctx}

theorem CtxRel.find (h : CtxRel w Γ Γ') (i : Nat) : Fits w.maps (Γ.find i) (Γ'.find i) := by
  unfold Ctx.find
  rcases h.slots.lookup i with ⟨h₁, h₂⟩ | ⟨s, s', h₁, h₂, hs⟩
  · rw [h₁, h₂]
    exact fun b hb => h.layout.symbol i b hb
  · rw [h₁, h₂]
    exact .some hs.2.1

theorem CtxRel.type (h : CtxRel w Γ Γ') (e : C.exp) : Γ'.type e = Γ.type e := by
  simp only [Ctx.type, h.names]

theorem real_rel {f : C.float_cst} {k : C.fkind} {v : Val} (h : real f k = some v) : w.rel v v := by
  unfold real at h
  dsimp only at h
  split at h
  · cases h; constructor
  · cases h; constructor
  · contradiction

mutual
/-- An expression has renamed results in renamed memories. -/
theorem eval_sim : ∀ (e : C.exp) (w : World) (Γ Γ' : Ctx), CtxRel w Γ Γ' →
    Sim w ItemRel (eval Γ w.left e) (eval Γ' w.right e)
  | .mk (.EConst c) _, w, Γ, Γ', h => by
      have hl : ∀ c, Sim w ItemRel
          (do return (.place (← Γ.layout.literal c) POfs.zero, w.left, []))
          (do return (.place (← Γ'.layout.literal c) POfs.zero, w.right, [])) := fun c =>
        Fits.bind (r := w.maps) (fun b hb => h.layout.literal c b hb) fun _ _ hb =>
          Sim.done w.le_refl .nil (.place hb)
      cases c with
      | CInt n k _ =>
          simp only [eval]
          refine Sim.done w.le_refl .nil (.value ?_)
          unfold Scalars.literal
          split <;> constructor
      | CEnum _ n =>
          simp only [eval]
          refine Sim.done w.le_refl .nil (.value ?_)
          unfold Scalars.literal
          split <;> constructor
      | CFloat f k =>
          simp only [eval]
          exact Fits.step fun v hv => Sim.done w.le_refl .nil (.value (real_rel hv))
      | _ => simp only [eval]; exact hl _
  | .mk (.ESizeof t) _, w, Γ, Γ', h => by
      simp only [eval, h.names]
      exact Fits.step fun _ _ => Sim.done w.le_refl .nil (.value (.inject_long _))
  | .mk (.EAlignof t) _, w, Γ, Γ', h => by
      simp only [eval, h.names]
      exact Fits.step fun _ _ => Sim.done w.le_refl .nil (.value (.inject_long _))
  | .mk (.EVar id) _, w, Γ, Γ', h => by
      simp only [eval]
      exact (h.find id.stamp).bind fun _ _ hb => Sim.done w.le_refl .nil (.place hb)
  | .mk (.EUnop op e) _, w, Γ, Γ', h => by
      simp only [eval, h.names, h.type]
      exact Fits.step fun _ _ => evalUnary_sim op (eval_sim e w Γ Γ' h)
  | .mk (.EBinop op a b u) _, w, Γ, Γ', h => by
      simp only [eval, h.names, h.type]
      exact Fits.step fun _ _ => Fits.step fun _ _ =>
        evalBinary_sim op (eval_sim a w Γ Γ' h) fun u hu => eval_sim b u Γ Γ' (h.mono hu)
  | .mk (.EConditional c a b) u, w, Γ, Γ', h => by
      simp only [eval, h.names, h.type]
      exact Fits.step fun _ _ => Fits.step fun _ _ => Fits.step fun _ _ => Fits.step fun _ _ =>
        evalConditional_sim (eval_sim c w Γ Γ' h) (fun u hu => eval_sim a u Γ Γ' (h.mono hu))
          fun u hu => eval_sim b u Γ Γ' (h.mono hu)
  | .mk (.ECast t e) _, w, Γ, Γ', h => by
      simp only [eval, h.names, h.type]
      refine Fits.step fun _ _ => Fits.step fun _ _ =>
        (converted_sim (eval_sim e w Γ Γ' h)).bind ?_
      rintro ⟨v, _, X⟩ ⟨v', _, X'⟩ ⟨u, hu, rfl, rfl, hX, hv⟩
      exact Sim.done hu hX (.value hv)
  | .mk (.ECall f as) _, w, Γ, Γ', h => by
      simp only [eval, h.names, h.type]
      have hf : ∀ t, Γ'.further t as = Γ.further t as := fun t => by simp only [Ctx.further, h.type]
      simp only [hf]
      exact Fits.step fun _ _ => Fits.step fun us _ => evalCall_sim h.call (eval_sim f w Γ Γ' h)
        fun ts u hu => evalArgs_sim as (ts ++ us) u Γ Γ' (h.mono hu)
  | .mk (.ECompound ..) _, _, _, _, _ => by simp only [eval]; exact .none

theorem evalArgs_sim : ∀ (as : List C.exp) (ts : List Ctypes.type) (w : World) (Γ Γ' : Ctx),
    CtxRel w Γ Γ' → Sim w ListRel (evalArgs Γ w.left as ts) (evalArgs Γ' w.right as ts)
  | [], [], w, _, _, _ => by simp only [evalArgs]; exact Sim.done w.le_refl .nil .nil
  | [], _ :: _, _, _, _, _ | _ :: _, [], _, _, _, _ => by simp only [evalArgs]; exact .none
  | a :: as, t :: ts, w, Γ, Γ', h => by
      simp only [evalArgs, h.names, h.type]
      exact Fits.step fun _ _ => evalMore_sim (converted_sim (eval_sim a w Γ Γ' h))
        fun u hu => evalArgs_sim as ts u Γ Γ' (h.mono hu)
end

theorem value_sim (h : CtxRel w Γ Γ') (e : C.exp) :
    Sim w World.rel (value Γ w.left e) (value Γ' w.right e) := by
  simp only [value, h.names, h.type]
  exact Fits.step fun _ _ => load_sim (eval_sim e w Γ Γ' h)

theorem LogRel.head {u : World} {k k' : Touch} {b b' : Block} {lo hi lo' hi' : Int} {Y Y' : Log}
    (h : LogRel u (.bytes k b lo hi :: Y) (.bytes k' b' lo' hi' :: Y')) : u.maps b b' ∧ lo' = lo ∧ hi' = hi := by
  cases h with
  | cons ha _ => cases ha with | bytes hb => exact ⟨hb, rfl, rfl⟩

/-- An expression statement. A counting statement has an update in its log on both sides or on
    none: the variable has the bytes of an integer on the left exactly if it has them on the right. -/
theorem discard_sim (h : CtxRel w Γ Γ') (e : C.exp) :
    Sim w World.rel (discard Γ w.left e) (discard Γ' w.right e) := by
  rintro ⟨v, m₁, L⟩ ho
  obtain ⟨X, hv, rfl⟩ := discard_iff.mp ho
  obtain ⟨⟨v', m₁', X'⟩, hv', u, hu, e₁, e₂, hX, hp⟩ := value_sim h e _ hv
  dsimp only at e₁ e₂ hX hp
  subst e₁ e₂
  refine ⟨_, discard_run hv', u, hu, rfl, rfl, ?_, hp⟩
  dsimp only
  rw [← h.names]
  cases hc : counts Γ.names e with
  | false => simpa using hX
  | true =>
    simp only [Bool.true_and]
    have hc' : counts Γ'.names e = true := by rw [← h.names]; exact hc
    obtain ⟨b, c, old, hold, hl, rfl⟩ := counts_load hc hv
    obtain ⟨b', c', old', -, -, rfl⟩ := counts_load hc' hv'
    obtain ⟨hbb, -, hhi⟩ := hX.head
    have hvb : valid_block w.left b :=
      Mem.perm_valid_block _ _ 0 _ _ ((Mem.load_valid_access _ _ _ _ _ hl).1 0
        ⟨Int.le_refl _, by have := size_chunk_pos c; omega⟩)
    have hwb : w.maps b b' := by
      cases hm : w.map b with
      | none => exact absurd hvb (hu.fresh hm hbb).1
      | some x =>
        obtain ⟨c₀, d₀⟩ := x
        have := hu.incr hm
        rw [World.maps] at hbb
        rw [hbb] at this
        cases this
        exact hm
    have hsol : solid w.left [Access.bytes .read b 0 (0 + size_chunk c), .bytes .pending b 0 (0 + size_chunk c)] =
        solid w.right [Access.bytes .read b' 0 (0 + size_chunk c'), .bytes .pending b' 0 (0 + size_chunk c')] := by
      rw [Bool.eq_iff_iff, hhi]
      exact ⟨solid_inject w.inj hwb, solid_of_inject w.inj hwb hl hold⟩
    rw [hsol]
    split
    · exact hX.fuse
    · exact hX

theorem valueAt_sim (h : CtxRel w Γ Γ') (t : Ctypes.type) (e : C.exp) :
    Sim w World.rel (valueAt Γ t w.left e) (valueAt Γ' t w.right e) := by
  simp only [valueAt, h.names, h.type]
  exact Fits.step fun _ _ => converted_sim (eval_sim e w Γ Γ' h)

theorem test_sim (h : CtxRel w Γ Γ') (e : C.exp) :
    Sim w Same (test Γ w.left e) (test Γ' w.right e) := by
  simp only [test, h.names, h.type]
  refine Fits.step fun _ _ => (rvalue_sim (eval_sim e w Γ Γ' h)).bind ?_
  rintro ⟨v, _, X⟩ ⟨v', _, X'⟩ ⟨u, hu, rfl, rfl, hX, hv⟩
  exact (truth_fits hv _).bind fun _ _ hb => Sim.done hu hX hb

end LCC.Cparser.CSemantics.Objects
