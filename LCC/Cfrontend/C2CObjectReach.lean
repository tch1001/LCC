/-
  Effects on the cells, from evaluations of the typed semantics. A typed
  evaluation has an order and a log. `Reach` keeps of it what holds from
  any cells that look like the memory at its start, and logs without a
  conflict put two evaluations in no order.
-/
import LCC.Cfrontend.C2CObjectExpr
import LCC.Cfrontend.C2CObjectPrune
import LCC.Cfrontend.C2CObjectTree
import LCC.Cfrontend.C2CObjectUpdate
import LCC.Cparser.ObjectLocal

namespace LCC.Cfrontend.C2CProof.Objects
open Cparser Csem Ctypes Csyntax Cop
open Cparser.CSemantics.Objects hiding Local
open Mem (valid_block)

variable {m m₁ m₂ : Mem} {σ σ' : Cells} {S : Site} {j : Val.Meminj}

/-- The cells of the blocks that exist. -/
def Like (m : Mem) (σ : Cells) : Prop := ∀ b o, valid_block m b → σ b o = view m b o

theorem Like.span (h : Like m σ) {b : Block} {lo hi : Int} {k : PermKind} {p : Permission}
    (hp : Mem.range_perm m b lo hi k p) : Span σ b lo hi k p := fun o ho => by
  rw [h b o (Mem.perm_valid_block _ _ _ _ _ (hp o ho))]; exact hp o ho

theorem Like.access (h : Like m σ) {b : Block} {c : MemoryChunk} {o : Int} {p : Permission} (hb : valid_block m b)
    (hp : Mem.valid_access m c b o p) : Access σ c b o p :=
  ⟨fun i hi => by rw [h b i hb]; exact hp.1 i hi, hp.2⟩

/-- What a computation from `m` to `m₁` may touch, and what it may modify.
    The bytes of a slot that it only updates are modified and not touched. -/
def Rd (m m₁ : Mem) (Z : Log) : Foot := fun b o =>
  (valid_block m b ∧ (Reads Z b o ∨ Sets Z b o)) ∨ (¬ valid_block m b ∧ valid_block m₁ b)

def Wr (m m₁ : Mem) (Z : Log) : Foot := fun b o =>
  (valid_block m b ∧ Writes Z b o) ∨ (¬ valid_block m b ∧ valid_block m₁ b)

/-- Nothing is written at the offset `k` or before it. -/
def Low (k : Int) (Z : Log) : Prop := ∀ b o, Writes Z b o → k < o

/-- There is a number below all offsets of a log. -/
theorem low_exists (Z : Log) : ∃ k < 0, Low k Z := by
  induction Z with
  | nil => exact ⟨-1, by decide, fun _ _ h => absurd h CSemantics.Objects.Writes.nil⟩
  | cons a Z ih =>
    obtain ⟨k, hk, h⟩ := ih
    have cons : ∀ {b o}, Writes (a :: Z) b o → Writes [a] b o ∨ Writes Z b o := fun h => Writes.append.mp h
    cases a with
    | event => exact ⟨k, hk, fun b o hw => (cons hw).elim (fun ⟨_, _, _, _, h, _⟩ => by simp at h) (h b o)⟩
    | bytes t c lo hi =>
      refine ⟨min k (lo - 1), by omega, fun b o hw => ?_⟩
      rcases cons hw with ⟨_, _, _, _, hm, h₁, _⟩ | hw
      · cases List.mem_singleton.mp hm; omega
      · have := h b o hw; omega

theorem Low.mono {k : Int} {Y Z : Log} (h : Low k Z) (hs : ∀ b o, Writes Y b o → Writes Z b o) : Low k Y :=
  fun b o hw => h b o (hs b o hw)

theorem Low.left {k : Int} {Y Z : Log} (h : Low k (Y ++ Z)) : Low k Y :=
  h.mono fun _ _ h => Writes.append.mpr (.inl h)

theorem Low.right {k : Int} {Y Z : Log} (h : Low k (Y ++ Z)) : Low k Z :=
  h.mono fun _ _ h => Writes.append.mpr (.inr h)

/-- At the mark there are only new blocks. -/
theorem Low.new {k : Int} {Z : Log} (h : Low k Z) {b : Block} (hw : Wr m m₁ Z b k) :
    ¬ valid_block m b ∧ valid_block m₁ b :=
  hw.resolve_left fun hw => absurd (h b k hw.2) (Int.lt_irrefl k)

/-- What happens to the cells, with the bytes read and written, the slots
    updated, and the events. -/
abbrev Effect := Cells → Cells → Foot → Foot → Slots → Trace → Prop

/-- An effect depends on the bytes it touches and the amounts in its slots,
    and changes the bytes it writes. -/
structure Proper (P : Effect) : Prop where
  fact : ∀ {σ σ' X W R T}, P σ σ' X W R T → Fact σ σ' X W R
  cong : ∀ {σ σ' X W R T}, P σ σ' X W R T → Moves (P · · X W R T) σ σ' X W R

theorem Proper.den (hS : Local S) (K : Mode) (a : expr) (v : Val) :
    Proper fun σ σ' X W R T => Den S j σ K a v σ' X W R T :=
  ⟨fun h => h.facts hS, fun h => h.cong hS⟩

theorem Proper.args (hS : Local S) (el : exprlist) (ts : List Ctypes.type) (vs : List Val) :
    Proper fun σ σ' X W R T => DenArgs S j σ el ts vs σ' X W R T :=
  ⟨fun h => h.facts hS, fun h => h.cong hS⟩

/-- The computation from `m` to `m₁` with the log `Z` has the effect `P`, if
    the mark of the site is below the log. -/
structure Reach (S : Site) (m : Mem) (P : Effect) (m₁ : Mem) (Z : Log) : Prop where
  next : Pos.le m.nextblock m₁.nextblock
  same : ∀ b o, valid_block m b → ¬ Writes Z b o → view m₁ b o = view m b o
  effect : Low S.mark Z → ∀ σ, Like m σ → ∃ σ' X W R, P σ σ' X W R (events Z) ∧ Like m₁ σ' ∧
    (∀ b o, X b o → Rd m m₁ Z b o) ∧ (∀ b o, W b o → Wr m m₁ Z b o) ∧ ∀ r, R r → Upd Z r

variable {P Q G : Effect} {X Y Z : Log}

theorem events_append (X Y : Log) : events (X ++ Y) = events X ++ events Y := List.filterMap_append ..

theorem events_settle (X : Log) : events (settle X) = events X := by
  induction X with
  | nil => rfl
  | cons a X ih =>
    have h : ∀ Z : Log, a :: Z = [a] ++ Z := fun _ => rfl
    rw [h, settle, List.map_append, events_append, events_append]
    refine congrArg₂ _ ?_ ih
    cases a with
    | bytes k => cases k <;> rfl
    | event => rfl

/-- Of two logs without a conflict, one has no event. -/
theorem apart_events (h : apart X Y) : events X = [] ∨ events Y = [] := by
  by_cases hX : ∃ e, .event e ∈ X
  · obtain ⟨e, he⟩ := hX
    refine .inr (List.filterMap_eq_nil_iff.mpr fun a ha => ?_)
    have := List.all_eq_true.mp (List.all_eq_true.mp h _ he) a ha
    cases a <;> simp_all [Access.clash]
  · refine .inl (List.filterMap_eq_nil_iff.mpr fun a ha => ?_)
    cases a with
    | bytes => rfl
    | event e => exact absurd ⟨e, ha⟩ hX

theorem Reach.map (h : Reach S m P m₁ Z) (f : ∀ σ σ' X W R T, P σ σ' X W R T → Q σ σ' X W R T) :
    Reach S m Q m₁ Z :=
  ⟨h.next, h.same, fun hk σ hσ =>
    let ⟨σ', X, W, R, hp, hr⟩ := h.effect hk σ hσ; ⟨σ', X, W, R, f _ _ _ _ _ _ hp, hr⟩⟩

/-- The headers and other bytes that the log `Z` reads, in the blocks of `m`. -/
def Asked (m : Mem) (Z : Log) : Foot := fun b o => valid_block m b ∧ Reads Z b o

/-- An operator after a computation may look at what the log has. -/
theorem Reach.ask (h : Reach S m P m₁ Z)
    (f : ∀ σ σ' X W R T, Like m₁ σ' → P σ σ' X W R T → Q σ σ' (join X (Asked m₁ Z)) W R T) :
    Reach S m Q m₁ Z :=
  ⟨h.next, h.same, fun hk σ hσ =>
    let ⟨σ', _, W, R, hp, hl, hx, hw⟩ := h.effect hk σ hσ
    ⟨σ', _, W, R, f _ _ _ _ _ _ hl hp, hl, fun b o hb => hb.elim (hx b o) fun hb =>
      (Classical.em (valid_block m b)).imp (fun hv => ⟨hv, .inl hb.2⟩) fun hv => ⟨hv, hb.1⟩, hw⟩⟩

theorem Reach.log (h : Reach S m P m₁ Z) (hr : ∀ b o, Reads Z b o → Reads Y b o)
    (hs : ∀ b o, Sets Z b o → Sets Y b o) (hw : ∀ b o, Writes Z b o → Writes Y b o) (he : events Z = events Y)
    (hu : ∀ r, Upd Z r → Upd Y r) : Reach S m P m₁ Y := by
  refine ⟨h.next, fun b o hb hn => h.same b o hb (mt (hw b o) hn), fun hk σ hσ => ?_⟩
  obtain ⟨σ', X, W, R, hp, hl, hx, hw', hR⟩ := h.effect (hk.mono hw) σ hσ
  refine ⟨σ', X, W, R, he ▸ hp, hl, fun b o k => ?_, fun b o k => ?_, fun r k => hu r (hR r k)⟩
  · exact (hx b o k).imp_left fun ⟨h, k⟩ => ⟨h, k.imp (hr b o) (hs b o)⟩
  · exact (hw' b o k).imp_left fun ⟨h, k⟩ => ⟨h, hw b o k⟩

theorem Reach.settle (h : Reach S m P m₁ (X ++ Y)) : Reach S m P m₁ (settle X ++ Y) :=
  h.log (fun b o => by simp only [Reads.append, Reads.settle]; exact id)
    (fun b o => by simp only [Sets.append, Sets.settle]; exact id)
    (fun b o => by simp only [Writes.append, Writes.settle]; exact id)
    (by simp only [events_append, events_settle]) fun r => by simp only [Upd.append, Upd.settle]; exact id

/-- Nothing happens. -/
theorem Reach.idle (h : ∀ σ, P σ σ no no idle []) : Reach S m P m [] :=
  ⟨Pos.le_refl _, fun _ _ _ _ => rfl, fun _ σ hσ =>
    ⟨σ, no, no, _, h σ, hσ, fun _ _ h => h.elim, fun _ _ h => h.elim, fun _ h => h.elim⟩⟩

private theorem step_rd (h₁ : Pos.le m.nextblock m₁.nextblock) (h₂ : Pos.le m₁.nextblock m₂.nextblock)
    {A C : Foot} (hA : ∀ b o, A b o → Rd m m₁ X b o) (hC : ∀ b o, C b o → Rd m₁ m₂ Y b o) :
    ∀ b o, join A C b o → Rd m m₂ (X ++ Y) b o := by
  rintro b o (h | h)
  · rcases hA b o h with ⟨hv, h⟩ | ⟨hn, hv⟩
    · exact .inl ⟨hv, by simp only [Reads.append, Sets.append]; tauto⟩
    · exact .inr ⟨hn, Pos.lt_le_trans hv h₂⟩
  · rcases hC b o h with ⟨hv, h⟩ | ⟨hn, hv⟩
    · by_cases hm : valid_block m b
      · exact .inl ⟨hm, by simp only [Reads.append, Sets.append]; tauto⟩
      · exact .inr ⟨hm, Pos.lt_le_trans hv h₂⟩
    · exact .inr ⟨fun h => hn (Pos.lt_le_trans h h₁), hv⟩

private theorem step_wr (h₁ : Pos.le m.nextblock m₁.nextblock) (h₂ : Pos.le m₁.nextblock m₂.nextblock)
    {A C : Foot} (hA : ∀ b o, A b o → Wr m m₁ X b o) (hC : ∀ b o, C b o → Wr m₁ m₂ Y b o) :
    ∀ b o, join A C b o → Wr m m₂ (X ++ Y) b o := by
  rintro b o (h | h)
  · rcases hA b o h with ⟨hv, h⟩ | ⟨hn, hv⟩
    · exact .inl ⟨hv, Writes.append.mpr (.inl h)⟩
    · exact .inr ⟨hn, Pos.lt_le_trans hv h₂⟩
  · rcases hC b o h with ⟨hv, h⟩ | ⟨hn, hv⟩
    · by_cases hm : valid_block m b
      · exact .inl ⟨hm, Writes.append.mpr (.inr h)⟩
      · exact .inr ⟨hm, Pos.lt_le_trans hv h₂⟩
    · exact .inr ⟨fun h => hn (Pos.lt_le_trans h h₁), hv⟩

theorem Reach.same_seq (ha : Reach S m P m₁ X) (hb : Reach S m₁ Q m₂ Y) (b : Block) (o : Int)
    (hv : valid_block m b) (hn : ¬ Writes (X ++ Y) b o) : view m₂ b o = view m b o :=
  (hb.same b o (Pos.lt_le_trans hv ha.next) (mt (Writes.append.mpr ∘ .inr) hn)).trans
    (ha.same b o hv (mt (Writes.append.mpr ∘ .inl) hn))

/-- One computation after the other, with the memory between them. -/
def Then (m₁ : Mem) (P Q : Effect) : Effect := fun σ σ₂ X W R T => ∃ σ₁ A B C D R₁ R₂ T₁ T₂, Like m₁ σ₁ ∧
  P σ σ₁ A B R₁ T₁ ∧ Q σ₁ σ₂ C D R₂ T₂ ∧ Split S B D ∧ X = join A C ∧ W = join B D ∧ R = also R₁ R₂ ∧
  T = T₁ ++ T₂

theorem Reach.then (ha : Reach S m P m₁ X) (hb : Reach S m₁ Q m₂ Y) :
    Reach S m (Then (S := S) m₁ P Q) m₂ (X ++ Y) := by
  refine ⟨Pos.le_trans ha.next hb.next, ha.same_seq hb, fun hk σ hσ => ?_⟩
  obtain ⟨σ₁, A, B, R₁, hp, hl, hA, hB, hR₁⟩ := ha.effect hk.left σ hσ
  obtain ⟨σ₂, C, D, R₂, hq, hl₂, hC, hD, hR₂⟩ := hb.effect hk.right σ₁ hl
  refine ⟨σ₂, _, _, _, ⟨σ₁, A, B, C, D, R₁, R₂, _, _, hl, hp, hq, ?_, rfl, rfl, rfl, events_append ..⟩, hl₂,
    step_rd ha.next hb.next hA hC, step_wr ha.next hb.next hB hD,
    fun r h => Upd.append.mpr (h.imp (hR₁ r) (hR₂ r))⟩
  exact fun b h k => (hk.right.new (hD b _ k)).1 (hk.left.new (hB b _ h)).2

theorem Reach.seq (ha : Reach S m P m₁ X) (hb : Reach S m₁ Q m₂ Y)
    (f : ∀ σ σ₁ σ₂ A B C D R₁ R₂ T U, Like m₁ σ₁ → P σ σ₁ A B R₁ T → Q σ₁ σ₂ C D R₂ U → Split S B D →
      G σ σ₂ (join A C) (join B D) (also R₁ R₂) (T ++ U)) : Reach S m G m₂ (X ++ Y) :=
  (ha.then hb).map fun _ _ _ _ _ _ ⟨_, _, _, _, _, _, _, _, _, hl, hp, hq, hs, hx, hw, hr, ht⟩ =>
    hx ▸ hw ▸ hr ▸ ht ▸ f _ _ _ _ _ _ _ _ _ _ _ hl hp hq hs

/-- What a computation with the log `X` leaves of the memory `m`. -/
structure Past (m m₁ : Mem) (X : Log) : Prop where
  next : Pos.le m.nextblock m₁.nextblock
  same : ∀ b o, valid_block m b → ¬ Writes X b o → view m₁ b o = view m b o

theorem Reach.past (h : Reach S m P m₁ X) : Past m m₁ X := ⟨h.next, h.same⟩

theorem Past.valid {b : Block} (h : Past m m₁ X) (hb : valid_block m b) : valid_block m₁ b :=
  Pos.lt_le_trans hb h.next

theorem _root_.LCC.Mem.Rest.past (r : Mem.Rest (-margin) m.nextblock (Writes X) m m₁) : Past m m₁ X where
  next := r.next
  same b o hb hn := by
    have h₁ := r.contents b o hb hn
    have h₂ := r.byte b o hb hn
    simp only [view, contents, h₁, h₂]
    split
    · subst o; rw [r.block b hb hn]
    · rfl

/-- What a local computation leaves of the old memory. -/
theorem local_past {α : Type} {c : Mem → Option (Out α)} {a : α} {calm : Calm}
    (hc : Cparser.CSemantics.Objects.Local c calm) (h : c m = some (a, m₁, Z)) : Past m m₁ Z :=
  ((hc _ _ _ _ h).2.2.1 _ (Pos.le_refl _)).past

/-- The log `Y` has nothing about the blocks that `m₁` has more than `m`. -/
def Unseen (m m₁ : Mem) (Y : Log) : Prop :=
  ∀ b o, ¬ valid_block m b → valid_block m₁ b → ¬ Reads Y b o ∧ ¬ Writes Y b o

/-- Two effects in no order. -/
def Both (P Q : Effect) : Effect := fun σ τ X W R T => ∃ σ₁ σ₂ A B C D R₁ R₂ T₁ T₂, P σ σ₁ A B R₁ T₁ ∧
  Q σ σ₂ C D R₂ T₂ ∧ Apart A B R₁ C D R₂ T₁ T₂ ∧ Joins σ σ₁ σ₂ τ B R₁ R₂ ∧ X = join A C ∧ W = join B D ∧
  R = also R₁ R₂ ∧ T = T₁ ++ T₂

/-- The slots that a computation with the log `X` only updates have the
    integers that they had, moved by some amounts. -/
def Shifts (m m₁ : Mem) (X : Log) : Prop :=
  ∀ r : Slot, valid_block m r.b → Only X r → ∃ d, On r (view m₁) (bump r d (view m))

/-- A computation that changes no slot. -/
theorem Past.shifts (h : Past m m₁ X) (hn : ∀ r, ¬ Upd X r) : Shifts m m₁ X := fun r hv ho =>
  ⟨0, fun b o hb => by rw [bump_zero]; exact hb.1 ▸ h.same r.b o hv (ho.still (hn r) (hb.1 ▸ hb))⟩

/-- The slots in the blocks of `m` that a log updates. -/
def Ups (m : Mem) (Z : Log) : Slots := fun r => valid_block m r.b ∧ Upd Z r

theorem Ups.sub : ∀ b o, Wr m m₁ Z b o → Rd m m₁ Z b o ∨ covers (Ups m Z) b o := by
  rintro b o (⟨hv, hw⟩ | h)
  · rcases writes_cases hw with hs | ⟨r, hr, hx⟩
    · exact .inl (.inl ⟨hv, .inr hs⟩)
    · exact .inr ⟨r, ⟨hx.1 ▸ hv, hr⟩, hx⟩
  · exact .inl (.inr h)

theorem Ups.cov : ∀ b o, covers (Ups m Z) b o → Wr m m₁ Z b o := fun b o ⟨r, hr, hx⟩ =>
  .inl ⟨hx.1 ▸ hr.1, hr.2.writes hx⟩

/-- A slot that the footprint of a computation leaves out is only updated. -/
theorem Ups.only {r : Slot} (hc : Clean (Rd m m₁ Z) (Ups m Z) r) (hv : valid_block m r.b) : Only Z r :=
  ⟨fun b o hb => ⟨fun h => hc.1 b o hb (.inl ⟨hb.1 ▸ hv, .inl h⟩), fun h => hc.1 b o hb (.inl ⟨hb.1 ▸ hv, .inr h⟩)⟩,
    fun q hq hm => hc.2 q ⟨by obtain ⟨b, o, hb, hx⟩ := hm; rw [← hx.1, hb.1]; exact hv, hq⟩ hm⟩

theorem Ups.high {k : Int} (hl : Low k Z) (c : Block) : ¬ covers (Ups m Z) c k := fun ⟨_, hr, hx⟩ =>
  Int.lt_irrefl k (hl c k (hr.2.writes hx))

/-- Two computations without a conflict have no order. The second one does
    not know the blocks that the first one creates. -/
theorem Reach.both (hP : Proper P) (hQ : Proper Q)
    (ha : Reach S m P m₁ X) (hb : Reach S m₁ Q m₂ Y) (hap : apart X Y) (hu : Shifts m m₁ X → Unseen m m₁ Y) :
    Reach S m (Both P Q) m₂ (X ++ Y) := by
  refine ⟨Pos.le_trans ha.next hb.next, ha.same_seq hb, fun hk σ hσ => ?_⟩
  obtain ⟨σ₁, A, B, R₁, hp, hl, hA, hB, hR₁⟩ := ha.effect hk.left σ hσ
  obtain ⟨σ₂, C, D, R₂, hq, hl₂, hC, hD, hR₂⟩ := hb.effect hk.right σ₁ hl
  have F₁ := hP.fact hp
  have F₂ := hQ.fact hq
  have hu : Unseen m m₁ Y := hu fun r hv ho => by
    have hc : Clean A R₁ r := by
      refine ⟨fun b o hr hx => ?_, fun q hq hm => ho.2 q (hR₁ q hq) hm⟩
      rcases hA b o hx with ⟨_, h⟩ | ⟨hn, _⟩
      · exact h.elim (ho.1 b o hr).1 (ho.1 b o hr).2
      · exact hn (hr.1 ▸ hv)
    obtain ⟨d, hd⟩ := F₁.move r hc
    have h₁ : On r (view m₁) σ₁ := fun b o hb => (hl b o (hb.1 ▸ Pos.lt_le_trans hv ha.next)).symm
    have h₂ : On r σ (view m) := fun b o hb => hσ b o (hb.1 ▸ hv)
    exact ⟨d, (h₁.trans hd).trans (h₂.shift d)⟩
  have hApart : Apart A B R₁ C D R₂ (events X) (events Y) := by
    refine ⟨?_, ?_, fun r q hr hq hm => apart_slots hap (hR₁ r hr) (hR₂ q hq) hm, apart_events hap⟩
    · intro b o h k
      have h₁ := (apart_touch hap (b := b) (o := o)).1
      rcases hB b o h with ⟨hv, h⟩ | ⟨hn, hv⟩ <;> rcases hC b o k with ⟨_, k⟩ | ⟨hn', _⟩
      · exact k.elim (h₁ h).1 (h₁ h).2
      · exact hn' (Pos.lt_le_trans hv ha.next)
      · exact k.elim (hu b o hn hv).1 fun k => (hu b o hn hv).2 k.writes
      · exact hn' hv
    · intro b o k h
      have h₂ := (apart_touch hap (b := b) (o := o)).2
      rcases hA b o h with ⟨hv, h⟩ | ⟨hn, hv⟩ <;> rcases hD b o k with ⟨_, k⟩ | ⟨hn', _⟩
      · exact h₂ h k
      · exact hn' (Pos.lt_le_trans hv ha.next)
      · exact (hu b o hn hv).2 k
      · exact hn' hv
  obtain ⟨σ₂', hq', hc⟩ := hQ.cong hq σ (Near.unseq F₁ F₂.cov hApart)
  exact ⟨σ₂, _, _, _, ⟨σ₁, σ₂', A, B, C, D, R₁, R₂, _, _, hp, hq', hApart, Joins.unseq F₁ F₂ hApart hc,
    rfl, rfl, rfl, events_append ..⟩, hl₂,
    step_rd ha.next hb.next hA hC, step_wr ha.next hb.next hB hD,
    fun r h => Upd.append.mpr (h.imp (hR₁ r) (hR₂ r))⟩

/-! ## Loads and stores -/

variable {K : Composites} {t : Ctypes.type} {b : Block} {o : Ptrofs} {v : Val}

theorem fetch_place (h : fetch K t m (.place b o) = some (v, Y)) :
    Reach S m (fun σ σ' X W R T => σ' = σ ∧ W = no ∧ R = idle ∧ T = [] ∧ Fetch t σ b o .Full v X) m Y := by
  refine ⟨Pos.le_refl _, fun _ _ _ _ => rfl, fun _ σ hσ => ?_⟩
  unfold fetch at h
  dsimp only at h
  split at h
  · rename_i chunk hmode
    obtain ⟨_, hv, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨w, hl, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    simp only [Mem.loadv] at hl
    split at hl <;> try contradiction
    rename_i hle
    unfold Mem.load at hl
    split at hl <;> try contradiction
    rename_i ha
    cases hl
    have hb : valid_block m b :=
      Mem.valid_access_valid_block _ _ _ _ (Mem.valid_access_implies _ _ _ _ _ _ ha (by constructor))
    have ha' := hσ.access hb ha
    refine ⟨σ, range b (POfs.unsigned o) (size_chunk chunk), no, idle, ⟨rfl, rfl, rfl, rfl, ?_⟩, hσ, ?_,
      fun _ _ h => h.elim, fun _ h => h.elim⟩
    · have := Fetch.value (σ := σ) chunk hmode hle ha'
      rw [bytes_congr (c := data σ b) (d := contents m b) fun i _ _ => congrArg Cell.val (hσ b i hb)] at this
      rwa [getN_bytes]
    · rintro c i ⟨rfl, hc⟩
      exact .inl ⟨hb, .inl (Reads.span.mpr ⟨rfl, hc⟩)⟩
  · rename_i hmode
    cases h
    exact ⟨σ, no, no, idle, ⟨rfl, rfl, rfl, rfl, .reference hmode⟩, hσ, fun _ _ h => h.elim, fun _ _ h => h.elim,
      fun _ h => h.elim⟩
  · rename_i hmode
    cases h
    exact ⟨σ, no, no, idle, ⟨rfl, rfl, rfl, rfl, .copy hmode⟩, hσ, fun _ _ h => h.elim, fun _ _ h => h.elim,
      fun _ h => h.elim⟩
  · contradiction

theorem assign_place (he : S.env = K.env)
    (h : assign K t b o v m = some ((), m₁, Z)) :
    Reach S m (fun σ σ' X W R T => Store S.env t σ b o .Full v v σ' X W ∧ R = idle ∧ T = []) m₁ Z := by
  obtain ⟨hn, hacc⟩ := assign_keeps h
  have hp : Past m m₁ Z := local_past (calm := {}) assign_local h
  refine ⟨hp.next, hp.same, fun _ σ hσ => ?_⟩
  have valid : ∀ {c}, valid_block m₁ c → valid_block m c := fun h => by unfold Mem.valid_block at *; rwa [← hn]
  unfold assign at h
  dsimp only at h
  split at h
  · rename_i chunk hmode
    obtain ⟨_, hv, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨m', hs, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    simp only [Mem.storev] at hs
    split at hs <;> try contradiction
    rename_i hle
    have ha := Mem.store_valid_access_3 _ _ _ _ _ _ hs
    have hb : valid_block m b :=
      Mem.valid_access_valid_block _ _ _ _ (Mem.valid_access_implies _ _ _ _ _ _ ha (by constructor))
    refine ⟨_, _, _, idle, ⟨.value chunk v hmode hle (hσ.access hb ha), rfl, rfl⟩, ?_, ?_, ?_, fun _ h => h.elim⟩
    · intro c i hc
      rw [store_view hs]
      simp only [put]
      rw [hσ c i (valid hc)]
    · exact fun c i hc => .inl ⟨hc.1 ▸ hb, .inr (Sets.span.mpr ⟨hc.1.symm, hc.2⟩)⟩
    · exact fun c i hc => .inl ⟨hc.1 ▸ hb, Writes.span.mpr ⟨hc.1.symm, hc.2⟩⟩
  · rename_i hmode
    split at h
    · rename_i c q
      obtain ⟨_, hv, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨vs, hl, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨m', hs, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      have hv : (alignof_blockcopy K.env t ∣ POfs.unsigned q) ∧
          (alignof_blockcopy K.env t ∣ POfs.unsigned o) ∧ separate b o c q (K.size t) = true := by
        simpa [guard] using hv
      have hsize : K.size t = sizeof S.env t := by rw [he]; rfl
      rw [hsize] at hv hl
      unfold Mem.loadbytes at hl
      split at hl <;> try contradiction
      rename_i hr
      cases hl
      have hr' := hr
      have hpos := sizeof_pos S.env t
      have hw' : Mem.range_perm m b (POfs.unsigned o) (POfs.unsigned o + sizeof S.env t)
          .Cur .Writable := by
        have := Mem.storebytes_range_perm _ _ _ _ _ hs
        rwa [getN_bytes, bytes_length, Int.toNat_of_nonneg hpos] at this
      refine ⟨_, _, _, idle, ⟨.copy c q hmode (by rw [he]; exact hv.1) (by rw [he]; exact hv.2.1) ?_
        (hσ.span hr') (hσ.span hw'), rfl, rfl⟩, ?_, ?_, ?_, fun _ h => h.elim⟩
      · have := hv.2.2
        simp only [separate, Bool.or_eq_true, bne_iff_ne, beq_iff_eq, decide_eq_true_eq] at this
        tauto
      · intro d i hd
        rw [storebytes_view hs, getN_bytes]
        have hsame : bytes (sizeof S.env t).toNat (POfs.unsigned q) (data σ c) =
            bytes (sizeof S.env t).toNat (POfs.unsigned q) (contents m c) := by
          refine bytes_congr fun i h₁ h₂ => congrArg Cell.val (hσ c i ?_)
          exact Mem.perm_valid_block _ _ _ _ _ (hr' i ⟨h₁, by omega⟩)
        rw [hsame]
        change _ = put (view m) b _ (bytes _ _ (contents m c)) d i
        simp only [put]
        rw [hσ d i (valid hd)]
      · rw [hsize]
        rintro d i (⟨rfl, h₁, h₂⟩ | ⟨rfl, h₁, h₂⟩)
        · exact .inl ⟨Mem.perm_valid_block _ _ _ _ _ (hr' i ⟨h₁, h₂⟩),
            .inl (Reads.append.mpr (.inl (Reads.span.mpr ⟨rfl, h₁, h₂⟩)))⟩
        · exact .inl ⟨Mem.perm_valid_block _ _ _ _ _ (hw' i ⟨h₁, h₂⟩),
            .inr (Sets.append.mpr (.inr (Sets.span.mpr ⟨rfl, h₁, h₂⟩)))⟩
      · rw [hsize]
        rintro d i ⟨rfl, h₁, h₂⟩
        exact .inl ⟨Mem.perm_valid_block _ _ _ _ _ (hw' i ⟨h₁, h₂⟩),
          Writes.append.mpr (.inr (Writes.span.mpr ⟨rfl, h₁, h₂⟩))⟩
    · contradiction
  · contradiction

/-- The address of an object or bit-field, and its bits. -/
def spot : Item → Option (Block × Ptrofs × bitfield)
  | .place b o => some (b, o, .Full)
  | .bits b o sz sg pos width => some (b, o, .Bits sz sg pos width)
  | .value _ => none

/-- A bit-field has the type of its values. -/
def Typed (t : Ctypes.type) : bitfield → Prop
  | .Full => True
  | .Bits sz sg _ width => t = memberType sz sg width

theorem Typed.item {i : Item} {f : bitfield} (hi : spot i = some (b, o, f)) (ht : Typed t f) : i.type t = t := by
  cases i <;> cases hi
  · rfl
  · exact ht.symm

theorem Typed.bits {sz : intsize} {sg : signedness} {pos width : Int} (ht : Typed t (.Bits sz sg pos width))
    (hf : fits sz pos width = true) : Bits t sz sg pos width := by
  simp only [fits, Bool.and_eq_true, decide_eq_true_eq] at hf
  obtain ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩ := hf
  exact ⟨⟨_, ht⟩, h₁, ⟨h₂, h₃⟩, h₄⟩

/-- The carrier of a bit-field in the cells. -/
theorem carrier_reach {sz : intsize} {c : Int32} (h : carrier m b o sz = some c) :
    POfs.unsigned o + size_chunk (Cop.chunk_for_carrier sz) ≤ I64.modulus ∧
      Mem.valid_access m (Cop.chunk_for_carrier sz) b (POfs.unsigned o) .Readable ∧
      valid_block m b ∧ ∀ σ, Like m σ → Carries σ b o sz c := by
  unfold carrier at h
  split at h <;> try contradiction
  rename_i c' hl
  cases h
  simp only [Mem.loadv] at hl
  split at hl <;> try contradiction
  rename_i hle
  unfold Mem.load at hl
  split at hl <;> try contradiction
  rename_i ha
  have hb : valid_block m b :=
    Mem.valid_access_valid_block _ _ _ _ (Mem.valid_access_implies _ _ _ _ _ _ ha (by constructor))
  refine ⟨hle, ha, hb, fun σ hσ => ?_⟩
  unfold Carries
  rw [bytes_congr (c := data σ b) (d := contents m b) fun i _ _ => congrArg Cell.val (hσ b i hb)]
  rw [getN_bytes] at hl
  exact Option.some.inj hl

theorem fetch_item {i : Item} {f : bitfield} (hi : spot i = some (b, o, f))
    (h : fetch K t m i = some (v, Y)) :
    Reach S m (fun σ σ' X W R T => σ' = σ ∧ W = no ∧ R = idle ∧ T = [] ∧ Fetch t σ b o f v X) m Y := by
  cases i <;> cases hi
  · exact fetch_place h
  · rename_i sz sg pos width
    unfold fetch at h
    dsimp only at h
    obtain ⟨_, hg, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    have hg : t = memberType sz sg width ∧ fits sz pos width = true := by simpa [guard] using hg
    obtain ⟨h₁, h₂, hb, h₃⟩ := carrier_reach hc
    refine ⟨Pos.le_refl _, fun _ _ _ _ => rfl, fun _ σ hσ => ⟨σ, _, no, idle, ⟨rfl, rfl, rfl, rfl,
      .bits (Typed.bits (pos := pos) hg.1 hg.2) h₁ (hσ.access hb h₂) (h₃ σ hσ)⟩, hσ, ?_, fun _ _ h => h.elim,
      fun _ h => h.elim⟩⟩
    rintro d i ⟨rfl, hd⟩
    exact .inl ⟨hb, .inl (Reads.span.mpr ⟨rfl, hd⟩)⟩

theorem store_item {i : Item} {f : bitfield} {w : Val} (hi : spot i = some (b, o, f)) (ht : Typed t f)
    (he : S.env = K.env) (h : store K t i v m = some (w, m₁, Z)) :
    Reach S m (fun σ σ' X W R T => Store S.env t σ b o f v w σ' X W ∧ R = idle ∧ T = []) m₁ Z := by
  cases i <;> cases hi
  · obtain ⟨⟨⟨⟩, m₂, Z'⟩, hm, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    exact assign_place he hm
  · rename_i sz sg pos width
    obtain ⟨hn, hacc⟩ := store_keeps h
    have hp : Past m m₁ Z := local_past (calm := {}) store_local h
    refine ⟨hp.next, hp.same, fun _ σ hσ => ?_⟩
    have valid : ∀ {c}, valid_block m₁ c → valid_block m c := fun h => by unfold Mem.valid_block at *; rwa [← hn]
    unfold store at h
    dsimp only at h
    split at h <;> try contradiction
    obtain ⟨_, hg, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨m', hs, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    have hg : fits sz pos width = true := by simpa [guard] using hg
    obtain ⟨h₁, _, hb, h₃⟩ := carrier_reach hc
    simp only [Mem.storev, if_pos h₁] at hs
    have ha := Mem.store_valid_access_3 _ _ _ _ _ _ hs
    refine ⟨_, _, _, idle, ⟨.bits (ht.bits hg) h₁ (hσ.access hb ha) (h₃ σ hσ), rfl, rfl⟩, ?_, ?_, ?_,
      fun _ h => h.elim⟩
    · intro c i hc
      rw [store_view hs]
      simp only [put]
      rw [hσ c i (valid hc)]
    · exact fun c i hc => .inl ⟨hc.1 ▸ hb, .inl (Reads.append.mpr (.inl (Reads.span.mpr ⟨hc.1.symm, hc.2⟩)))⟩
    · exact fun c i hc => .inl ⟨hc.1 ▸ hb, Writes.append.mpr (.inr (Writes.span.mpr ⟨hc.1.symm, hc.2⟩))⟩

/-! ## Operators

The typed semantics applies an operator in the memory `m`, and the log `Z` has
the pointers that the operator looks at. The result is the same in all
memories in which these pointers are valid. -/

section
variable {L : Foot} {v w u : Val} {s : Ctypes.type} {m' : Mem}

/-- The part of the typed memory whose pointers `Z` has looked at. -/
noncomputable def look (Z : Log) (m : Mem) : Mem := Mem.prune (fun b o => Reads Z b (-margin) ∧ o = -margin) m

theorem look_seen (Z : Log) (m : Mem) : Seen Z m (look Z m) := fun b h =>
  (Mem.prune_agree _ m).block b ⟨h, rfl⟩

structure Tells (m : Mem) (Z : Log) (σ : Cells) (L : Foot) : Prop where
  cells : ∀ b, valid_block m b → Reads Z b (-margin) → L b (-margin) ∧ σ b (-margin) = view m b (-margin)

theorem Tells.valid (h : Tells m Z σ L) (k : Knows j σ L m') {b c : Block} {d : Int} {o : Int} (hj : j b = some (c, d))
    (hp : Mem.valid_pointer (look Z m) b o = true) : d = 0 ∧ Mem.valid_pointer m' c o = true := by
  cases k.ren.delta hj
  obtain ⟨hF, hp⟩ := Mem.prune_perm.mp ((Mem.valid_pointer_nonempty_perm _ _ _).mp hp)
  have hR : Reads Z b (-margin) := hF.elim (·.1) (·.1)
  obtain ⟨hL, he⟩ := h.cells b (Mem.perm_valid_block _ _ _ _ _ hp) hR
  refine ⟨rfl, (Mem.valid_pointer_nonempty_perm _ _ _).mpr (k.perm hL hj ?_)⟩
  rw [he]; simpa [view, Mem.perm] using hp

theorem Tells.weak (h : Tells m Z σ L) (k : Knows j σ L m') (b : Block) (o : Ptrofs) (c : Block) (d : Int)
    (hj : j b = some (c, d)) (hp : Mem.weak_valid_pointer (look Z m) b (POfs.unsigned o) = true) :
    Mem.weak_valid_pointer m' c (POfs.unsigned (POfs.add o (POfs.repr d))) = true := by
  cases k.ren.delta hj
  rw [show POfs.add o (POfs.repr 0) = o by simp [POfs.add, POfs.repr, I64.add, I64.repr]]
  rw [Mem.weak_valid_pointer_spec] at hp ⊢
  exact hp.imp (fun hp => (h.valid k hj hp).2) fun hp => (h.valid k hj hp).2

theorem Tells.strong (h : Tells m Z σ L) (k : Knows j σ L m') (b : Block) (o : Ptrofs) (c : Block) (d : Int)
    (hj : j b = some (c, d)) (hp : Mem.valid_pointer (look Z m) b (POfs.unsigned o) = true) :
    Mem.valid_pointer m' c (POfs.unsigned (POfs.add o (POfs.repr d))) = true := by
  cases k.ren.delta hj
  rw [show POfs.add o (POfs.repr 0) = o by simp [POfs.add, POfs.repr, I64.add, I64.repr]]
  exact (h.valid k hj hp).2

/-- An operator that has the same result in all memories, or in all that agree on what it looks at. -/
theorem Tells.casts (h : Tells m Z σ L) (hf : ∀ M, Seen Z m M → sem_cast v s t M = sem_cast v s t m)
    (hs : sem_cast v s t m = some w) : Casts σ L v s t w := fun k hv =>
  sem_cast_inj _ _ _ (h.weak k) _ _ _ _ _ ((hf _ (look_seen Z m)).trans hs) hv

theorem Tells.truth (h : Tells m Z σ L) (hv : Looked t v Z) {c : Bool} (hs : bool_val v t m = some c) :
    Truth σ L v t c := fun k hi =>
  bool_val_inj _ _ _ (h.weak k) _ _ _ _ ((bool_looked hv (look_seen Z m)).trans hs) hi

theorem Tells.unary (h : Tells m Z σ L) (hv : Looked t v Z) {op : unary_operation}
    (hs : sem_unary_operation op v t m = some w) : Unary σ L op v t w := fun k hi =>
  sem_unary_operation_inj _ _ _ (h.weak k) _ _ _ _ _ ((unary_looked hv op (look_seen Z m)).trans hs) hi

theorem Tells.binary (h : Tells m Z σ L) {ce : composite_env} {op : binary_operation}
    (hf : ∀ M, Seen Z m M → sem_binary_operation ce op v s w t M = sem_binary_operation ce op v s w t m)
    (hs : sem_binary_operation ce op v s w t m = some u) : Binary σ L ce op v s w t u := by
  intro j m' v' w' k hv hw
  refine sem_binary_operation_inj j _ _ (h.strong k) (h.weak k) ?_ ?_ _ _ _ _ _ _ _ _ _
    ((hf _ (look_seen Z m)).trans hs) hv hw
  · intro b ofs c d hj _
    cases k.ren.delta hj
    have := I64.unsigned_range_2 ofs
    have hz : POfs.unsigned (POfs.repr 0) = 0 := rfl
    rw [hz, Int.add_zero]
    exact this
  · intro b₁ o₁ b₂ o₂ c₁ d₁ c₂ d₂ hne _ _ h₁ h₂
    refine .inl fun he => hne ?_
    subst he
    exact k.ren.inj h₁ h₂

end

end LCC.Cfrontend.C2CProof.Objects
