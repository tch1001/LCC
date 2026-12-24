/-
  Effects on the cells, from evaluations of the typed semantics. A typed
  evaluation has an order and a log. `Reach` keeps of it what holds from
  any cells that look like the memory at its start, and logs without a
  conflict put two evaluations in no order.
-/
import LCC.Cfrontend.C2CObjectExpr
import LCC.Cfrontend.C2CObjectTree
import LCC.Cparser.ObjectLocal

namespace LCC.Cfrontend.C2CProof.Objects
open Cparser Csem Ctypes Csyntax Cop
open Cparser.CSemantics.Objects hiding Local
open Mem (valid_block)
export Cparser.CSemantics.Objects (Writes Reads)

variable {m m₁ m₂ : Mem} {σ σ' : Cells} {S : Site} {j : Val.Meminj}

/-- The cells of the blocks that exist. -/
def Like (m : Mem) (σ : Cells) : Prop := ∀ b o, valid_block m b → σ b o = contents m b o

/-- What a computation from `m` to `m₁` may touch, and what it may modify. -/
def Rd (m m₁ : Mem) (Z : Log) : Foot := fun b o =>
  (valid_block m b ∧ (Reads Z b o ∨ Writes Z b o)) ∨ (¬ valid_block m b ∧ valid_block m₁ b)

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

/-- What happens to the cells, with the bytes read and written and the events. -/
abbrev Effect := Cells → Cells → Foot → Foot → Trace → Prop

/-- An effect depends on the bytes it touches and changes those it writes. -/
structure Proper (P : Effect) : Prop where
  sub : ∀ {σ σ' X W T}, P σ σ' X W T → ∀ b o, W b o → X b o
  frame : ∀ {σ σ' X W T}, P σ σ' X W T → ∀ b o, ¬ W b o → σ' b o = σ b o
  cong : ∀ {σ σ' X W T}, P σ σ' X W T → Moves (P · · X W T) σ σ' X W

theorem Proper.den (hS : Local S) (K : Mode) (a : expr) (v : Val) :
    Proper fun σ σ' X W T => Den S j σ K a v σ' X W T :=
  ⟨fun h => (h.facts hS).1, fun h => (h.facts hS).2, fun h => h.cong hS⟩

theorem Proper.args (hS : Local S) (el : exprlist) (ts : List Ctypes.type) (vs : List Val) :
    Proper fun σ σ' X W T => DenArgs S j σ el ts vs σ' X W T :=
  ⟨fun h => (h.facts hS).1, fun h => (h.facts hS).2, fun h => h.cong hS⟩

/-- The computation from `m` to `m₁` with the log `Z` has the effect `P`.
    The effect is known when the site has the permissions of a later
    memory, and its mark is below the log. -/
structure Reach (S : Site) (m : Mem) (P : Effect) (m₁ : Mem) (Z : Log) : Prop where
  grows : Grows m m₁
  same : ∀ b o, valid_block m b → ¬ Writes Z b o → contents m₁ b o = contents m b o
  effect : Grows m₁ S.base → Low S.mark Z → ∀ σ, Like m σ → ∃ σ' X W, P σ σ' X W (events Z) ∧ Like m₁ σ' ∧
    (∀ b o, X b o → Rd m m₁ Z b o) ∧ ∀ b o, W b o → Wr m m₁ Z b o

variable {P Q R : Effect} {X Y Z : Log}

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

theorem Reach.map (h : Reach S m P m₁ Z)
    (f : Grows m₁ S.base → ∀ σ σ' X W T, P σ σ' X W T → Q σ σ' X W T) : Reach S m Q m₁ Z :=
  ⟨h.grows, h.same, fun hM hk σ hσ =>
    let ⟨σ', X, W, hp, hr⟩ := h.effect hM hk σ hσ; ⟨σ', X, W, f hM _ _ _ _ _ hp, hr⟩⟩

theorem Reach.log (h : Reach S m P m₁ Z) (hr : ∀ b o, Reads Z b o → Reads Y b o)
    (hw : ∀ b o, Writes Z b o → Writes Y b o) (he : events Z = events Y) : Reach S m P m₁ Y := by
  refine ⟨h.grows, fun b o hb hn => h.same b o hb (mt (hw b o) hn), fun hM hk σ hσ => ?_⟩
  obtain ⟨σ', X, W, hp, hl, hx, hw'⟩ := h.effect hM (hk.mono hw) σ hσ
  refine ⟨σ', X, W, he ▸ hp, hl, fun b o k => ?_, fun b o k => ?_⟩
  · exact (hx b o k).imp_left fun ⟨h, k⟩ => ⟨h, k.imp (hr b o) (hw b o)⟩
  · exact (hw' b o k).imp_left fun ⟨h, k⟩ => ⟨h, hw b o k⟩

theorem Reach.settle (h : Reach S m P m₁ (X ++ Y)) : Reach S m P m₁ (settle X ++ Y) :=
  h.log (fun b o => by simp only [Reads.append, Reads.settle]; exact id)
    (fun b o => by simp only [Writes.append, Writes.settle]; exact id)
    (by simp only [events_append, events_settle])

/-- Nothing happens. -/
theorem Reach.idle (h : ∀ σ, P σ σ no no []) : Reach S m P m [] :=
  ⟨.refl m, fun _ _ _ _ => rfl, fun _ _ σ hσ =>
    ⟨σ, no, no, h σ, hσ, fun _ _ h => h.elim, fun _ _ h => h.elim⟩⟩

private theorem step_rd (h₁ : Pos.le m.nextblock m₁.nextblock) (h₂ : Pos.le m₁.nextblock m₂.nextblock)
    {A C : Foot} (hA : ∀ b o, A b o → Rd m m₁ X b o) (hC : ∀ b o, C b o → Rd m₁ m₂ Y b o) :
    ∀ b o, join A C b o → Rd m m₂ (X ++ Y) b o := by
  rintro b o (h | h)
  · rcases hA b o h with ⟨hv, h⟩ | ⟨hn, hv⟩
    · exact .inl ⟨hv, by simp only [Reads.append, Writes.append]; tauto⟩
    · exact .inr ⟨hn, Pos.lt_le_trans hv h₂⟩
  · rcases hC b o h with ⟨hv, h⟩ | ⟨hn, hv⟩
    · by_cases hm : valid_block m b
      · exact .inl ⟨hm, by simp only [Reads.append, Writes.append]; tauto⟩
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
    (hv : valid_block m b) (hn : ¬ Writes (X ++ Y) b o) : contents m₂ b o = contents m b o :=
  (hb.same b o (ha.grows.valid hv) (mt (Writes.append.mpr ∘ .inr) hn)).trans
    (ha.same b o hv (mt (Writes.append.mpr ∘ .inl) hn))

/-- One computation after the other. -/
theorem Reach.seq (ha : Reach S m P m₁ X) (hb : Reach S m₁ Q m₂ Y)
    (f : Grows m₂ S.base → ∀ σ σ₁ σ₂ A B C D T U, P σ σ₁ A B T → Q σ₁ σ₂ C D U → Split S B D →
      R σ σ₂ (join A C) (join B D) (T ++ U)) : Reach S m R m₂ (X ++ Y) := by
  refine ⟨ha.grows.trans hb.grows, ha.same_seq hb, fun hM hk σ hσ => ?_⟩
  obtain ⟨σ₁, A, B, hp, hl, hA, hB⟩ := ha.effect (hb.grows.trans hM) hk.left σ hσ
  obtain ⟨σ₂, C, D, hq, hl₂, hC, hD⟩ := hb.effect hM hk.right σ₁ hl
  refine ⟨σ₂, _, _, events_append .. ▸ f hM _ _ _ _ _ _ _ _ _ hp hq ?_, hl₂, step_rd ha.grows.next hb.grows.next hA hC,
    step_wr ha.grows.next hb.grows.next hB hD⟩
  exact fun b h k => (hk.right.new (hD b _ k)).1 (hk.left.new (hB b _ h)).2

/-- What a computation with the log `X` leaves of the memory `m`. -/
structure Past (m m₁ : Mem) (X : Log) : Prop where
  grows : Grows m m₁
  same : ∀ b o, valid_block m b → ¬ Writes X b o → contents m₁ b o = contents m b o

theorem Reach.past (h : Reach S m P m₁ X) : Past m m₁ X := ⟨h.grows, h.same⟩

/-- The log `Y` has nothing about the blocks that `m₁` has more than `m`. -/
def Unseen (m m₁ : Mem) (Y : Log) : Prop :=
  ∀ b o, ¬ valid_block m b → valid_block m₁ b → ¬ Reads Y b o ∧ ¬ Writes Y b o

/-- Two computations without a conflict have no order. The second one does
    not know the blocks that the first one creates. -/
theorem Reach.pair (hP : Proper P) (hQ : Proper Q)
    (ha : Reach S m P m₁ X) (hb : Reach S m₁ Q m₂ Y) (hap : apart X Y) (hu : Unseen m m₁ Y)
    (f : Grows m₂ S.base → ∀ σ σ₁ σ₂ A B C D T U, P σ σ₁ A B T → Q σ σ₂ C D U → Apart A B C D T U →
      R σ (merge B σ₁ σ₂) (join A C) (join B D) (T ++ U)) : Reach S m R m₂ (X ++ Y) := by
  refine ⟨ha.grows.trans hb.grows, ha.same_seq hb, fun hM hk σ hσ => ?_⟩
  obtain ⟨σ₁, A, B, hp, hl, hA, hB⟩ := ha.effect (hb.grows.trans hM) hk.left σ hσ
  obtain ⟨σ₂, C, D, hq, hl₂, hC, hD⟩ := hb.effect hM hk.right σ₁ hl
  have hApart : Apart A B C D (events X) (events Y) := by
    refine ⟨?_, ?_, apart_events hap⟩
    · intro b o h k
      have h₁ := (apart_bytes hap (b := b) (o := o)).1
      rcases hB b o h with ⟨hv, h⟩ | ⟨hn, hv⟩ <;> rcases hC b o k with ⟨_, k⟩ | ⟨hn', _⟩
      · tauto
      · exact hn' (ha.grows.valid hv)
      · have := hu b o hn hv; tauto
      · exact hn' hv
    · intro b o k h
      have h₁ := (apart_bytes hap (b := b) (o := o)).1
      have h₂ := (apart_bytes hap (b := b) (o := o)).2
      rcases hA b o h with ⟨hv, h⟩ | ⟨hn, hv⟩ <;> rcases hD b o k with ⟨_, k⟩ | ⟨hn', _⟩
      · tauto
      · exact hn' (ha.grows.valid hv)
      · exact (hu b o hn hv).2 k
      · exact hn' hv
  have hq' : Q σ (merge D σ₂ σ) C D (events Y) :=
    hQ.cong hq σ fun b o hc => (hP.frame hp b o fun hb => hApart.1 b o hb hc).symm
  have he : merge B σ₁ (merge D σ₂ σ) = σ₂ := by
    funext b o
    have h₁ := hP.frame hp b o
    have h₂ := hQ.frame hq b o
    have h₃ := hApart.1 b o
    have h₄ := hQ.sub hq b o
    unfold merge
    grind
  refine ⟨_, _, _, events_append .. ▸ f hM _ _ _ _ _ _ _ _ _ hp hq' hApart, by rw [he]; exact hl₂,
    step_rd ha.grows.next hb.grows.next hA hC, step_wr ha.grows.next hb.grows.next hB hD⟩

/-- Two effects in no order. -/
def Both (P Q : Effect) : Effect := fun σ τ X W T => ∃ σ₁ σ₂ A B C D T₁ T₂, P σ σ₁ A B T₁ ∧
  Q σ σ₂ C D T₂ ∧ Apart A B C D T₁ T₂ ∧ τ = merge B σ₁ σ₂ ∧ X = join A C ∧ W = join B D ∧ T = T₁ ++ T₂

theorem Reach.both (hP : Proper P) (hQ : Proper Q)
    (ha : Reach S m P m₁ X) (hb : Reach S m₁ Q m₂ Y) (hap : apart X Y) (hu : Unseen m m₁ Y) :
    Reach S m (Both P Q) m₂ (X ++ Y) :=
  ha.pair hP hQ hb hap hu fun _ _ _ _ _ _ _ _ _ _ h₁ h₂ h₃ =>
    ⟨_, _, _, _, _, _, _, _, h₁, h₂, h₃, rfl, rfl, rfl, rfl⟩

/-! ## Loads and stores -/

variable {K : Composites} {t : Ctypes.type} {b : Block} {o : Ptrofs} {v : Val}

theorem fetch_place (h : fetch K t m (.place b o) = some (v, Y)) :
    Reach S m (fun σ σ' X W T => σ' = σ ∧ W = no ∧ T = [] ∧ Fetch S.base t σ b o .Full v X) m Y := by
  refine ⟨.refl m, fun _ _ _ _ => rfl, fun hM _ σ hσ => ?_⟩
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
    have ha' := hM.valid_access ha
    have hb : valid_block m b :=
      Mem.valid_access_valid_block _ _ _ _ (Mem.valid_access_implies _ _ _ _ _ _ ha (by constructor))
    refine ⟨σ, range b (POfs.unsigned o) (size_chunk chunk), no, ⟨rfl, rfl, rfl, ?_⟩, hσ, ?_, fun _ _ h => h.elim⟩
    · have := Fetch.value (σ := σ) chunk hmode hle ha'
      rw [bytes_congr (d := contents m b) fun i _ _ => hσ b i hb] at this
      rwa [getN_bytes]
    · rintro c i ⟨rfl, hc⟩
      exact .inl ⟨hb, .inl (Reads.span.mpr ⟨rfl, hc⟩)⟩
  · rename_i hmode
    cases h
    exact ⟨σ, no, no, ⟨rfl, rfl, rfl, .reference hmode⟩, hσ, fun _ _ h => h.elim, fun _ _ h => h.elim⟩
  · rename_i hmode
    cases h
    exact ⟨σ, no, no, ⟨rfl, rfl, rfl, .copy hmode⟩, hσ, fun _ _ h => h.elim, fun _ _ h => h.elim⟩
  · contradiction

theorem assign_place (he : S.env = K.env)
    (h : assign K t b o v m = some ((), m₁, Z)) :
    Reach S m (fun σ σ' X W T => Store S.base S.env t σ b o .Full v v σ' X W ∧ T = []) m₁ Z := by
  obtain ⟨hn, hacc⟩ := assign_keeps h
  have hg : Grows m m₁ := .of_access hn hacc
  refine ⟨hg, fun b' i hb' hn' => ((assign_local _ _ _ _ h).2.2.1 _ (Pos.le_refl _)).contents b' i hb' hn', fun hM _ σ hσ => ?_⟩
  have valid : ∀ {c}, valid_block m₁ c → valid_block m c := fun h => by unfold Mem.valid_block at *; rwa [← hn]
  have hM := hg.trans hM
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
    refine ⟨_, _, _, ⟨.value chunk v hmode hle (hM.valid_access ha), rfl⟩, ?_, ?_, ?_⟩
    · intro c i hc
      rw [store_contents hs]
      simp only [put]
      split
      · rfl
      · exact hσ c i (valid hc)
    · exact fun c i hc => .inl ⟨hc.1 ▸ hb, .inr (Writes.span.mpr ⟨hc.1.symm, hc.2⟩)⟩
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
      refine ⟨_, _, _, ⟨.copy c q hmode (by rw [he]; exact hv.1) (by rw [he]; exact hv.2.1) ?_
        (hM.range hr') (hM.range hw'), rfl⟩, ?_, ?_, ?_⟩
      · have := hv.2.2
        simp only [separate, Bool.or_eq_true, bne_iff_ne, beq_iff_eq, decide_eq_true_eq] at this
        tauto
      · intro d i hd
        rw [storebytes_contents hs, getN_bytes]
        have hsame : bytes (sizeof S.env t).toNat (POfs.unsigned q) (σ c) =
            bytes (sizeof S.env t).toNat (POfs.unsigned q) (contents m c) := by
          refine bytes_congr fun i h₁ h₂ => hσ c i ?_
          exact Mem.perm_valid_block _ _ _ _ _ (hr' i ⟨h₁, by omega⟩)
        rw [hsame]
        change _ = put (contents m) b _ (bytes _ _ (contents m c)) d i
        simp only [put]
        split
        · rfl
        · exact hσ d i (valid hd)
      · rw [hsize]
        rintro d i (⟨rfl, h₁, h₂⟩ | ⟨rfl, h₁, h₂⟩)
        · exact .inl ⟨Mem.perm_valid_block _ _ _ _ _ (hr' i ⟨h₁, h₂⟩),
            .inl (Reads.append.mpr (.inl (Reads.span.mpr ⟨rfl, h₁, h₂⟩)))⟩
        · exact .inl ⟨Mem.perm_valid_block _ _ _ _ _ (hw' i ⟨h₁, h₂⟩),
            .inr (Writes.append.mpr (.inr (Writes.span.mpr ⟨rfl, h₁, h₂⟩)))⟩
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
  rw [bytes_congr (d := contents m b) fun i _ _ => hσ b i hb]
  rw [getN_bytes] at hl
  exact Option.some.inj hl

theorem fetch_item {i : Item} {f : bitfield} (hi : spot i = some (b, o, f))
    (h : fetch K t m i = some (v, Y)) :
    Reach S m (fun σ σ' X W T => σ' = σ ∧ W = no ∧ T = [] ∧ Fetch S.base t σ b o f v X) m Y := by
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
    refine ⟨.refl m, fun _ _ _ _ => rfl, fun hM _ σ hσ => ⟨σ, _, no, ⟨rfl, rfl, rfl,
      .bits (Typed.bits (pos := pos) hg.1 hg.2) h₁ (hM.valid_access h₂) (h₃ σ hσ)⟩, hσ, ?_, fun _ _ h => h.elim⟩⟩
    rintro d i ⟨rfl, hd⟩
    exact .inl ⟨hb, .inl (Reads.span.mpr ⟨rfl, hd⟩)⟩

theorem store_item {i : Item} {f : bitfield} {w : Val} (hi : spot i = some (b, o, f)) (ht : Typed t f)
    (he : S.env = K.env) (h : store K t i v m = some (w, m₁, Z)) :
    Reach S m (fun σ σ' X W T => Store S.base S.env t σ b o f v w σ' X W ∧ T = []) m₁ Z := by
  cases i <;> cases hi
  · obtain ⟨⟨⟨⟩, m₂, Z'⟩, hm, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    exact assign_place he hm
  · rename_i sz sg pos width
    obtain ⟨hn, hacc⟩ := store_keeps h
    have hg : Grows m m₁ := .of_access hn hacc
    refine ⟨hg, fun b' i hb' hn' => ((store_local _ _ _ _ h).2.2.1 _ (Pos.le_refl _)).contents b' i hb' hn', fun hM _ σ hσ => ?_⟩
    have valid : ∀ {c}, valid_block m₁ c → valid_block m c := fun h => by unfold Mem.valid_block at *; rwa [← hn]
    have hM := hg.trans hM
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
    refine ⟨_, _, _, ⟨.bits (ht.bits hg) h₁ (hM.valid_access ha) (h₃ σ hσ), rfl⟩, ?_, ?_, ?_⟩
    · intro c i hc
      rw [store_contents hs]
      simp only [put]
      split
      · rfl
      · exact hσ c i (valid hc)
    · exact fun c i hc => .inl ⟨hc.1 ▸ hb, .inl (Reads.append.mpr (.inl (Reads.span.mpr ⟨hc.1.symm, hc.2⟩)))⟩
    · exact fun c i hc => .inl ⟨hc.1 ▸ hb, Writes.append.mpr (.inr (Writes.span.mpr ⟨hc.1.symm, hc.2⟩))⟩

/-! ## Operators in a memory with more blocks -/

section
variable {m M : Mem} (h : ∀ b o, Mem.valid_pointer m b o = true → Mem.valid_pointer M b o = true)
include h

theorem weak_grow {b : Block} {o : Int} (hw : Mem.weak_valid_pointer m b o = true) :
    Mem.weak_valid_pointer M b o = true := by
  rw [Mem.weak_valid_pointer_spec] at hw ⊢
  exact hw.imp (h _ _) (h _ _)

theorem cast_grow {v r : Val} {s t : Ctypes.type} (hs : sem_cast v s t m = some r) : sem_cast v s t M = some r := by
  cases v with
  | Vptr b o =>
    revert hs
    cases hw : Mem.weak_valid_pointer m b (POfs.unsigned o) with
    | true =>
      have hW := weak_grow h hw
      unfold sem_cast
      cases classify_cast s t <;> simp only [hw, hW] <;> exact id
    | false =>
      unfold sem_cast
      cases classify_cast s t <;> simp only [hw] <;> first | exact id | (split <;> simp)
  | _ => rw [← hs]; unfold sem_cast; cases classify_cast s t <;> rfl

theorem bool_grow {v : Val} {t : Ctypes.type} {c : Bool} (hs : bool_val v t m = some c) : bool_val v t M = some c := by
  cases v with
  | Vptr b o =>
    revert hs
    cases hw : Mem.weak_valid_pointer m b (POfs.unsigned o) with
    | true =>
      have hW := weak_grow h hw
      unfold bool_val
      cases classify_bool t <;> simp only [hw, hW] <;> exact id
    | false =>
      unfold bool_val
      cases classify_bool t <;> simp only [hw] <;> first | exact id | (split <;> simp)
  | _ => rw [← hs]; unfold bool_val; cases classify_bool t <;> rfl

theorem unary_grow {op : unary_operation} {v r : Val} {t : Ctypes.type} (hs : sem_unary_operation op v t m = some r) :
    sem_unary_operation op v t M = some r := by
  cases op with
  | Onotbool =>
    simp only [sem_unary_operation, sem_notbool, Option.map_eq_some_iff] at hs ⊢
    obtain ⟨c, hc, hr⟩ := hs
    exact ⟨c, bool_grow h hc, hr⟩
  | _ => exact hs

theorem cmp_ptr_grow {c : Comparison} {v w r : Val} (hs : cmp_ptr m c v w = some r) : cmp_ptr M c v w = some r := by
  simp only [cmp_ptr, Archi.ptr64, if_true, Option.map_eq_some_iff] at hs ⊢
  obtain ⟨b, hb, hr⟩ := hs
  exact ⟨b, Val.cmplu_bool_lessdef _ _ _ _ _ _ _ _ h (.lessdef_refl _) (.lessdef_refl _) hb, hr⟩

theorem binarith_grow {f₁ f₂ f₃ f₄} {v w r : Val} {s t : Ctypes.type}
    (hs : sem_binarith f₁ f₂ f₃ f₄ v s w t m = some r) : sem_binarith f₁ f₂ f₃ f₄ v s w t M = some r := by
  unfold sem_binarith at hs ⊢
  obtain ⟨x, hx, hs⟩ := Option.bind_eq_some_iff.mp hs
  obtain ⟨y, hy, hs⟩ := Option.bind_eq_some_iff.mp hs
  exact Option.bind_eq_some_iff.mpr ⟨x, cast_grow h hx, Option.bind_eq_some_iff.mpr ⟨y, cast_grow h hy, hs⟩⟩

theorem binary_grow {ce : composite_env} {op : binary_operation} {v w r : Val} {s t : Ctypes.type}
    (hs : sem_binary_operation ce op v s w t m = some r) : sem_binary_operation ce op v s w t M = some r := by
  cases op <;> simp only [sem_binary_operation, sem_add, sem_sub, sem_mul, sem_div, sem_mod, sem_and, sem_or, sem_xor,
    sem_cmp] at hs ⊢ <;> first
    | exact hs
    | exact binarith_grow h hs
    | (split at hs <;> first
        | exact hs
        | exact binarith_grow h hs
        | exact cmp_ptr_grow h hs
        | (split at hs <;> first | exact hs | exact cmp_ptr_grow h hs))

end

end LCC.Cfrontend.C2CProof.Objects
