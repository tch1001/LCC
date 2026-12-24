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

/-- `m` comes from `m₀` by evaluation, which keeps the old blocks and
    leaves no new one alive. -/
structure Keeps (m₀ m : Mem) : Prop where
  next : Pos.le m₀.nextblock m.nextblock
  access : ∀ b, valid_block m₀ b → PMap.get b m.mem_access = PMap.get b m₀.mem_access
  dead : Mem.Dead m₀ m

variable {m₀ m m₁ m₂ : Mem} {σ σ' : Cells}

theorem Keeps.refl (m : Mem) : Keeps m m := ⟨Pos.le_refl _, fun _ _ => rfl, .refl m⟩

theorem Keeps.perm (h : Keeps m₀ m) {b : Block} {o : Int} {k : PermKind} {p : Permission} :
    Mem.perm m b o k p ↔ Mem.perm m₀ b o k p := by
  by_cases hb : valid_block m₀ b
  · unfold Mem.perm; rw [h.access b hb]
  · exact ⟨fun hp => (h.dead.perm hb hp).elim,
      fun hp => (hb (Mem.perm_valid_block _ _ _ _ _ hp)).elim⟩

theorem Keeps.range (h : Keeps m₀ m) {b : Block} {lo hi : Int} {k : PermKind} {p : Permission} :
    Mem.range_perm m b lo hi k p ↔ Mem.range_perm m₀ b lo hi k p :=
  forall_congr' fun _ => imp_congr_right fun _ => h.perm

theorem Keeps.valid_access (h : Keeps m₀ m) {c : MemoryChunk} {b : Block} {o : Int} {p : Permission} :
    Mem.valid_access m c b o p ↔ Mem.valid_access m₀ c b o p := and_congr_left' h.range

theorem Keeps.pointer (h : Keeps m₀ m) : Mem.valid_pointer m = Mem.valid_pointer m₀ := by
  funext b o; unfold Mem.valid_pointer; exact decide_eq_decide.mpr h.perm

theorem Keeps.same (h : Keeps m₀ m) (hn : m₁.nextblock = m.nextblock)
    (ha : m₁.mem_access = m.mem_access) : Keeps m₀ m₁ :=
  ⟨by rw [hn]; exact h.next, fun b hb => by rw [ha]; exact h.access b hb,
    fun b hb => by rw [ha]; exact h.dead b hb⟩

/-- The cells of the old blocks. -/
def Like (m₀ m : Mem) (σ : Cells) : Prop := ∀ b o, valid_block m₀ b → σ b o = contents m b o

variable {S : Site} {j : Val.Meminj}

/-- What a computation from `m` to `m₁` may touch, and what it may modify. -/
def Rd (m₀ m m₁ : Mem) (Z : Log) : Foot := fun b o =>
  (valid_block m₀ b ∧ (Reads Z b o ∨ Writes Z b o)) ∨ (¬ valid_block m b ∧ valid_block m₁ b)

def Wr (m₀ m m₁ : Mem) (Z : Log) : Foot := fun b o =>
  (valid_block m₀ b ∧ Writes Z b o) ∨ (¬ valid_block m b ∧ valid_block m₁ b)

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

/-- The computation from `m` to `m₁` with the log `Z` has the effect `P`. -/
structure Reach (S : Site) (m : Mem) (P : Effect) (m₁ : Mem) (Z : Log) : Prop where
  keeps : Keeps S.base m₁
  next : Pos.le m.nextblock m₁.nextblock
  effect : ∀ σ, Like S.base m σ → ∃ σ' X W, P σ σ' X W (events Z) ∧ Like S.base m₁ σ' ∧
    (∀ b o, X b o → Rd S.base m m₁ Z b o) ∧ ∀ b o, W b o → Wr S.base m m₁ Z b o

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

theorem Reach.map (h : Reach S m P m₁ Z) (f : ∀ σ σ' X W T, P σ σ' X W T → Q σ σ' X W T) :
    Reach S m Q m₁ Z :=
  ⟨h.keeps, h.next, fun σ hσ =>
    let ⟨σ', X, W, hp, hr⟩ := h.effect σ hσ; ⟨σ', X, W, f _ _ _ _ _ hp, hr⟩⟩

theorem Reach.log (h : Reach S m P m₁ Z) (hr : ∀ b o, Reads Z b o → Reads Y b o)
    (hw : ∀ b o, Writes Z b o → Writes Y b o) (he : events Z = events Y) : Reach S m P m₁ Y := by
  refine ⟨h.keeps, h.next, fun σ hσ => ?_⟩
  obtain ⟨σ', X, W, hp, hl, hx, hw'⟩ := h.effect σ hσ
  refine ⟨σ', X, W, he ▸ hp, hl, fun b o k => ?_, fun b o k => ?_⟩
  · exact (hx b o k).imp_left fun ⟨h, k⟩ => ⟨h, k.imp (hr b o) (hw b o)⟩
  · exact (hw' b o k).imp_left fun ⟨h, k⟩ => ⟨h, hw b o k⟩

theorem Reach.settle (h : Reach S m P m₁ (X ++ Y)) : Reach S m P m₁ (settle X ++ Y) :=
  h.log (fun b o => by simp only [Reads.append, Reads.settle]; exact id)
    (fun b o => by simp only [Writes.append, Writes.settle]; exact id)
    (by simp only [events_append, events_settle])

/-- Nothing happens. -/
theorem Reach.idle (hk : Keeps S.base m) (h : ∀ σ, P σ σ no no []) : Reach S m P m [] :=
  ⟨hk, Pos.le_refl _, fun σ hσ => ⟨σ, no, no, h σ, hσ, fun _ _ h => h.elim, fun _ _ h => h.elim⟩⟩

private theorem step_rd (h₁ : Pos.le m.nextblock m₁.nextblock) (h₂ : Pos.le m₁.nextblock m₂.nextblock)
    {A C : Foot} (hA : ∀ b o, A b o → Rd S.base m m₁ X b o) (hC : ∀ b o, C b o → Rd S.base m₁ m₂ Y b o) :
    ∀ b o, join A C b o → Rd S.base m m₂ (X ++ Y) b o := by
  rintro b o (h | h)
  · rcases hA b o h with ⟨hv, h⟩ | ⟨hn, hv⟩
    · exact .inl ⟨hv, by simp only [Reads.append, Writes.append]; tauto⟩
    · exact .inr ⟨hn, Pos.lt_le_trans hv h₂⟩
  · rcases hC b o h with ⟨hv, h⟩ | ⟨hn, hv⟩
    · exact .inl ⟨hv, by simp only [Reads.append, Writes.append]; tauto⟩
    · exact .inr ⟨fun h => hn (Pos.lt_le_trans h h₁), hv⟩

private theorem step_wr (h₁ : Pos.le m.nextblock m₁.nextblock) (h₂ : Pos.le m₁.nextblock m₂.nextblock)
    {A C : Foot} (hA : ∀ b o, A b o → Wr S.base m m₁ X b o) (hC : ∀ b o, C b o → Wr S.base m₁ m₂ Y b o) :
    ∀ b o, join A C b o → Wr S.base m m₂ (X ++ Y) b o := by
  rintro b o (h | h)
  · rcases hA b o h with ⟨hv, h⟩ | ⟨hn, hv⟩
    · exact .inl ⟨hv, Writes.append.mpr (.inl h)⟩
    · exact .inr ⟨hn, Pos.lt_le_trans hv h₂⟩
  · rcases hC b o h with ⟨hv, h⟩ | ⟨hn, hv⟩
    · exact .inl ⟨hv, Writes.append.mpr (.inr h)⟩
    · exact .inr ⟨fun h => hn (Pos.lt_le_trans h h₁), hv⟩

/-- One computation after the other. -/
theorem Reach.seq (ha : Reach S m P m₁ X) (hb : Reach S m₁ Q m₂ Y)
    (f : ∀ σ σ₁ σ₂ A B C D T U, P σ σ₁ A B T → Q σ₁ σ₂ C D U → Split S B D →
      R σ σ₂ (join A C) (join B D) (T ++ U)) : Reach S m R m₂ (X ++ Y) := by
  refine ⟨hb.keeps, Pos.le_trans ha.next hb.next, fun σ hσ => ?_⟩
  obtain ⟨σ₁, A, B, hp, hl, hA, hB⟩ := ha.effect σ hσ
  obtain ⟨σ₂, C, D, hq, hl₂, hC, hD⟩ := hb.effect σ₁ hl
  refine ⟨σ₂, _, _, events_append .. ▸ f _ _ _ _ _ _ _ _ _ hp hq ?_, hl₂, step_rd ha.next hb.next hA hC,
    step_wr ha.next hb.next hB hD⟩
  intro b o h k
  rcases hB b o h with ⟨hv, _⟩ | ⟨_, hv⟩
  · exact hv
  · rcases hD b o k with ⟨hv, _⟩ | ⟨hn, _⟩
    · exact hv
    · exact (hn hv).elim

/-- Two computations without a conflict have no order. -/
theorem Reach.pair (hP : Proper P) (hQ : Proper Q) (hk : Keeps S.base m)
    (ha : Reach S m P m₁ X) (hb : Reach S m₁ Q m₂ Y) (hap : apart X Y)
    (f : ∀ σ σ₁ σ₂ A B C D T U, P σ σ₁ A B T → Q σ σ₂ C D U → Apart A B C D T U →
      R σ (merge B σ₁ σ₂) (join A C) (join B D) (T ++ U)) : Reach S m R m₂ (X ++ Y) := by
  refine ⟨hb.keeps, Pos.le_trans ha.next hb.next, fun σ hσ => ?_⟩
  obtain ⟨σ₁, A, B, hp, hl, hA, hB⟩ := ha.effect σ hσ
  obtain ⟨σ₂, C, D, hq, hl₂, hC, hD⟩ := hb.effect σ₁ hl
  have base : ∀ {b}, valid_block S.base b → valid_block m b := fun h => Pos.lt_le_trans h hk.next
  have hmm : ∀ {b}, valid_block m b → valid_block m₁ b := fun h => Pos.lt_le_trans h ha.next
  have hApart : Apart A B C D (events X) (events Y) := by
    refine ⟨?_, ?_, apart_events hap⟩
    · intro b o h k
      rcases hB b o h with ⟨hv, h⟩ | ⟨hn, hv⟩
      · rcases hC b o k with ⟨_, k⟩ | ⟨hn, _⟩
        · have := (apart_bytes hap).1 h; tauto
        · exact hn (hmm (base hv))
      · rcases hC b o k with ⟨hv', _⟩ | ⟨hn', _⟩
        · exact hn (base hv')
        · exact hn' hv
    · intro b o k h
      rcases hA b o h with ⟨hv, h⟩ | ⟨hn, hv⟩
      · rcases hD b o k with ⟨_, k⟩ | ⟨hn, _⟩
        · have h₁ := (apart_bytes hap (b := b) (o := o)).1
          have h₂ := (apart_bytes hap (b := b) (o := o)).2
          tauto
        · exact hn (hmm (base hv))
      · rcases hD b o k with ⟨hv', _⟩ | ⟨hn', _⟩
        · exact hn (base hv')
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
  refine ⟨_, _, _, events_append .. ▸ f _ _ _ _ _ _ _ _ _ hp hq' hApart, by rw [he]; exact hl₂,
    step_rd ha.next hb.next hA hC, step_wr ha.next hb.next hB hD⟩

/-- Two effects in no order. -/
def Both (P Q : Effect) : Effect := fun σ τ X W T => ∃ σ₁ σ₂ A B C D T₁ T₂, P σ σ₁ A B T₁ ∧
  Q σ σ₂ C D T₂ ∧ Apart A B C D T₁ T₂ ∧ τ = merge B σ₁ σ₂ ∧ X = join A C ∧ W = join B D ∧ T = T₁ ++ T₂

theorem Reach.both (hP : Proper P) (hQ : Proper Q) (hk : Keeps S.base m)
    (ha : Reach S m P m₁ X) (hb : Reach S m₁ Q m₂ Y) (hap : apart X Y) :
    Reach S m (Both P Q) m₂ (X ++ Y) :=
  ha.pair hP hQ hk hb hap fun _ _ _ _ _ _ _ _ _ h₁ h₂ h₃ =>
    ⟨_, _, _, _, _, _, _, _, h₁, h₂, h₃, rfl, rfl, rfl, rfl⟩

/-! ## Loads and stores -/

variable {K : Composites} {t : Ctypes.type} {b : Block} {o : Ptrofs} {v : Val}

theorem fetch_place (hk : Keeps S.base m) (h : fetch K t m (.place b o) = some (v, Y)) :
    Reach S m (fun σ σ' X W T => σ' = σ ∧ W = no ∧ T = [] ∧ Fetch S.base t σ b o .Full v X) m Y := by
  refine ⟨hk, Pos.le_refl _, fun σ hσ => ?_⟩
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
    have ha' := hk.valid_access.mp ha
    have hb : valid_block S.base b :=
      Mem.valid_access_valid_block _ _ _ _ (Mem.valid_access_implies _ _ _ _ _ _ ha' (by constructor))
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

theorem assign_place (hk : Keeps S.base m) (he : S.env = K.env)
    (h : assign K t b o v m = some ((), m₁, Z)) :
    Reach S m (fun σ σ' X W T => Store S.base S.env t σ b o .Full v v σ' X W ∧ T = []) m₁ Z := by
  obtain ⟨hn, hacc⟩ := assign_keeps h
  refine ⟨hk.same hn hacc, by rw [hn]; exact Pos.le_refl _, fun σ hσ => ?_⟩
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
    have ha := hk.valid_access.mp (Mem.store_valid_access_3 _ _ _ _ _ _ hs)
    have hb : valid_block S.base b :=
      Mem.valid_access_valid_block _ _ _ _ (Mem.valid_access_implies _ _ _ _ _ _ ha (by constructor))
    refine ⟨_, _, _, ⟨.value chunk v hmode hle ha, rfl⟩, ?_, ?_, ?_⟩
    · intro c i hc
      rw [store_contents hs]
      simp only [put]
      split
      · rfl
      · exact hσ c i hc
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
      have hr' := hk.range.mp hr
      have hpos := sizeof_pos S.env t
      have hw' : Mem.range_perm S.base b (POfs.unsigned o) (POfs.unsigned o + sizeof S.env t)
          .Cur .Writable := by
        have := hk.range.mp (Mem.storebytes_range_perm _ _ _ _ _ hs)
        rwa [getN_bytes, bytes_length, Int.toNat_of_nonneg hpos] at this
      refine ⟨_, _, _, ⟨.copy c q hmode (by rw [he]; exact hv.1) (by rw [he]; exact hv.2.1) ?_ hr' hw',
        rfl⟩, ?_, ?_, ?_⟩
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
        · exact hσ d i hd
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
theorem carrier_reach (hk : Keeps S.base m) {sz : intsize} {c : Int32} (h : carrier m b o sz = some c) :
    POfs.unsigned o + size_chunk (Cop.chunk_for_carrier sz) ≤ I64.modulus ∧
      Mem.valid_access S.base (Cop.chunk_for_carrier sz) b (POfs.unsigned o) .Readable ∧
      valid_block S.base b ∧ ∀ σ, Like S.base m σ → Carries σ b o sz c := by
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
  have ha' := hk.valid_access.mp ha
  have hb : valid_block S.base b :=
    Mem.valid_access_valid_block _ _ _ _ (Mem.valid_access_implies _ _ _ _ _ _ ha' (by constructor))
  refine ⟨hle, ha', hb, fun σ hσ => ?_⟩
  unfold Carries
  rw [bytes_congr (d := contents m b) fun i _ _ => hσ b i hb]
  rw [getN_bytes] at hl
  exact Option.some.inj hl

theorem fetch_item {i : Item} {f : bitfield} (hi : spot i = some (b, o, f)) (hk : Keeps S.base m)
    (h : fetch K t m i = some (v, Y)) :
    Reach S m (fun σ σ' X W T => σ' = σ ∧ W = no ∧ T = [] ∧ Fetch S.base t σ b o f v X) m Y := by
  cases i <;> cases hi
  · exact fetch_place hk h
  · rename_i sz sg pos width
    unfold fetch at h
    dsimp only at h
    obtain ⟨_, hg, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    have hg : t = memberType sz sg width ∧ fits sz pos width = true := by simpa [guard] using hg
    obtain ⟨h₁, h₂, hb, h₃⟩ := carrier_reach hk hc
    refine ⟨hk, Pos.le_refl _, fun σ hσ => ⟨σ, _, no, ⟨rfl, rfl, rfl,
      .bits (Typed.bits (pos := pos) hg.1 hg.2) h₁ h₂ (h₃ σ hσ)⟩, hσ, ?_, fun _ _ h => h.elim⟩⟩
    rintro d i ⟨rfl, hd⟩
    exact .inl ⟨hb, .inl (Reads.span.mpr ⟨rfl, hd⟩)⟩

theorem store_item {i : Item} {f : bitfield} {w : Val} (hi : spot i = some (b, o, f)) (ht : Typed t f)
    (hk : Keeps S.base m) (he : S.env = K.env) (h : store K t i v m = some (w, m₁, Z)) :
    Reach S m (fun σ σ' X W T => Store S.base S.env t σ b o f v w σ' X W ∧ T = []) m₁ Z := by
  cases i <;> cases hi
  · obtain ⟨⟨⟨⟩, m₂, Z'⟩, hm, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    exact assign_place hk he hm
  · rename_i sz sg pos width
    obtain ⟨hn, hacc⟩ := store_keeps h
    refine ⟨hk.same hn hacc, by rw [hn]; exact Pos.le_refl _, fun σ hσ => ?_⟩
    unfold store at h
    dsimp only at h
    split at h <;> try contradiction
    obtain ⟨_, hg, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨m', hs, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    have hg : fits sz pos width = true := by simpa [guard] using hg
    obtain ⟨h₁, _, hb, h₃⟩ := carrier_reach hk hc
    simp only [Mem.storev, if_pos h₁] at hs
    have ha := hk.valid_access.mp (Mem.store_valid_access_3 _ _ _ _ _ _ hs)
    refine ⟨_, _, _, ⟨.bits (ht.bits hg) h₁ ha (h₃ σ hσ), rfl⟩, ?_, ?_, ?_⟩
    · intro c i hc
      rw [store_contents hs]
      simp only [put]
      split
      · rfl
      · exact hσ c i hc
    · exact fun c i hc => .inl ⟨hc.1 ▸ hb, .inl (Reads.append.mpr (.inl (Reads.span.mpr ⟨hc.1.symm, hc.2⟩)))⟩
    · exact fun c i hc => .inl ⟨hc.1 ▸ hb, Writes.append.mpr (.inr (Writes.span.mpr ⟨hc.1.symm, hc.2⟩))⟩

end LCC.Cfrontend.C2CProof.Objects
