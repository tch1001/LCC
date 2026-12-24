/-
  Expressions without calls may change places. Such a computation changes
  the memory only by writes of bytes, which are the same in every memory that
  agrees on the bytes read (`Moves`). Two of them without a conflict give the
  same memory in either order (`Moves.swap`).

  ObjectLocal has the same for calls, but only up to the contents of bytes.
  Here the two memories are equal.
-/
import LCC.Cparser.ObjectLocal

namespace LCC.Mem

/-! ## Writes of bytes -/

/-- The bytes `vs` at an address. -/
def put (w : Block × Int × List Memval) (m : Mem) : Mem :=
  { m with
    mem_contents := PMap.set w.1 (setN w.2.2 w.2.1 (PMap.get w.1 m.mem_contents)) m.mem_contents
    contents_default := by
      intro b
      rw [PMap.gsspec]
      split
      · rw [setN_default]; exact m.contents_default _
      · exact m.contents_default b }

def puts (ws : List (Block × Int × List Memval)) (m : Mem) : Mem := ws.foldl (fun m w => put w m) m

theorem puts_append (ws vs : List (Block × Int × List Memval)) (m : Mem) :
    puts (ws ++ vs) m = puts vs (puts ws m) := List.foldl_append

/-- A byte is written. -/
def Hit (ws : List (Block × Int × List Memval)) (b : Block) (o : Int) : Prop :=
  ∃ w ∈ ws, w.1 = b ∧ w.2.1 ≤ o ∧ o < w.2.1 + w.2.2.length

theorem Hit.append {ws vs : List (Block × Int × List Memval)} {b : Block} {o : Int} :
    Hit (ws ++ vs) b o ↔ Hit ws b o ∨ Hit vs b o := by
  simp only [Hit, List.mem_append, or_and_right, exists_or]

theorem Hit.cons {w : Block × Int × List Memval} {ws : List (Block × Int × List Memval)} {b : Block}
    {o : Int} : Hit (w :: ws) b o ↔ (w.1 = b ∧ w.2.1 ≤ o ∧ o < w.2.1 + w.2.2.length) ∨ Hit ws b o := by
  simp only [Hit, List.mem_cons, or_and_right, exists_or, exists_eq_left]

theorem Hit.nil {b : Block} {o : Int} : ¬ Hit [] b o := by rintro ⟨_, h, _⟩; cases h

theorem set_comm {i j : Pos} (h : i ≠ j) {α : Type} (x y : α) (m : PMap.t α) :
    PMap.set i x (PMap.set j y m) = PMap.set j y (PMap.set i x m) := by
  unfold PMap.set
  congr 1
  apply PTree.extensionality
  intro k
  simp only [PTree.gsspec]
  by_cases h₁ : k = i <;> by_cases h₂ : k = j <;> simp_all

theorem set_setN (v : Memval) (p : Int) : ∀ (vs : List Memval) (o : Int) (c : ZMap.t Memval),
    (p < o ∨ o + vs.length ≤ p) → ZMap.set p v (setN vs o c) = setN vs o (ZMap.set p v c)
  | [], _, _, _ => rfl
  | u :: vs, o, c, h => by
      simp only [List.length_cons] at h
      simp only [setN]
      rw [set_setN v p vs (o + 1) _ (by omega)]
      congr 1
      exact set_comm (by intro e; have := ZIndexed.index_injective e; omega) ..

theorem setN_comm : ∀ (vs us : List Memval) (o p : Int) (c : ZMap.t Memval),
    (vs = [] ∨ us = [] ∨ o + vs.length ≤ p ∨ p + us.length ≤ o) →
      setN vs o (setN us p c) = setN us p (setN vs o c)
  | [], _, _, _, _, _ => rfl
  | v :: vs, us, o, p, c, h => by
      simp only [setN]
      rcases us with _ | ⟨u, us⟩
      · rfl
      simp only [List.length_cons, reduceCtorEq, false_or] at h
      rw [set_setN v o (u :: us) p c (by simp only [List.length_cons]; omega)]
      exact setN_comm vs (u :: us) (o + 1) p _ (.inr (.inr (by simp only [List.length_cons]; omega)))

theorem put_comm {w v : Block × Int × List Memval}
    (h : ∀ b o, Hit [w] b o → ¬ Hit [v] b o) (m : Mem) : put w (put v m) = put v (put w m) := by
  obtain ⟨b, o, vs⟩ := w
  obtain ⟨c, p, us⟩ := v
  unfold put
  apply mkmem_ext <;> try rfl
  dsimp only
  by_cases hb : b = c
  · subst hb
    rw [PMap.gss, PMap.gss, PMap.set2, PMap.set2]
    congr 1
    refine setN_comm vs us o p _ ?_
    by_cases h₁ : vs = []
    · exact .inl h₁
    by_cases h₂ : us = []
    · exact .inr (.inl h₂)
    have h₁ : 0 < vs.length := List.length_pos_iff.mpr h₁
    have h₂ : 0 < us.length := List.length_pos_iff.mpr h₂
    refine .inr (.inr ?_)
    simp only [Hit.cons, Hit.nil, or_false] at h
    by_cases hp : o ≤ p
    · refine .inl (Int.not_lt.mp fun k => h b p ⟨rfl, hp, k⟩ ⟨rfl, ?_, ?_⟩) <;> omega
    · refine .inr (Int.not_lt.mp fun k => h b o ⟨rfl, ?_, ?_⟩ ⟨rfl, ?_, k⟩) <;> omega
  · rw [PMap.gso _ _ _ _ hb, PMap.gso _ _ _ _ (Ne.symm hb)]
    exact set_comm hb ..

theorem put_puts {w : Block × Int × List Memval} : ∀ {vs : List (Block × Int × List Memval)},
    (∀ b o, Hit [w] b o → ¬ Hit vs b o) → ∀ m, put w (puts vs m) = puts vs (put w m)
  | [], _, _ => rfl
  | v :: vs, h, m => by
      simp only [puts, List.foldl_cons]
      have ih := put_puts (w := w) (vs := vs) (fun b o k l => h b o k (Hit.cons.mpr (.inr l)))
      simp only [puts] at ih
      rw [ih, put_comm (fun b o k l => h b o k (Hit.cons.mpr (.inl ?_)))]
      simpa [Hit.cons, Hit.nil] using l

/-- Writes of different bytes change places. -/
theorem puts_comm : ∀ {ws vs : List (Block × Int × List Memval)},
    (∀ b o, Hit ws b o → ¬ Hit vs b o) → ∀ m, puts ws (puts vs m) = puts vs (puts ws m)
  | [], _, _, _ => rfl
  | w :: ws, vs, h, m => by
      have h₁ := put_puts (w := w) (vs := vs) fun b o k => h b o (Hit.cons.mpr (.inl (by
        simpa [Hit.cons, Hit.nil] using k)))
      have h₂ := puts_comm (ws := ws) (vs := vs) fun b o k => h b o (Hit.cons.mpr (.inr k))
      simp only [puts, List.foldl_cons] at h₁ h₂ ⊢
      rw [h₁, h₂]

theorem put_put (w : Block × Int × List Memval) (m : Mem) : Put w.1 w.2.1 w.2.2 m (put w m) :=
  ⟨rfl, rfl, rfl⟩

theorem Put.eq {b : Block} {o : Int} {vs : List Memval} {m m' : Mem} (h : Put b o vs m m') :
    m' = put (b, o, vs) m := by
  cases m'; exact mkmem_ext h.contents h.access h.next

theorem puts_next : ∀ (ws : List (Block × Int × List Memval)) (m : Mem),
    (puts ws m).nextblock = m.nextblock
  | [], _ => rfl
  | w :: ws, m => puts_next ws (put w m)

theorem puts_access : ∀ (ws : List (Block × Int × List Memval)) (m : Mem),
    (puts ws m).mem_access = m.mem_access
  | [], _ => rfl
  | w :: ws, m => puts_access ws (put w m)

/-- Two memories with the same blocks and permissions, and the same contents in `F`. -/
structure Matches (F : Block → Int → Prop) (m m' : Mem) : Prop where
  next : m'.nextblock = m.nextblock
  access : ∀ b, PMap.get b m'.mem_access = PMap.get b m.mem_access
  contents : ∀ b o, perm m b o .Max .Nonempty → F b o →
    ZMap.get o (PMap.get b m'.mem_contents) = ZMap.get o (PMap.get b m.mem_contents)

namespace Matches
variable {F G : Block → Int → Prop} {m m' m₁ : Mem}

theorem agree (h : Matches F m m') : Agree F m m' :=
  ⟨h.next, fun b o _ => by rw [h.access], fun b _ => h.access b, h.contents⟩

theorem mono (h : Matches F m m') (hs : ∀ b o, valid_block m b → G b o → F b o) : Matches G m m' :=
  ⟨h.next, h.access, fun b o hv hg => h.contents b o hv (hs b o (perm_valid_block _ _ _ _ _ hv) hg)⟩

theorem perm_iff (h : Matches F m m') (b : Block) (o : Int) (k : PermKind) (p : Permission) :
    perm m' b o k p ↔ perm m b o k p := by unfold perm; rw [h.access]

theorem symm (h : Matches F m m') : Matches F m' m :=
  ⟨h.next.symm, fun b => (h.access b).symm, fun b o hv hf => (h.contents b o ((h.perm_iff ..).mp hv) hf).symm⟩

theorem pointer (h : Matches F m m') : valid_pointer m' = valid_pointer m := by
  funext b o; exact decide_eq_decide.mpr (h.perm_iff ..)

theorem store (hs : Matches F m m') {c : MemoryChunk} {b : Block} {o : Int} {v : Val}
    (h : Mem.store c m b o v = some m₁) : ∃ m₁', Mem.store c m' b o v = some m₁' := by
  unfold Mem.store at h
  split at h
  · rename_i ha
    exact ⟨_, if_pos ⟨fun i hi => (hs.perm_iff ..).mpr (ha.1 i hi), ha.2⟩⟩
  · contradiction

theorem storebytes (hs : Matches F m m') {b : Block} {o : Int} {vs : List Memval}
    (h : Mem.storebytes m b o vs = some m₁) : ∃ m₁', Mem.storebytes m' b o vs = some m₁' := by
  unfold Mem.storebytes at h
  split at h
  · rename_i ha
    exact ⟨_, if_pos (fun i hi => (hs.perm_iff ..).mpr (ha i hi))⟩
  · contradiction

/-- Equal writes give equal bytes. -/
theorem put (w : Block × Int × List Memval) (h : Matches F m m') :
    Matches (fun b o => F b o ∨ Hit [w] b o) (Mem.put w m) (Mem.put w m') where
  next := h.next
  access := h.access
  contents c i hc hw := by
    have hc : perm m c i .Max .Nonempty := hc
    rw [(put_put w m).get, (put_put w m').get]
    split
    · rename_i he; subst he
      by_cases hr : w.2.1 ≤ i ∧ i < w.2.1 + w.2.2.length
      · exact Put.inside hr.1 hr.2
      · have ho : i < w.2.1 ∨ i ≥ w.2.1 + w.2.2.length := by omega
        rw [setN_outside w.2.2 _ w.2.1 i ho, setN_outside w.2.2 _ w.2.1 i ho]
        exact h.contents _ i hc (hw.resolve_right fun k => hr (by simpa [Hit.cons, Hit.nil] using k))
    · rename_i hne
      exact h.contents c i hc (hw.resolve_right fun k => hne (by
        have := (Hit.cons.mp k).resolve_right Hit.nil; exact this.1.symm))

theorem puts : ∀ (ws : List (Block × Int × List Memval)) {F : Block → Int → Prop} {m m' : Mem},
    Matches F m m' → Matches (fun b o => F b o ∨ Hit ws b o) (Mem.puts ws m) (Mem.puts ws m')
  | [], _, _, _, h => h.mono fun _ _ _ k => k.elim id fun k => absurd k Hit.nil
  | w :: ws, F, m, m', h => by
      refine (puts ws (h.put w)).mono fun b o _ k => ?_
      rcases k with k | k
      · exact .inl (.inl k)
      · exact (Hit.cons.mp k).elim (fun k => .inl (.inr (Hit.cons.mpr (.inl k)))) .inr

end Matches

/-- Other bytes stay. -/
theorem puts_matches : ∀ (ws : List (Block × Int × List Memval)) (m : Mem),
    Matches (fun b o => ¬ Hit ws b o) m (puts ws m)
  | [], m => ⟨rfl, fun _ => rfl, fun _ _ _ _ => rfl⟩
  | w :: ws, m => by
      have h₂ := puts_matches ws (put w m)
      have h₁ := (put_put w m).frame (n := m.nextblock)
        (W := fun b o => Hit [w] b o) fun i h₁ h₂ => ⟨w, .head _, rfl, h₁, h₂⟩
      refine ⟨h₂.next, h₂.access, fun b o hv hn => ?_⟩
      refine (h₂.contents b o hv fun h => hn (Hit.cons.mpr (.inr h))).trans ?_
      exact h₁.contents b o (perm_valid_block _ _ _ _ _ hv) fun h => hn (Hit.cons.mpr (.inl (by simpa [Hit.cons, Hit.nil] using h)))

end LCC.Mem

namespace LCC.Cparser.CSemantics.Objects
open Mem (Matches puts Hit valid_pointer valid_block)

theorem events_append (X Y : Log) : events (X ++ Y) = events X ++ events Y := List.filterMap_append

theorem events_settle (X : Log) : events (settle X) = events X := by
  simp only [Objects.settle, Objects.events, List.filterMap_map]
  congr 1; funext a
  cases a with
  | event => rfl
  | bytes k => cases k <;> rfl

/-! ## Computations that only write bytes -/

variable {α β : Type} {X Y : Log}

/-- As `After`, with the bytes that the computation writes. -/
def MovesAfter {α : Type} (X : Log) (c : Mem → Option (Out α)) : Prop :=
  ∀ m a m₁ L, c m = some (a, m₁, L) →
    (∀ b o, Reads X b o → Reads L b o) ∧ (∀ b o, Writes X b o → Writes L b o) ∧
    events L = events X ∧ (plain X = true → plain L = true) ∧
    ∃ ws, m₁ = puts ws m ∧ (∀ b o, Writes L b o ↔ Writes X b o ∨ Hit ws b o) ∧
    ∀ F m', Matches F m m' → (∀ b o, Reads L b o → F b o) → (∀ b o, Writes X b o → F b o) →
      c m' = some (a, puts ws m', L)

/-- A computation of its own. -/
abbrev Moves {α : Type} (c : Mem → Option (Out α)) : Prop := MovesAfter [] c

theorem MovesAfter.none : MovesAfter X (fun _ => (Option.none : Option (Out α))) := fun _ _ _ _ h => nomatch h

theorem MovesAfter.done {a : α} {L : Log} (hr : ∀ b o, Reads X b o → Reads L b o)
    (hw : ∀ b o, Writes L b o ↔ Writes X b o) (he : events L = events X)
    (hp : plain X = true → plain L = true) :
    MovesAfter X (fun m => some (a, m, L)) := by
  intro m a' m₁ L' h
  cases h
  exact ⟨hr, fun b o => (hw b o).mpr, he, hp, [], rfl,
    fun b o => (hw b o).trans ⟨.inl, fun h => h.elim id fun h => absurd h Hit.nil⟩, fun F m' _ _ _ => rfl⟩

theorem MovesAfter.bind {c : Mem → Option (Out α)} (hc : Moves c) {k : Out α → Option (Out β)}
    (hk : ∀ a Y, MovesAfter (X ++ Y) (fun m => k (a, m, Y))) : MovesAfter X (fun m => (c m).bind k) := by
  intro m b m₂ L h
  obtain ⟨⟨a, m₁, Y⟩, h₁, h₂⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨-, -, e₁, p₁, ws, rfl, w₁, s₁⟩ := hc m a m₁ Y h₁
  obtain ⟨r₂, k₂, e₂, p₂, vs, rfl, w₂, s₂⟩ := hk a Y _ b m₂ L h₂
  have hX : ∀ b o, Writes X b o → Writes L b o := fun b o h => k₂ b o (Writes.append.mpr (.inl h))
  refine ⟨fun b o h => r₂ b o (Reads.append.mpr (.inl h)), hX, ?_,
    fun h => p₂ (by rw [plain_append, h, p₁ rfl]; rfl), ws ++ vs, (Mem.puts_append ..).symm,
    fun b o => ?_, fun F m' hs hr hw => ?_⟩
  · rw [e₂, events_append, e₁]; simp [events]
  · rw [w₂, Writes.append, w₁, Hit.append]
    simp only [Writes.nil, false_or, or_assoc]
  · have h₁' := s₁ F m' hs (fun b o h => hr b o (r₂ b o (Reads.append.mpr (.inr h))))
      (fun b o h => absurd h Writes.nil)
    refine Option.bind_eq_some_iff.mpr ⟨_, h₁', ?_⟩
    rw [Mem.puts_append]
    refine s₂ _ _ (hs.puts ws) (fun b o h => .inl (hr b o h)) fun b o h => ?_
    exact (Writes.append.mp h).elim (fun h => .inl (hw b o h)) fun h =>
      .inr (((w₁ b o).mp h).elim (fun h => absurd h Writes.nil) id)

theorem MovesAfter.step {f : Mem → Option α} (hf : ∀ m m', valid_pointer m' = valid_pointer m → f m' = f m)
    {k : α → Mem → Option (Out β)} (hk : ∀ a, MovesAfter X (k a)) :
    MovesAfter X (fun m => (f m).bind fun a => k a m) := by
  intro m b m₁ L h
  obtain ⟨a, h₁, h₂⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨r, w, he, hp, ws, hm, hw, s⟩ := hk a m b m₁ L h₂
  exact ⟨r, w, he, hp, ws, hm, hw, fun F m' hs hr hw =>
    Option.bind_eq_some_iff.mpr ⟨a, (hf m m' hs.pointer).trans h₁, s F m' hs hr hw⟩⟩

theorem MovesAfter.fixed {r : Option α} {k : α → Mem → Option (Out β)}
    (hk : ∀ a, r = some a → MovesAfter X (k a)) : MovesAfter X (fun m => r.bind fun a => k a m) := by
  cases r with
  | none => exact .none
  | some a => exact hk a rfl

theorem MovesAfter.mono {c : Mem → Option (Out α)} (h : MovesAfter X c)
    (hr : ∀ b o, Reads Y b o → Reads X b o) (hw : ∀ b o, Writes Y b o ↔ Writes X b o)
    (he : events X = events Y) (hp : plain Y = true → plain X = true) : MovesAfter Y c := by
  intro m a m₁ L e
  obtain ⟨r, w, he', hp', ws, hm, hws, s⟩ := h m a m₁ L e
  exact ⟨fun b o h => r b o (hr b o h), fun b o h => w b o ((hw b o).mp h), he'.trans he, fun h => hp' (hp h), ws, hm,
    fun b o => (hws b o).trans (or_congr (hw b o).symm .rfl), fun F m' hs hL hY =>
      s F m' hs hL fun b o h => hY b o ((hw b o).mpr h)⟩

/-! ## Loads and stores -/

variable {K : Composites}

theorem MovesAfter.fetch {t : Ctypes.type} {i : Item} {k : Val × Log → Mem → Option (Out β)}
    (hk : ∀ v Y, events Y = [] → MovesAfter (X ++ Y) (k (v, Y))) :
    MovesAfter X (fun m => (fetch K t m i).bind fun r => k r m) := by
  intro m b m₁ L h
  obtain ⟨⟨v, Y⟩, h₁, h₂⟩ := Option.bind_eq_some_iff.mp h
  have hY : (∀ b o, ¬ Writes Y b o) ∧ events Y = [] ∧ plain Y = true := by
    refine ⟨fun b o => ?_, ?_, ?_⟩ <;>
    · unfold Objects.fetch at h₁
      split at h₁
      · cases h₁; first | exact Writes.nil | rfl
      · obtain ⟨_, _, h₁⟩ := Option.bind_eq_some_iff.mp h₁
        obtain ⟨_, _, h₁⟩ := Option.bind_eq_some_iff.mp h₁
        cases h₁; first | exact Writes.of_read | rfl
      · split at h₁
        · obtain ⟨_, _, h₁⟩ := Option.bind_eq_some_iff.mp h₁
          obtain ⟨_, _, h₁⟩ := Option.bind_eq_some_iff.mp h₁
          obtain ⟨_, _, h₁⟩ := Option.bind_eq_some_iff.mp h₁
          cases h₁; first | exact Writes.of_read | rfl
        · cases h₁; first | exact Writes.nil | rfl
        · cases h₁; first | exact Writes.of_read | rfl
        · contradiction
  obtain ⟨hYw, hYe, hYp⟩ := hY
  obtain ⟨r, w, he, hp, ws, hm, hws, s⟩ := hk v Y hYe m b m₁ L h₂
  have hY : ∀ b o, ¬ Writes Y b o ∧ (Reads Y b o → Reads L b o) := fun b o =>
    ⟨hYw b o, fun h => r b o (Reads.append.mpr (.inr h))⟩
  refine ⟨fun b o h => r b o (Reads.append.mpr (.inl h)), fun b o h =>
    w b o (Writes.append.mpr (.inl h)), by rw [he, events_append, hYe, List.append_nil],
    fun h => hp (by rw [plain_append, h, hYp]; rfl), ws, hm,
    fun b o => ?_, fun F m' hs hr hw => ?_⟩
  · rw [hws, Writes.append]; simp only [(hY b o).1, or_false]
  have h₃ := s F m' hs hr fun b o h => (Writes.append.mp h).elim (hw b o) fun h =>
    absurd h (hY b o).1
  refine Option.bind_eq_some_iff.mpr ⟨_, ?_, h₃⟩
  rw [← h₁]
  unfold Objects.fetch at h₁ ⊢
  split at h₁
  · rfl
  · obtain ⟨_, hv, h₁⟩ := Option.bind_eq_some_iff.mp h₁
    obtain ⟨x, hx, h₁⟩ := Option.bind_eq_some_iff.mp h₁
    cases h₁
    rw [carrier_same hs.agree fun i h₁ h₂ => hr _ i ((hY _ i).2 (Reads.span.mpr ⟨rfl, h₁, h₂⟩))]
  · split at h₁
    · obtain ⟨_, hv, h₁⟩ := Option.bind_eq_some_iff.mp h₁
      obtain ⟨x, hx, h₁⟩ := Option.bind_eq_some_iff.mp h₁
      obtain ⟨_, _, h₁⟩ := Option.bind_eq_some_iff.mp h₁
      cases h₁
      rw [hs.agree.loadv fun i h₁ h₂ => hr _ i ((hY _ i).2 (Reads.span.mpr ⟨rfl, h₁, h₂⟩))]
    · rfl
    · rfl
    · contradiction

theorem load_moves {t : Ctypes.type} {r : Mem → Option (Out Item)} (h : Moves r) :
    Moves (fun m => load K t (r m)) :=
  MovesAfter.bind h fun _ _ => MovesAfter.fetch fun _ _ _ =>
    .done (by simp [Reads.append]) (by simp [Writes.append]) (by simp [events_append]) (by simp)

theorem rvalue_moves {t : Ctypes.type} {r : Mem → Option (Out Item)} (h : Moves r) :
    Moves (fun m => rvalue K t (r m)) := by
  refine MovesAfter.bind (load_moves h) fun _ _ => ?_
  simp only [use_bind]
  exact MovesAfter.fixed fun Z hZ => .done (fun _ _ h => Reads.append.mpr (.inl h))
    (fun _ _ => by simp [Writes.append, Writes.of_look hZ]) (by simp [events_append, events_look hZ])
    (by simp [plain_append, plain_look hZ])

theorem hit_one {b c : Block} {o i : Int} {vs : List Memval} {n : Int} (h : (vs.length : Int) = n) :
    Hit [(b, o, vs)] c i ↔ b = c ∧ o ≤ i ∧ i < o + n := by
  subst h; simp [Mem.Hit]

theorem assign_moves {t : Ctypes.type} {b : Block} {o : Ptrofs} {v : Val} :
    Moves (assign K t b o v) := by
  intro m a m₁ L h
  refine ⟨fun c i h => absurd h Reads.nil, fun c i h => absurd h Writes.nil, ?_⟩
  unfold assign at h ⊢
  split at h
  · rename_i chunk _
    obtain ⟨_, hv, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, hm, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    unfold Mem.storev at hm
    dsimp only at hm
    split at hm
    · rename_i hlt
      have hl : ((encode_val chunk v).length : Int) = size_chunk chunk := by
        rw [encode_val_length, size_chunk_conv]
      refine ⟨rfl, fun _ => rfl, [(b, POfs.unsigned o, encode_val chunk v)], (Mem.store_put hm).eq, fun c i => ?_,
        fun F m' hs _ _ => ?_⟩
      · rw [Writes.span, hit_one hl]; simp only [Writes.nil, false_or]
      · obtain ⟨m₁', hm'⟩ := hs.store hm
        rw [hv]
        simp only [Mem.storev, if_pos hlt, hm', (Mem.store_put hm').eq]
        rfl
    · contradiction
  · split at h
    · rename_i c q
      obtain ⟨_, hv, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨vs, hb, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_, hm, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      have hl := Mem.loadbytes_length _ _ _ _ _ hb
      refine ⟨rfl, fun _ => rfl, [(b, POfs.unsigned o, vs)], (Mem.storebytes_put hm).eq, fun d i => ?_,
        fun F m' hs hr _ => ?_⟩
      · rw [Writes.append, Writes.span, Mem.Hit.cons]
        simp only [Writes.nil, Writes.of_read, Mem.Hit.nil, false_or, or_false]
        constructor <;> (rintro ⟨rfl, h₁, h₂⟩; exact ⟨rfl, h₁, by omega⟩)
      · obtain ⟨m₁', hm'⟩ := hs.storebytes hm
        have hb' : Mem.loadbytes m' c (POfs.unsigned q) (K.size t) = some vs := by
          rw [hs.agree.loadbytes fun i h₁ h₂ => hr _ i (Reads.append.mpr (.inl (Reads.span.mpr ⟨rfl, h₁, h₂⟩)))]
          exact hb
        dsimp only
        rw [hv, hb']
        simp only [Option.bind_eq_bind, Option.bind_some, hm', (Mem.storebytes_put hm').eq]
        rfl
    · contradiction
  · contradiction

/-- The log of a finished computation, up to its order and settled effects. -/
macro "logs_moves" : tactic => `(tactic| exact .done
  (by intro b o; first | exact id | (simp only [Reads.append, Reads.settle, List.nil_append]; grind))
  (by intro b o; constructor <;> first | exact id | (simp only [Writes.append, Writes.settle, List.nil_append]; grind))
  (by simp only [events_append, events_settle, List.nil_append, List.append_assoc])
  (by first | exact id | (simp only [plain_append, plain_settle, plain_nil, List.nil_append, Bool.and_eq_true]; grind)))

theorem store_moves {t : Ctypes.type} {i : Item} {v : Val} : Moves (store K t i v) := by
  cases i with
  | value => exact .none
  | place b o => exact MovesAfter.bind assign_moves fun _ _ => by logs_moves
  | bits b o sz sg pos width =>
    cases v with
    | Vint x =>
      intro m a m₁ L h
      refine ⟨fun c i h => absurd h Reads.nil, fun c i h => absurd h Writes.nil, ?_⟩
      obtain ⟨_, hf, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨n, hn, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_, hm, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      have hle : POfs.unsigned o + size_chunk (Cop.chunk_for_carrier sz) ≤ I64.modulus := by
        unfold Mem.storev at hm
        dsimp only at hm
        split at hm
        · assumption
        · contradiction
      have hm := Mem.storev_store _ _ _ _ _ _ hm
      generalize hc : Val.Vint (insertBits (Cop.first_bit sz pos width) width n x) = c at hm
      have hl : ((encode_val (Cop.chunk_for_carrier sz) c).length : Int) =
          size_chunk (Cop.chunk_for_carrier sz) := by
        rw [encode_val_length, size_chunk_conv]
      refine ⟨rfl, fun _ => rfl, [(b, POfs.unsigned o, encode_val (Cop.chunk_for_carrier sz) c)],
        (Mem.store_put hm).eq, fun d i => ?_, fun F m' hs hr _ => ?_⟩
      · rw [Writes.append, carrierSpan, carrierSpan, Writes.span, hit_one hl]
        simp only [Writes.nil, Writes.of_read, false_or]
      · obtain ⟨m₁', hm'⟩ := hs.store hm
        refine Option.bind_eq_some_iff.mpr ⟨_, hf, Option.bind_eq_some_iff.mpr ⟨n, ?_,
          Option.bind_eq_some_iff.mpr ⟨m₁', ?_, by rw [(Mem.store_put hm').eq]; rfl⟩⟩⟩
        · rw [carrier_same hs.agree fun i h₁ h₂ =>
            hr _ i (Reads.append.mpr (.inl (Reads.span.mpr ⟨rfl, h₁, h₂⟩)))]
          exact hn
        · simp only [hc, Mem.storev, if_pos hle, hm']
    | _ => exact .none

/-! ## Operators -/

theorem evalUnary_moves {op : C.unary_operator} {t : Ctypes.type} {r : Mem → Option (Out Item)}
    (h : Moves r) : Moves (fun m => evalUnary K op t (r m)) := by
  unfold evalUnary
  split
  · exact MovesAfter.bind (load_moves h) fun _ _ => MovesAfter.fixed fun _ _ => by logs_moves
  · refine MovesAfter.bind h fun i _ => ?_
    cases i with
    | place => logs_moves
    | _ => exact .none
  · exact MovesAfter.bind h fun i _ => MovesAfter.fixed fun _ _ => MovesAfter.fixed fun _ _ => by logs_moves
  · refine MovesAfter.bind (load_moves h) fun v _ => ?_
    cases v with
    | Vptr b o =>
      dsimp only
      split
      · exact MovesAfter.fixed fun _ _ => by logs_moves
      · exact .none
    | _ => exact .none
  · split
    · exact MovesAfter.bind (rvalue_moves h) fun _ _ => MovesAfter.step (fun _ _ => (unary_same · ..)) fun _ => by logs_moves
    · exact MovesAfter.bind (load_moves h) fun _ _ => by logs_moves
    · refine MovesAfter.bind h fun i _ => ?_
      refine MovesAfter.fetch fun _ _ _ => MovesAfter.step (fun _ _ => (stepped_same · ..)) fun _ => ?_
      exact MovesAfter.bind store_moves fun _ _ => MovesAfter.fixed fun _ _ => by logs_moves
    · exact .none

theorem evalSecond_moves {t : Ctypes.type} {r : Mem → Option (Out Item)} (h : Moves r) :
    MovesAfter X (fun m => evalSecond K t X (r m)) := by
  unfold evalSecond
  exact MovesAfter.bind (rvalue_moves h) fun _ _ => MovesAfter.step (fun _ _ => (bool_same · ..)) fun _ => by logs_moves

theorem evalBinary_moves {op : C.binary_operator} {s t : Ctypes.type} {u : Option Ctypes.type}
    {l r : Mem → Option (Out Item)} (h : Moves l) (k : Moves r) :
    Moves (fun m => evalBinary K op s t u (l m) r) := by
  unfold evalBinary
  split
  · refine MovesAfter.bind (load_moves h) fun _ _ => MovesAfter.bind (rvalue_moves k) fun _ _ => ?_
    refine MovesAfter.fixed fun _ _ => MovesAfter.step (fun _ _ => (binary_same · ..)) fun _ => ?_
    exact MovesAfter.fixed fun _ _ => by logs_moves
  · split
    · refine MovesAfter.bind (rvalue_moves h) fun _ _ => MovesAfter.bind (rvalue_moves k) fun _ _ => ?_
      exact MovesAfter.fixed fun _ _ => MovesAfter.step (fun _ _ => (binary_same · ..)) fun _ => by logs_moves
    · refine MovesAfter.bind (load_moves h) fun _ _ => MovesAfter.bind (load_moves k) fun _ _ => ?_
      logs_moves
    · refine MovesAfter.bind (rvalue_moves h) fun _ _ => MovesAfter.step (fun _ _ => (bool_same · ..)) fun b => ?_
      cases b
      · logs_moves
      · exact evalSecond_moves k
    · refine MovesAfter.bind (rvalue_moves h) fun _ _ => MovesAfter.step (fun _ _ => (bool_same · ..)) fun b => ?_
      cases b
      · exact evalSecond_moves k
      · logs_moves
    · refine MovesAfter.bind h fun i _ => ?_
      refine MovesAfter.bind (rvalue_moves k) fun _ _ => MovesAfter.fixed fun _ _ => ?_
      refine MovesAfter.step (fun _ _ => (cast_same · ..)) fun _ => ?_
      exact MovesAfter.bind store_moves fun _ _ => MovesAfter.fixed fun _ _ => by logs_moves
    · refine MovesAfter.bind h fun i _ => ?_
      refine MovesAfter.bind (rvalue_moves k) fun _ Y => MovesAfter.fetch fun _ R hR => MovesAfter.fixed fun _ _ => ?_
      refine MovesAfter.step (fun _ _ => (binary_same · ..)) fun _ => MovesAfter.fixed fun _ _ => ?_
      refine MovesAfter.step (fun _ _ => (cast_same · ..)) fun _ => ?_
      exact MovesAfter.bind store_moves fun _ _ => MovesAfter.fixed fun _ _ => by
        exact .done
          (by intro b o; simp only [Reads.append, List.nil_append]; grind)
          (by intro b o; simp only [Writes.append, List.nil_append]; grind)
          (by simp only [events_append, List.nil_append, List.append_assoc, hR])
          (by simp only [plain_append, List.nil_append, Bool.and_eq_true]; grind)
    · exact .none

theorem operand_moves {s t : Ctypes.type} {r : Mem → Option (Out Item)} (h : Moves r) :
    Moves (fun m => operand K s t (r m)) := by
  unfold operand
  split
  · exact rvalue_moves h
  · exact load_moves h

theorem converted_moves {s t : Ctypes.type} {r : Mem → Option (Out Item)} (h : Moves r) :
    Moves (fun m => converted K s t (r m)) := by
  unfold converted
  exact MovesAfter.bind (operand_moves h) fun _ _ => MovesAfter.step (fun _ _ => (cast_same · ..)) fun _ => by logs_moves

theorem evalConditional_moves {q s t u : Ctypes.type} {c a b : Mem → Option (Out Item)}
    (h : Moves c) (ha : Moves a) (hb : Moves b) :
    Moves (fun m => evalConditional K q s t u (c m) a b) := by
  unfold evalConditional
  refine MovesAfter.bind (rvalue_moves h) fun _ _ => MovesAfter.step (fun _ _ => (bool_same · ..)) fun b => ?_
  cases b
  · exact MovesAfter.bind (converted_moves hb) fun _ _ => by logs_moves
  · exact MovesAfter.bind (converted_moves ha) fun _ _ => by logs_moves

/-! ## Expressions without calls -/

/-- Neither calls nor new objects. -/
def still : C.exp → Bool
  | .mk (.EUnop _ e) _ | .mk (.ECast _ e) _ => still e
  | .mk (.EBinop _ a b _) _ => still a && still b
  | .mk (.EConditional c a b) _ => still c && still a && still b
  | .mk (.ECall ..) _ | .mk (.ECompound ..) _ => false
  | _ => true

variable {Γ : Ctx}

theorem eval_moves : ∀ e, still e → Moves (eval Γ · e)
  | .mk d ty, hs => by
      cases d with
      | EConst c =>
        cases c <;> simp only [eval] <;> first
          | exact .done (fun _ _ => id) (fun _ _ => .rfl) rfl id
          | exact MovesAfter.fixed fun _ _ => by logs_moves
      | ESizeof t => simp only [eval]; exact MovesAfter.fixed fun _ _ => by logs_moves
      | EAlignof t => simp only [eval]; exact MovesAfter.fixed fun _ _ => by logs_moves
      | EVar id => simp only [eval]; exact MovesAfter.fixed fun _ _ => by logs_moves
      | EUnop op e =>
        simp only [eval]
        exact MovesAfter.fixed fun _ _ => evalUnary_moves (eval_moves e (by simpa only [still] using hs))
      | EBinop op a b u =>
        simp only [still, Bool.and_eq_true] at hs
        simp only [eval]
        exact MovesAfter.fixed fun _ _ => MovesAfter.fixed fun _ _ =>
          evalBinary_moves (eval_moves a hs.1) (eval_moves b hs.2)
      | EConditional c a b =>
        simp only [still, Bool.and_eq_true] at hs
        simp only [eval]
        exact MovesAfter.fixed fun _ _ => MovesAfter.fixed fun _ _ => MovesAfter.fixed fun _ _ =>
          MovesAfter.fixed fun _ _ =>
          evalConditional_moves (eval_moves c hs.1.1) (eval_moves a hs.1.2) (eval_moves b hs.2)
      | ECast t e =>
        simp only [eval]
        exact MovesAfter.fixed fun _ _ => MovesAfter.fixed fun _ _ =>
          MovesAfter.bind (converted_moves (eval_moves e (by simpa only [still] using hs)))
            fun _ _ => by dsimp only; logs_moves
      | ECompound => simp only [still] at hs; contradiction
      | ECall f args => simp only [still] at hs; contradiction

theorem value_moves {e : C.exp} (h : still e) : Moves (value Γ · e) :=
  MovesAfter.fixed fun _ _ => load_moves (eval_moves e h)

theorem after_moves {c : Mem → Option (Out α)} (h : Moves c) (X : Log) :
    MovesAfter X (fun m => after X (c m)) := by
  unfold after
  exact MovesAfter.bind h fun _ _ => by logs_moves

/-! ## Change of places -/

/-- Two computations without a conflict give the same in the other order. -/
theorem Moves.swap {c : Mem → Option (Out α)} {d : Mem → Option (Out β)} (hc : Moves c) (hd : Moves d)
    {m m₁ m₂ : Mem} {a : α} {b : β} (h₁ : c m = some (a, m₁, X)) (h₂ : d m₁ = some (b, m₂, Y))
    (ha : apart X Y) : ∃ m₃, d m = some (b, m₃, Y) ∧ c m₃ = some (a, m₂, X) := by
  obtain ⟨-, -, -, p₁, ws, rfl, w₁, s₁⟩ := hc _ _ _ _ h₁
  obtain ⟨-, -, -, -, vs, rfl, w₂, s₂⟩ := hd _ _ _ _ h₂
  simp only [Writes.nil, false_or] at w₁ w₂
  have key := fun b o => apart_bytes ha (b := b) (o := o)
  refine ⟨puts vs m, s₂ _ m (Mem.puts_matches ws m).symm (fun b o h k => ?_) (fun _ _ h => absurd h Writes.nil), ?_⟩
  · exact ((key b o).1 ((w₁ b o).mpr k)).1 h
  · rw [s₁ _ (puts vs m) (Mem.puts_matches vs m) (fun b o h k => ?_) (fun _ _ h => absurd h Writes.nil),
      Mem.puts_comm fun b o h k => ?_]
    · exact ((key b o).1 ((w₁ b o).mpr h)).2 (.inl (p₁ rfl)) ((w₂ b o).mpr k)
    · exact (key b o).2 h ((w₂ b o).mpr k)

end LCC.Cparser.CSemantics.Objects
