/-
  The extents of the objects of a unit in the memory where main starts.
  Each definition and each string literal has a block of its own, whose
  bytes from 0 to its size have the rights of the definition. There are no
  rights outside. The initializers do not change this.
-/
import LCC.Cparser.ObjectStart
import LCC.Cparser.ObjectLocalRun
import Mathlib.Data.List.Zip

namespace LCC.Cfrontend.C2CProof.Objects
open Cparser
open Cparser.CSemantics.Objects
open Mem (valid_block perm)

/-- All rights of a block of `n` bytes. -/
def rights (n : Int) (p : Permission) : Int → PermKind → Option Permission :=
  fun o _ => if 0 ≤ o ∧ o < n then some p else none

/-- The block has the bytes from 0 to `n`, with the rights `p`. -/
structure Sized (m : Mem) (b : Block) (n : Int) (p : Permission) : Prop where
  valid : valid_block m b
  access : PMap.get b m.mem_access = rights n p

theorem Sized.perm {m : Mem} {b : Block} {n : Int} {p : Permission} (h : Sized m b n p) {o : Int}
    {k : PermKind} {q : Permission} : perm m b o k q ↔ (0 ≤ o ∧ o < n) ∧ perm_order p q := by
  unfold Mem.perm
  rw [h.access]
  unfold rights
  split
  · rename_i hr; simp [hr, Mem.perm_order']
  · rename_i hr; simp [hr, Mem.perm_order']

variable {m m' : Mem} {b : Block} {n : Int} {p : Permission}

theorem Sized.same (h : Sized m b n p) (hn : m'.nextblock = m.nextblock)
    (ha : m'.mem_access = m.mem_access) : Sized m' b n p :=
  ⟨by unfold valid_block; rw [hn]; exact h.valid, by rw [ha]; exact h.access⟩

theorem Sized.storebytes (h : Sized m b n p) {c : Block} {o : Int} {xs : List Memval}
    (hs : Mem.storebytes m c o xs = some m') : Sized m' b n p :=
  h.same (Mem.nextblock_storebytes _ _ _ _ _ hs) (Mem.storebytes_access _ _ _ _ _ hs)

theorem Sized.alloc (h : Sized m b n p) (k : Int) : Sized (Mem.alloc m 0 k).1 b n p := by
  refine ⟨Mem.valid_block_alloc _ _ _ _ _ rfl _ h.valid, ?_⟩
  have he : Mem.alloc m 0 k = ((Mem.alloc m 0 k).1, (Mem.alloc m 0 k).2) := rfl
  rw [Mem.alloc_access m 0 k _ _ he, PMap.gso (h := ?_), h.access]
  rintro rfl
  exact Pos.lt_irrefl _ h.valid

theorem sized_alloc (m : Mem) (n : Int) : Sized (Mem.alloc m 0 n).1 (Mem.alloc m 0 n).2 n .Freeable := by
  refine ⟨Mem.valid_new_block _ _ _ _ _ rfl, ?_⟩
  have he : Mem.alloc m 0 n = ((Mem.alloc m 0 n).1, (Mem.alloc m 0 n).2) := rfl
  rw [Mem.alloc_access m 0 n _ _ he]
  exact PMap.gss ..

theorem reserve_sized : ∀ (ns : List Int) {bs : List Block} {m m' : Mem}, reserve ns m = some (bs, m') →
    bs.length = ns.length ∧ bs.Nodup ∧ (∀ b ∈ bs, ¬ valid_block m b) ∧
    (∀ b n p, Sized m b n p → Sized m' b n p) ∧
    ∀ x ∈ bs.zip ns, Sized m' x.1 x.2 .Freeable
  | [], bs, m, m', h => by cases h; simp
  | n :: ns, bs, m, m', h => by
      simp only [reserve] at h
      obtain ⟨m₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨cs, m₂⟩, h₂, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      obtain ⟨hl, hd, hf, hk, hz⟩ := reserve_sized ns h₂
      have hs : Sized m₁ (Mem.alloc m 0 n).2 n .Freeable := (sized_alloc m n).storebytes h₁
      refine ⟨by simp [hl], List.nodup_cons.mpr ⟨fun h => hf _ h hs.valid, hd⟩, ?_, ?_, ?_⟩
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact Mem.fresh_block_alloc m 0 n _ _ rfl
        · refine fun hv => hf b hb ?_
          unfold valid_block
          rw [Mem.nextblock_storebytes _ _ _ _ _ h₁]
          exact Mem.valid_block_alloc _ _ _ _ _ rfl _ hv
      · exact fun b k p h => hk b k p ((h.alloc n).storebytes h₁)
      · intro x hx
        rw [List.zip_cons_cons] at hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hk _ _ _ hs
        · exact hz x hx

theorem setUp_sized {N : Names} {Λ : Layout} : ∀ (os : List Object) {m m' : Mem},
    setUp N Λ os m = some m' → ∀ {b n p}, Sized m b n p → Sized m' b n p
  | [], m, m', h, b, n, p, hs => by cases h; exact hs
  | .function f :: os, m, m', h, b, n, p, hs => by
      simp only [setUp] at h; exact setUp_sized os h hs
  | .external id t :: os, m, m', h, b, n, p, hs => by
      simp only [setUp] at h; exact setUp_sized os h hs
  | .variable x t none :: os, m, m', h, b, n, p, hs => by
      simp only [setUp] at h; exact setUp_sized os h hs
  | .variable x t (some i) :: os, m, m', h, b, n, p, hs => by
      simp only [setUp] at h
      obtain ⟨es, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨_, m₁, X⟩, he, h⟩ := Option.bind_eq_some_iff.mp h
      refine setUp_sized os h ?_
      have hφ : LocalOracle (Ctx.mk N Λ (fun _ _ _ _ => none) []).call := fun _ _ _ => .none
      obtain ⟨_, _, hf, _⟩ := perform_local hφ es _ _ _ _ he
      have hf := hf _ (Pos.le_refl _)
      exact ⟨Pos.lt_le_trans hs.valid hf.next, (hf.access b hs.valid).trans hs.access⟩

theorem foldlM_sized : ∀ (xs : List (Block × List Memval)) {m m' : Mem},
    xs.foldlM (fun m x => Mem.storebytes m x.1 0 x.2) m = some m' →
    ∀ {b n p}, Sized m b n p → Sized m' b n p
  | [], m, m', h, b, n, p, hs => by cases h; exact hs
  | x :: xs, m, m', h, b, n, p, hs => by
      simp only [List.foldlM_cons] at h
      obtain ⟨m₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
      exact foldlM_sized xs h (hs.storebytes h₁)

theorem Sized.drop_other (h : Sized m b n p) {c : Block} {lo hi : Int} {q : Permission}
    (hs : Mem.drop_perm m c lo hi q = some m') (hb : b ≠ c) : Sized m' b n p := by
  refine ⟨by unfold valid_block; rw [Mem.nextblock_drop _ _ _ _ _ _ hs]; exact h.valid, ?_⟩
  rw [Mem.drop_access _ _ _ _ _ _ hs, PMap.gso (h := hb), h.access]

theorem Sized.drop (h : Sized m b n .Freeable) (hs : Mem.drop_perm m b 0 n p = some m') :
    Sized m' b n p := by
  refine ⟨by unfold valid_block; rw [Mem.nextblock_drop _ _ _ _ _ _ hs]; exact h.valid, ?_⟩
  rw [Mem.drop_access _ _ _ _ _ _ hs, PMap.gss, h.access]
  funext o k
  unfold rights
  split <;> rfl

theorem protect_sized : ∀ (xs : List (Block × (Int × Permission))) {m m' : Mem},
    protect xs m = some m' → (xs.map (·.1)).Nodup →
    (∀ b n p, b ∉ xs.map (·.1) → Sized m b n p → Sized m' b n p) ∧
    ((∀ x ∈ xs, Sized m x.1 x.2.1 .Freeable) → ∀ x ∈ xs, Sized m' x.1 x.2.1 x.2.2)
  | [], m, m', h, _ => by cases h; simp
  | (b, (n, p)) :: xs, m, m', h, hd => by
      simp only [protect] at h
      obtain ⟨m₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨hn, hd⟩ := List.nodup_cons.mp hd
      obtain ⟨hk, hz⟩ := protect_sized xs h hd
      constructor
      · intro c k q hc hs
        simp only [List.map_cons, List.mem_cons, not_or] at hc
        exact hk c k q hc.2 (hs.drop_other h₁ hc.1)
      · intro ha x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hk b n p hn ((ha _ (.head _)).drop h₁)
        · refine hz (fun y hy => (ha y (.tail _ hy)).drop_other h₁ ?_) x hx
          rintro rfl
          exact hn (List.mem_map.mpr ⟨_, hy, rfl⟩)

/-! ## The objects and the literals of a unit -/

/-- The sizes and the rights of the definitions. -/
def objectExtents (N : Names) (os : List Object) : Option (List (Nat × (Int × Permission))) :=
  os.mapM fun o => do return (o.stamp, ← o.extent N)

def literalExtents (os : List Object) : Option (List (C.constant × (Int × Permission))) :=
  (distinct (os.flatMap objectLiterals)).mapM fun c => do return (c, ((← bytes c).length, .Readable))

theorem mapM_pair {α β γ} {g : α → γ} {f : α → Option β} : ∀ {xs : List α} {ys : List β},
    xs.mapM f = some ys → xs.mapM (fun x => do return (g x, ← f x)) = some ((xs.map g).zip ys)
  | [], _, h => by cases h; rfl
  | x :: xs, _, h => by
      simp only [List.mapM_cons] at h
      obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨ys, hys, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      simp only [List.mapM_cons, mapM_pair hys, hy]
      rfl

theorem mapM_after {α β γ} {g : β → γ} {f : α → Option β} : ∀ {xs : List α} {ys : List β},
    xs.mapM f = some ys → xs.mapM (fun x => do return g (← f x)) = some (ys.map g)
  | [], _, h => by cases h; rfl
  | x :: xs, _, h => by
      simp only [List.mapM_cons] at h
      obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨ys, hys, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      simp only [List.mapM_cons, mapM_after hys, hy]
      rfl

theorem mapM_literals {cs : List C.constant} {ts : List (List Memval)} (h : cs.mapM bytes = some ts) :
    cs.mapM (fun c => do return (c, (((← bytes c).length : Int), Permission.Readable))) =
      some (cs.zip (ts.map fun t => ((t.length : Int), Permission.Readable))) := by
  have h := mapM_pair (g := id) (mapM_after (g := fun t => ((t.length : Int), Permission.Readable)) h)
  rw [List.map_id] at h
  rw [← h]
  congr 1
  funext c
  cases bytes c <;> rfl

theorem mapM_len {α β} {f : α → Option β} : ∀ {xs : List α} {ys : List β},
    xs.mapM f = some ys → ys.length = xs.length
  | [], _, h => by cases h; rfl
  | x :: xs, _, h => by
      simp only [List.mapM_cons] at h
      obtain ⟨y, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨ys, hys, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      simp [mapM_len hys]

theorem nodup_eraseDups {α} [BEq α] [LawfulBEq α] : ∀ n (l : List α), l.length ≤ n →
    l.eraseDups.Nodup
  | _, [], _ => by simp
  | n+1, a :: l, h => by
      rw [List.eraseDups_cons]
      refine List.nodup_cons.mpr ⟨fun ha => ?_, nodup_eraseDups n _ ?_⟩
      · rw [List.mem_eraseDups, List.mem_filter] at ha
        simp at ha
      · exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_succ_le_succ h)

/-- The entry of a key in two lists over the same keys. -/
theorem lookup_both {α β γ} [BEq α] [LawfulBEq α] : ∀ {xs : List α} {ys : List β} {zs : List γ}
    {x : α} {z : γ}, xs.Nodup → ys.length = xs.length → (x, z) ∈ xs.zip zs →
    ∃ y, (xs.zip ys).lookup x = some y ∧ (y, z) ∈ ys.zip zs
  | [], _, _, _, _, _, _, h => by simp at h
  | _ :: _, _, [], _, _, _, _, h => by simp at h
  | _ :: _, [], _ :: _, _, _, _, hl, _ => by simp at hl
  | a :: xs, b :: ys, c :: zs, x, z, hd, hl, h => by
      simp only [List.zip_cons_cons, List.lookup_cons] at h ⊢
      obtain ⟨hn, hd⟩ := List.nodup_cons.mp hd
      rcases List.mem_cons.mp h with h | h'
      · cases h
        exact ⟨b, by simp, .head _⟩
      · have : (x == a) = false := beq_eq_false_iff_ne.mpr
          fun e => hn (e ▸ (List.of_mem_zip h').1)
        obtain ⟨y, hy, h⟩ := lookup_both hd (by simpa using hl) h'
        exact ⟨y, by rw [this]; exact hy, .tail _ h⟩

theorem lookup_mem {α β} [BEq α] [LawfulBEq α] : ∀ {xs : List α} {ys : List β} {x : α} {y : β},
    xs.Nodup → (x, y) ∈ xs.zip ys → (xs.zip ys).lookup x = some y
  | [], _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, _, h => by simp at h
  | a :: xs, b :: ys, x, y, hd, h => by
      obtain ⟨hn, hd⟩ := List.nodup_cons.mp hd
      simp only [List.zip_cons_cons, List.lookup_cons] at h ⊢
      rcases List.mem_cons.mp h with h | h'
      · cases h; simp
      · have : (x == a) = false := beq_eq_false_iff_ne.mpr
          fun e => hn (e ▸ (List.of_mem_zip h').1)
        rw [this]
        exact lookup_mem hd h'

theorem mem_of_lookup {α β} [BEq α] [LawfulBEq α] : ∀ {l : List (α × β)} {x : α} {y : β},
    l.lookup x = some y → (x, y) ∈ l
  | [], _, _, h => by simp at h
  | (a, b) :: l, x, y, h => by
      simp only [List.lookup_cons] at h
      split at h
      · rename_i he; rw [beq_iff_eq] at he; cases h; simp [he]
      · exact .tail _ (mem_of_lookup h)

theorem lookup_key {α β} [BEq α] [LawfulBEq α] : ∀ {xs : List α} {ys : List β} {x : α} {y : β},
    (xs.zip ys).lookup x = some y → x ∈ xs
  | [], _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | a :: xs, b :: ys, x, y, h => by
      simp only [List.zip_cons_cons, List.lookup_cons] at h
      split at h
      · rename_i he; rw [beq_iff_eq] at he; simp [he]
      · exact List.mem_cons_of_mem _ (lookup_key h)

/-- The entry of the same place in a list of equal length. -/
theorem zip_partner {α β} : ∀ {xs : List α} {ys : List β} {x : α}, ys.length = xs.length → x ∈ xs →
    ∃ y, (x, y) ∈ xs.zip ys
  | [], _, _, _, h => by simp at h
  | _ :: _, [], _, hl, _ => by simp at hl
  | a :: xs, b :: ys, x, hl, h => by
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨b, .head _⟩
      · obtain ⟨y, h⟩ := zip_partner (ys := ys) (by simpa using hl) h
        exact ⟨y, .tail _ h⟩

/-- **The objects of a unit have exactly their own bytes.** -/
theorem place_sized {N : Names} {os : List Object} {gs : List Block} {Λ : Layout} {m : Mem}
    (h : place N os = some (gs, Λ, m)) :
    ∃ xs ys, objectExtents N os = some xs ∧ literalExtents os = some ys ∧
      gs.length = os.length ∧ gs.Nodup ∧
      (∀ i e, (i, e) ∈ xs → ∃ b, Λ.symbol i = some b ∧ Sized m b e.1 e.2) ∧
      (∀ c e, (c, e) ∈ ys → ∃ b, Λ.literal c = some b ∧ Sized m b e.1 e.2) ∧
      (∀ i b, Λ.symbol i = some b → ∃ e, (i, e) ∈ xs) ∧
      (∀ c b, Λ.literal c = some b → ∃ e, (c, e) ∈ ys) ∧
      ∀ b o, (gs.zip os).lookup b = some o → Λ.symbol o.stamp = some b := by
  simp only [place] at h
  obtain ⟨_, hu, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ts, hts, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ps, hps, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨bs, m₁⟩, hr, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨m₂, hl, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨m₃, hs, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨m₄, hp, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  have hu : (os.map Object.stamp).Nodup := by
    simpa [guard, Option.guard] using hu
  have hc : (distinct (os.flatMap objectLiterals)).Nodup := (List.mergeSort_perm _ _).nodup_iff.mpr (nodup_eraseDups _ _ (Nat.le_refl _))
  generalize hcs : distinct (os.flatMap objectLiterals) = cs at *
  have lt := mapM_len hts
  have lp := mapM_len hps
  obtain ⟨lb, hd, _, _, hz⟩ := reserve_sized _ hr
  simp only [List.length_append, List.length_map] at lb
  have lg : (bs.take os.length).length = os.length := by simp; omega
  have ll : (bs.drop os.length).length = ts.length := by simp; omega
  rw [← List.take_append_drop os.length bs] at hd hz
  generalize bs.take os.length = gs at *
  generalize bs.drop os.length = ls at *
  rw [List.zip_append (by simp; omega)] at hz
  have hd' := hd
  obtain ⟨hg, hls, _⟩ := List.nodup_append.mp hd
  have hx := (protect_sized _ hp (by
    rw [List.map_append, List.map_fst_zip (by omega), List.map_fst_zip (by simp; omega)]
    exact hd)).2 (by
    intro x hx
    refine setUp_sized _ hs (foldlM_sized _ hl (hz (x.1, x.2.1) ?_))
    rcases List.mem_append.mp hx with hx | hx
    · refine List.mem_append_left _ ?_
      rw [List.zip_map_right]
      exact List.mem_map.mpr ⟨x, hx, rfl⟩
    · refine List.mem_append_right _ ?_
      rw [List.zip_map_right] at hx ⊢
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact List.mem_map.mpr ⟨y, hy, rfl⟩)
  refine ⟨_, _, mapM_pair hps, by
    unfold literalExtents; rw [hcs]
    exact mapM_literals hts,
    lg, hg, ?_, ?_, ?_, ?_, ?_⟩
  · intro i e he
    obtain ⟨b, hb, he⟩ := lookup_both hu (by simpa using lg) he
    exact ⟨b, hb, hx (b, e) (List.mem_append_left _ he)⟩
  · intro c e he
    obtain ⟨b, hb, he⟩ := lookup_both (ys := ls) hc (by omega) he
    exact ⟨b, hb, hx (b, e) (List.mem_append_right _ he)⟩
  · exact fun i b hb => zip_partner (by simpa using lp) (lookup_key hb)
  · intro c b hb
    exact zip_partner (by simp; omega) (lookup_key hb)
  · intro b o hb
    refine lookup_mem hu ?_
    have := mem_of_lookup hb
    rw [List.zip_map_left]
    refine List.mem_map.mpr ⟨(o, b), ?_, rfl⟩
    rw [← List.zip_swap gs os]
    exact List.mem_map.mpr ⟨(b, o), this, rfl⟩

end LCC.Cfrontend.C2CProof.Objects
