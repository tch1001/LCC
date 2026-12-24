/-
  A call in a running program. The typed semantics runs it from a memory
  of its own, with its own block numbers. The program calls the function at
  another moment: other parts of the expression may have run already, and
  the blocks that they made have other numbers. The bytes that the function
  reads are the same. So there is a typed run from the program's memory, and the effect
  of the call on the cells is the one that the rules give.
-/
import LCC.Cfrontend.C2CObjectOrder
import LCC.Cfrontend.C2CObjectReach
import LCC.Cfrontend.C2CObjectPoke
import LCC.Cparser.ObjectMove
import LCC.Cparser.ObjectModel

namespace LCC.Cfrontend.C2CProof.Objects
open Cparser
open Cparser.CSemantics.Objects hiding Local World Room join events_append
open Mem (valid_block perm Renaming)

variable {w : World} {j : Val.Meminj} {σ : Cells} {m : Mem} {b b' : Block}

/-! ## A memory without dangling pointers -/

/-- A pointer to a block that does not exist is forgotten. -/
def tidy (m : Mem) : Val → Val
  | .Vptr c o => if valid_block m c then .Vptr c o else .Vundef
  | v => v

def tidyByte (m : Mem) : Memval → Memval
  | .Fragment v q n => .Fragment (tidy m v) q n
  | v => v

def clean (m : Mem) : Mem where
  mem_contents := PMap.map (ZMap.map (tidyByte m)) m.mem_contents
  mem_access := m.mem_access
  nextblock := m.nextblock
  access_max := m.access_max
  nextblock_noaccess := m.nextblock_noaccess
  contents_default b := by
    rw [PMap.gmap]
    simp only [ZMap.map, IMap.map, PMap.map]
    exact (congrArg (tidyByte m) (m.contents_default b)).trans rfl

theorem clean_contents (m : Mem) (b : Block) (o : Int) :
    contents (clean m) b o = tidyByte m (contents m b o) := by
  simp only [contents, clean, PMap.gmap, ZMap.gmap]

/-- The blocks of a memory with their own numbers. -/
def idOn (m : Mem) : Val.Meminj := fun b => if valid_block m b then some (b, 0) else none

theorem idOn_some {b' : Block} {d : Int} (h : idOn m b = some (b', d)) :
    b' = b ∧ d = 0 ∧ valid_block m b := by
  unfold idOn at h
  split at h
  · cases h; exact ⟨rfl, rfl, by assumption⟩
  · contradiction

theorem tidy_valid {c : Block} (h : valid_block m c) (o : Ptrofs) : tidy m (.Vptr c o) = .Vptr c o :=
  if_pos h

theorem tidy_id (m : Mem) (v : Val) : Val.inject (idOn m) (tidy m v) v := by
  cases v with
  | Vptr c o =>
    by_cases h : valid_block m c
    · rw [tidy_valid h]
      exact .inject_ptr _ _ _ _ 0 (if_pos h) (add_zero o).symm
    · rw [show tidy m (.Vptr c o) = .Vundef from if_neg h]
      exact .val_inject_undef _
  | _ => constructor

theorem tidyByte_id (m : Mem) (v : Memval) : memval_inject (idOn m) (tidyByte m v) v := by
  cases v with
  | Fragment v q n => exact .frag _ _ _ _ (tidy_id m v)
  | _ => constructor

/-- An injection into existing blocks does not see what is forgotten. -/
theorem inject_tidy (hj : ∀ {b b' d}, j b = some (b', d) → valid_block m b') {v v' : Val}
    (h : Val.inject j v v') : Val.inject j v (tidy m v') := by
  cases h with
  | inject_ptr b o b' o' d hb he =>
    rw [tidy_valid (hj hb)]
    exact .inject_ptr b o b' o' d hb he
  | _ => constructor

theorem inject_tidyByte (hj : ∀ {b b' d}, j b = some (b', d) → valid_block m b') {v v' : Memval}
    (h : memval_inject j v v') : memval_inject j v (tidyByte m v') := by
  cases h with
  | byte => constructor
  | frag v₁ v₂ q n hv => exact .frag _ _ _ _ (inject_tidy hj hv)
  | undef => constructor

/-- The program's memory next to its tidy copy. -/
def own (m : Mem) : World where
  map := idOn m
  left := clean m
  right := m
  ren := ⟨fun h => (idOn_some h).2.1, fun h k =>
    (idOn_some h).1.symm.trans (idOn_some k).1⟩
  inj := by
    refine Renaming.inject ⟨fun h => (idOn_some h).2.1, fun h k =>
      (idOn_some h).1.symm.trans (idOn_some k).1⟩ ?_ ?_ ?_ ?_ ?_
    · rintro b b' o k p hb hp
      obtain ⟨rfl, _, _⟩ := idOn_some hb
      exact hp
    · rintro b b' o hb _
      obtain ⟨rfl, _, _⟩ := idOn_some hb
      have := tidyByte_id m (contents m b' o)
      rwa [← clean_contents] at this
    · exact fun b hb => if_neg hb
    · rintro b b' d hb
      obtain ⟨rfl, _, hv⟩ := idOn_some hb
      exact hv
    · rintro b b' o k p hb hp
      obtain ⟨rfl, _, _⟩ := idOn_some hb
      exact .inl hp

/-! ## The functions and names of a program -/

section
variable {X : Model} {N : Names} {Λ Λ' : Layout} {code code' : Block → Option Callee} {n : Nat}

/-- The defined functions have no inner declarations. -/
def Flat (code : Block → Option Callee) : Prop :=
  ∀ b f, code b = some (.defined f) → nested f.fd_body = []

/-- The typed program next to its image `Λ'`, `code'` in the program's
    blocks, which exist on the right. -/
structure Global (Λ' : Layout) (code' : Block → Option Callee) (w : World) (Λ : Layout)
    (code : Block → Option Callee) : Prop where
  layout : LayoutRel w Λ Λ'
  /-- Each named function of the program is one of the typed run. -/
  back : ∀ i b' f, Λ'.symbol i = some b' → code' b' = some f →
    ∃ b, Λ.symbol i = some b ∧ w.maps b b' ∧ code b = some f
  code : ∀ b f, code b = some f → ∃ b', w.maps b b' ∧ code' b' = some f
  symbols : ∀ i b, Λ'.symbol i = some b → valid_block w.right b
  literals : ∀ c b, Λ'.literal c = some b → valid_block w.right b
  codes : ∀ b f, code' b = some f → valid_block w.right b

theorem Global.mono {u : World} (hw : w ≤ u) (h : Global Λ' code' w Λ code) :
    Global Λ' code' u Λ code where
  layout := h.layout.mono hw
  code b f hf := let ⟨b', hb, hf'⟩ := h.code b f hf; ⟨b', hb.mono hw, hf'⟩
  symbols i b hb := hw.right (h.symbols i b hb)
  literals c b hb := hw.right (h.literals c b hb)
  codes b f hf := hw.right (h.codes b f hf)
  back i b' f hb hf := let ⟨b, hs, hm, hc⟩ := h.back i b' f hb hf; ⟨b, hs, hm.mono hw, hc⟩

theorem Global.flat (h : Global Λ' code' w Λ code) (hp : Flat code') : Flat code :=
  fun b f hf => let ⟨b', _, hf'⟩ := h.code b _ hf; hp b' f hf'

/-- In its own blocks the program is its own image. -/
theorem Global.own (h : Global Λ' code' w Λ code) (hm : ∀ {b}, valid_block w.right b → valid_block m b) :
    Global Λ' code' (own m) Λ' code' where
  layout := ⟨fun i b hb => ⟨b, hb, if_pos (hm (h.symbols i b hb))⟩,
    fun c b hb => ⟨b, hb, if_pos (hm (h.literals c b hb))⟩⟩
  code b f hf := ⟨b, if_pos (hm (h.codes b f hf)), hf⟩
  symbols i b hb := hm (h.symbols i b hb)
  literals c b hb := hm (h.literals c b hb)
  codes b f hf := hm (h.codes b f hf)
  back _ b' _ hb hf := ⟨b', hb, if_pos (hm (h.symbols _ b' hb)), hf⟩

/-- Functions without inner declarations stay as they are. -/
theorem call_lower (hp : Flat code) : ∀ n,
    callWith X N Λ (fun b => (code b).map (Callee.lower N)) n = callWith X N Λ code n
  | 0 => by funext b t vs m; rfl
  | n+1 => by
    funext b t vs m
    simp only [callWith, call_lower hp n]
    cases hc : code b with
    | none => rfl
    | some c =>
      cases c with
      | external => rfl
      | defined f =>
        simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, Callee.lower, lower_type,
          runFun_lower (hp b f hc)]
        rfl

theorem call_rel (hX : X.Natural) (hp : Flat code') (h : Global Λ' code' w Λ code) (n : Nat) :
    OracleRel w (callWith X N Λ code n) (callWith X N Λ' code' n) := by
  rw [← call_lower hp]
  refine callWith_sim hX (fun b f hf => ?_) h.layout (Nat.le_refl n)
  obtain ⟨b', hb, hf'⟩ := h.code b f hf
  exact ⟨b', hb, by simp [hf']⟩

/-! ## Blocks that a computation does not know -/

theorem forall2_left {α β} {P : α → β → Prop} {xs : List α} {ys : List β}
    (h : ListForall2 P xs ys) : ∀ x ∈ xs, ∃ y ∈ ys, P x y := by
  induction h with
  | nil => simp
  | cons h _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨_, List.mem_cons_self .., h⟩
    · obtain ⟨y, hy, hp⟩ := ih x hx
      exact ⟨y, List.mem_cons_of_mem _ hy, hp⟩

/-- The bytes that a computation with the log `X` touches. -/
abbrev Touches (X : Log) (b : Block) (o : Int) : Prop := Reads X b o ∨ Writes X b o

/-- `After.moved` with the contents of the blocks that `c` creates. -/
theorem moved_fresh {α β : Type} {c : Mem → Option (Out α)} {c' : Mem → Option (Out β)} {calm : Calm}
    (hc : Cparser.CSemantics.Objects.Local c calm) {r : World → α → β → Prop} {w : World} {m m₁ : Mem} {a : α} {X : Log}
    (h : c m = some (a, m₁, X)) (hw : Mem.Agree (Touches X) m w.left) (hs : Sim w r (c w.left) (c' w.right)) :
    ∃ a' X' u, w ≤ u ∧ c' w.right = some (a', u.right, X') ∧
      Mem.Agree (fun b o => Touches X b o ∨ ¬ valid_block m b) m₁ u.left ∧ LogRel u X X' ∧ r u a a' := by
  obtain ⟨m₂, h₂, ha⟩ := hc.fresh h hw fun _ _ h => h
  obtain ⟨⟨a', m', X'⟩, h', u, hu, rfl, rfl, hl, hr⟩ := hs _ h₂
  exact ⟨a', X', u, hu, h', ha, hl, hr⟩

/-- A block that was created after `u` cannot be found in memory, except
    through bytes that `X` has written. So a computation without a conflict
    with `X` does not know it. Both may update the same slots: then the
    computation starts from the integers that `X` leaves there. -/
theorem unseen_of {α β : Type} {c : Mem → Option (Out α)} {c' : Mem → Option (Out β)} {calm : Calm}
    (hc : Cparser.CSemantics.Objects.Local c calm) {r : World → α → β → Prop} {u : World} {m₁ m₂ : Mem} {a : α} {X Y : Log}
    (hp : Past u.left m₁ X) (hm : Shifts u.left m₁ X) (h : c m₁ = some (a, m₂, Y)) (hap : apart X Y)
    (hs : ∀ z : World, u ≤ z → Sim z r (c z.left) (c' z.right)) : Unseen u.left m₁ Y := by
  obtain ⟨l, hl⟩ := Upd.list Y
  have old : ∀ {b x}, u.map b = some x → valid_block u.left b := fun {b x} h =>
    Mem.valid_block_inject_1 (delta := x.2) h u.inj
  -- a byte that `Y` touches is as before, or in a slot that both update
  have cell : ∀ {b o}, valid_block u.left b → Touches Y b o → view m₁ b o = view u.left b o ∨
      ∃ q d, q ∈ l ∧ q.has b o ∧ On q (view m₁) (bump q d (view u.left)) := by
    intro b o hb ht
    have keep : ¬ Writes X b o → view m₁ b o = view u.left b o := hp.same b o hb
    rcases ht with ht | ht
    · exact .inl (keep fun hw => ((apart_touch hap).1 hw).1 ht)
    · rcases writes_cases ht with ht | ⟨q, hq, hx⟩
      · exact .inl (keep fun hw => ((apart_touch hap).1 hw).2 ht)
      · obtain ⟨d, hd⟩ := hm q (hx.1 ▸ hb) (apart_only hap hq)
        exact .inr ⟨q, d, hl q hq, hx, hd⟩
  have same : ∀ {b o}, valid_block u.left b → Touches Y b o →
      (view m₁ b o).perm = (view u.left b o).perm ∧ (view m₁ b o).all = (view u.left b o).all := by
    intro b o hb ht
    rcases cell hb ht with e | ⟨q, d, _, hx, hd⟩
    · rw [e]; exact ⟨rfl, rfl⟩
    · rw [hd b o hx]; exact bump_perm ..
  have access : ∀ {b x o}, u.map b = some x → Touches Y b o ∨ Touches Y b (-margin) →
      PMap.get b m₁.mem_access o = PMap.get b u.left.mem_access o := by
    rintro b x o hb (h | h)
    · exact (same (old hb) h).1
    · have := (same (old hb) h).2
      simp only [view, if_true] at this
      rw [this]
  have perm : ∀ {b x o k p}, u.map b = some x → Touches Y b o ∨ Touches Y b (-margin) →
      (Mem.perm m₁ b o k p ↔ Mem.perm u.left b o k p) := fun hb h => by
    unfold Mem.perm; rw [access hb h]
  -- the other side with the integers of these slots
  have permR : ∀ {b o k p}, Mem.perm (cover u.map m₁ l u.right) b o k p ↔ Mem.perm u.right b o k p := by
    intro b o k p; unfold Mem.perm; rw [cover_access]
  have validR : ∀ {b}, valid_block u.right b → valid_block (cover u.map m₁ l u.right) b := by
    intro b hb; unfold Mem.valid_block; rw [cover_next]; exact hb
  let z : World := ⟨u.map, Mem.prune (Touches Y) m₁, cover u.map m₁ l u.right, u.ren, Mem.prune_inject u.ren
    (fun b b' o k p hb hY h => permR.mpr (by simpa using Mem.perm_inject hb u.inj ((perm hb hY).mp h)))
    (fun b b' o hb h hY => by
      change memval_inject _ (contents m₁ b o) (contents (cover u.map m₁ l u.right) b' o)
      by_cases hd : ∃ q ∈ l, q.has b o ∧ ∃ bs, proj_bytes (bytes q.n q.lo (contents m₁ q.b)) = some bs
      · obtain ⟨q, hq, ⟨rfl, h₁, h₂⟩, bs, hbs⟩ := hd
        rw [cover_at u.ren.inj hb hbs h₁ h₂ l _ hq]
        obtain ⟨x, hx⟩ := slot_byte hbs h₁ h₂
        rw [hx]; constructor
      · have e : contents (cover u.map m₁ l u.right) b' o = contents u.right b' o :=
          cover_keep l _ (fun q hq δ bs hf hbs h₁ h₂ =>
            absurd ⟨q, hq, ⟨u.ren.inj hb hf, h₁, h₂⟩, bs, hbs⟩ hd) rfl
        have e₂ : contents m₁ b o = contents u.left b o := by
          rcases cell (old hb) hY with e | ⟨q, d, hq, hx, hd'⟩
          · exact congrArg Cell.val e
          · have hn : proj_bytes (bytes q.n q.lo (data (view m₁) q.b)) = none := by
              cases hbs : proj_bytes (bytes q.n q.lo (data (view m₁) q.b)) with
              | none => rfl
              | some bs => exact absurd ⟨q, hq, hx, bs, hbs⟩ hd
            exact congrArg Cell.val (hd'.none hn b o hx)
        rw [e, e₂]
        simpa [contents] using u.inj.mi_inj.mi_memval _ _ _ _ hb ((perm hb (.inl hY)).mp h))
    (fun b hb => u.inj.mi_freeblocks b (mt hp.valid hb))
    (fun b b' d h => validR (Mem.valid_block_inject_2 h u.inj))
    (fun b b' o k p hb hY h => by
      have := u.inj.mi_perm_inv _ _ _ _ _ _ hb (by simpa using permR.mp h)
      exact this.imp (perm hb hY).mpr (mt (perm hb hY).mp))⟩
  have hz : u ≤ z := ⟨fun h => h, fun h k => by rw [h] at k; contradiction, hp.valid, fun h => validR h,
    fun _ h => h.of_iff fun _ _ _ => permR⟩
  obtain ⟨_, _, v, hv, _, _, hlog, _⟩ := moved_fresh (w := z) hc h (Mem.prune_agree _ _) (hs z hz)
  intro b o hn hb
  have key : ∀ {k lo hi}, .bytes k b lo hi ∉ Y := by
    intro k lo hi ha
    obtain ⟨_, _, h⟩ := forall2_left hlog _ ha
    cases h with
    | bytes h => exact (hv.fresh (u.inj.mi_freeblocks b hn) h).1 hb
  exact ⟨fun ⟨_, _, h, _⟩ => key h, fun ⟨_, _, _, _, h, _⟩ => key h⟩

/-! ## The call at another moment -/

theorem memval_trans {f g h : Val.Meminj} {x y z : Memval}
    (hc : ∀ {b c d o₁ o₂}, f b = some (c, o₁) → g c = some (d, o₂) → o₁ = 0 ∧ h b = some (d, o₂))
    (hx : memval_inject f x y) (hy : memval_inject g y z) : memval_inject h x z := by
  cases hx with
  | undef => constructor
  | byte => cases hy; constructor
  | frag v₁ v₂ q n hv =>
    cases hy with
    | frag _ v₃ _ _ hv' =>
      refine .frag _ _ _ _ ?_
      cases hv with
      | inject_ptr b o c o' d hb he =>
        cases hv' with
        | inject_ptr _ _ c' _ d' hb' he' =>
          obtain ⟨rfl, hh⟩ := hc hb hb'
          exact .inject_ptr _ _ _ _ _ hh (by rw [he', he, add_zero])
      | val_inject_undef => constructor
      | _ => cases hv'; constructor

theorem val_trans {f g h : Val.Meminj} {x y z : Val}
    (hc : ∀ {b c d o₁ o₂}, f b = some (c, o₁) → g c = some (d, o₂) → o₁ = 0 ∧ h b = some (d, o₂))
    (hx : Val.inject f x y) (hy : Val.inject g y z) : Val.inject h x z := by
  have := memval_trans (h := h) hc (.frag x y .Q64 0 hx) (.frag y z .Q64 0 hy)
  cases this; assumption

variable {u : World} {t : Ctypes.type} {vs vs₀ vs' : List Val} {v : Val} {L₁ : Mem} {Z : Log}

/-- The part of `j` that the typed run at this moment knows. -/
def known (u : World) (j : Val.Meminj) : Val.Meminj := fun c => if (u.map c).isSome then j c else none

theorem known_some {c d : Block} {o : Int} (h : known u j c = some (d, o)) :
    (∃ x, u.map c = some x) ∧ j c = some (d, o) := by
  unfold known at h
  split at h
  · rename_i hs
    exact ⟨Option.isSome_iff_exists.mp hs, h⟩
  · contradiction

theorem known_of {c : Block} {x : Block × Int} (h : u.map c = some x) : known u j c = j c := by
  simp [known, h]

/-- The cells that a call touches have the permissions of its typed memory. -/
theorem touched (hr : Realizes w j σ m)
    (hσ : ∀ c i, valid_block u.left c → Touches Z c i → σ c i = view u.left c i) {c : Block} {i : Int}
    {x : Block × Int} (hj : j c = some x) (hc : valid_block u.left c) (h : Touches Z c i ∨ Touches Z c (-margin)) :
    (σ c i).perm = PMap.get c u.left.mem_access i := by
  rcases h with h | h
  · rw [hσ c i hc h]; rfl
  · rw [← hr.whole hj i, hσ c _ hc h]; simp [view]

/-- The world of a call: the bytes that the typed run reads, and a tidy
    copy of the program's memory. -/
theorem call_world (hr : Realizes w j σ m)
    (hσ : ∀ c i, valid_block u.left c → Touches Z c i → σ c i = view u.left c i) :
    ∃ w₁ : World, w₁.map = known u j ∧ w₁.left = Mem.prune (Touches Z) u.left ∧ w₁.right = clean m := by
  have ren : Renaming (known u j) :=
    ⟨fun h => hr.ren.delta (known_some h).2, fun h k => hr.ren.inj (known_some h).2 (known_some k).2⟩
  have valid : ∀ {b b' d}, known u j b = some (b', d) → valid_block m b' :=
    fun h => hr.valid (known_some h).2
  have may : ∀ {b b' o k p}, known u j b = some (b', 0) → Touches Z b o ∨ Touches Z b (-margin) →
      ((σ b o).may k p ↔ Mem.perm u.left b o k p) := by
    intro b b' o k p hb hZ
    obtain ⟨⟨x, hub⟩, hjb⟩ := known_some hb
    unfold Cell.may Mem.perm
    rw [touched hr hσ hjb (Mem.valid_block_inject_1 (delta := x.2) hub u.inj) hZ]
  refine ⟨⟨known u j, _, clean m, ren, Mem.prune_inject ren ?_ ?_ ?_ (fun b b' d h => valid h) ?_⟩,
    rfl, rfl, rfl⟩
  · intro b b' o k p hb hZ hp
    exact hr.perm (known_some hb).2 ((may hb hZ).mpr hp)
  · intro b b' o hb hp hZ
    have hv := Mem.perm_valid_block _ _ _ _ _ hp
    obtain ⟨⟨⟨c, d⟩, hub⟩, hjb⟩ := known_some hb
    have h₁ := hr.read hjb ((may hb (.inl hZ)).mpr hp)
    rw [hσ b o hv hZ] at h₁
    change memval_inject j (contents u.left b o) _ at h₁
    obtain ⟨z, h₂⟩ : ∃ z, memval_inject u.map (contents u.left b o) z :=
      ⟨_, u.inj.mi_inj.mi_memval _ _ _ _ hub hp⟩
    change memval_inject _ (contents u.left b o) (contents (clean m) b' o)
    rw [clean_contents]
    refine inject_tidyByte valid ?_
    revert h₁ h₂
    generalize contents u.left b o = x
    generalize contents m b' o = y
    intro h₁ h₂
    cases h₁ with
    | byte => constructor
    | undef => constructor
    | frag v₁ v₂ q n hv₁ =>
      cases h₂ with
      | frag _ _ _ _ hv₂ =>
        refine .frag _ _ _ _ ?_
        cases hv₁ with
        | inject_ptr c o c' o' d hc he =>
          cases hv₂ with
          | inject_ptr _ _ _ _ _ hc' _ =>
            exact .inject_ptr c o c' o' d (by rw [known_of hc']; exact hc) he
        | _ => constructor
  · intro b hb
    have := u.inj.mi_freeblocks b hb
    simp [known, this]
  · intro b b' o k p hb hZ hp
    exact (hr.inv (known_some hb).2 hp).imp (may hb hZ).mp (mt (may hb hZ).mpr)

/-- The values of the arguments as the typed run from the program's memory
    gets them. -/
theorem tidy_args (hr : Realizes w j σ m) (ha : ListRel u vs vs₀) (hv : Val.inject_list j vs vs') :
    ∃ vs₂, ListForall2 (Val.inject (known u j)) vs vs₂ ∧ ListForall2 (Val.inject (idOn m)) vs₂ vs' := by
  induction ha generalizing vs' with
  | nil => cases hv; exact ⟨[], .nil, .nil⟩
  | cons h _ ih =>
    cases hv with
    | inject_list_cons hv hvs =>
      obtain ⟨vs₂, h₁, h₂⟩ := ih hvs
      refine ⟨tidy m _ :: vs₂, .cons ?_ h₁, .cons (tidy_id m _) h₂⟩
      cases hv with
      | inject_ptr c o c' o' d hc he =>
        obtain ⟨c'', _, hc''⟩ := u.ptr_rel h
        rw [tidy_valid (hr.valid hc)]
        exact .inject_ptr c o c' o' d (by rw [known_of hc'']; exact hc) he
      | _ => constructor

/-- The call from the program's memory, and what its result says about the
    cells of the caller. -/
theorem call_moved (hr : Realizes w j σ m) (hX : X.Natural) {calm : Calm} (hX' : X.Local calm)
    (hp : Flat code') (hu : w ≤ u) {k₀ : Int} (hg : Global Λ' code' w Λ code) (ha : ListRel u vs vs₀)
    (hv : Val.inject_list j vs vs') (hb : j b = some (b', 0))
    (hc : callWith X N Λ code n b t vs u.left = some (v, L₁, Z))
    (hσ : ∀ c i, valid_block u.left c → Touches Z c i → σ c i = view u.left c i) :
    ∃ vs₂ v₂ M₁ Z', ListRel (own m) vs₂ vs' ∧
      callWith X N Λ' code' n b' t vs₂ (own m).left = some (v₂, M₁, Z') ∧ events Z' = events Z ∧
      ∀ (z : World) (v₃ : Val), own m ≤ z → z.left = M₁ → z.rel v₂ v₃ →
        (∀ c, Wr u.left L₁ Z c k₀ → j c = none) →
        ∃ j', inject_incr j j' ∧
          (∀ c x, j c = none → j' c = some x → Wr u.left L₁ Z c k₀) ∧
          Val.inject j' v v₃ ∧
          Realizes w j' (merge (Wr u.left L₁ Z) (view L₁) σ) z.right := by
  obtain ⟨w₁, hw₁, hl₁, hr₁⟩ := call_world hr hσ
  obtain ⟨vs₂, hvs, hvs'⟩ := tidy_args hr ha hv
  have hφ : LocalOracle (callWith X N Λ code n) calm := callWith_local hX' (hg.flat hp) n
  have hψ : LocalOracle (callWith X N Λ' code' n) calm := callWith_local hX' hp n
  -- names of the unit are known in the world of the call
  have hglobal : ∀ {c c'}, w.maps c c' → w₁.maps c c' := by
    intro c c' h
    change w₁.map c = _
    rw [hw₁, known_of (hu.incr h)]
    exact hr.incr _ _ _ h
  have hg₁ : Global Λ' code' w₁ Λ code := by
    refine ⟨⟨fun i b h => ?_, fun c b h => ?_⟩, fun i b' f h k => ?_, fun b f h => ?_, fun i b h => ?_,
      fun c b h => ?_, fun b f h => ?_⟩
    · obtain ⟨b', h', k⟩ := hg.layout.symbol i b h; exact ⟨b', h', hglobal k⟩
    · obtain ⟨b', h', k⟩ := hg.layout.literal c b h; exact ⟨b', h', hglobal k⟩
    · obtain ⟨b, h₁, h₂, h₃⟩ := hg.back i b' f h k; exact ⟨b, h₁, hglobal h₂, h₃⟩
    · obtain ⟨b', k, h'⟩ := hg.code b f h; exact ⟨b', hglobal k, h'⟩
    · rw [hr₁]; exact hr.right (hg.symbols i b h)
    · rw [hr₁]; exact hr.right (hg.literals c b h)
    · rw [hr₁]; exact hr.right (hg.codes b f h)
  -- the function exists, so its block is known
  have hb₁ : w₁.maps b b' := by
    cases n with
    | zero => simp [callWith] at hc
    | succ n =>
      simp only [callWith] at hc
      obtain ⟨f, hf, _⟩ := Option.bind_eq_some_iff.mp hc
      obtain ⟨c, hbc, _⟩ := hg.code b f hf
      have := (hr.incr _ _ _ hbc).symm.trans hb
      cases this
      exact hglobal hbc
  -- the typed run from the tidy copy
  have hsim := call_rel (N := N) hX hp hg₁ n w₁ w₁.le_refl b b' hb₁ t vs vs₂ (by
    unfold ListRel CSemantics.Objects.World.rel; rw [hw₁]; exact hvs)
  obtain ⟨v₂, Z', u₁, hle, hM, hagree, hlog, hrel⟩ := moved_fresh (hφ b t vs) hc
    (by rw [hl₁]; exact Mem.prune_agree _ _) hsim
  rw [hr₁] at hM
  refine ⟨vs₂, v₂, u₁.right, Z', hvs', hM, hlog.events, fun z v₃ hz hzl hv₃ hroom => ?_⟩
  -- the typed runs change only what they log
  have past : Past u.left L₁ Z := local_past (hφ b t vs) hc
  have past' : Past (clean m) u₁.right Z' := local_past (hψ b' t vs₂) hM
  have alive : ∀ {m : Mem} {c o}, Mem.perm m c o .Cur .Readable → Mem.perm m c o .Max .Nonempty := fun h =>
    Mem.perm_cur_max _ _ _ _ (Mem.perm_implies _ _ _ _ _ _ h (by constructor))
  have hvalid : ∀ {c}, valid_block u₁.left c ↔ valid_block L₁ c := hagree.valid_iff
  have hfresh : ∀ {c d o}, w₁.map c = none → u₁.map c = some (d, o) →
      ¬ valid_block u.left c ∧ valid_block L₁ c ∧ ¬ valid_block m d := by
    intro c d o h k
    obtain ⟨h₁, h₂⟩ := hle.fresh h k
    rw [hl₁] at h₁
    rw [hr₁] at h₂
    exact ⟨h₁, hvalid.mp (Mem.valid_block_inject_1 k u₁.inj), h₂⟩
  have hunknown : ∀ {c}, j c = none → w₁.map c = none := by
    intro c h; rw [hw₁]; unfold known; split <;> trivial
  let j' : Val.Meminj := fun c => match j c with
    | some x => some x
    | none => (u₁.map c).bind fun x => z.map x.1
  have hj'₁ : ∀ {c x}, j c = some x → j' c = some x := fun h => by simp only [j', h]
  have hj'₂ : ∀ {c}, j c = none → j' c = (u₁.map c).bind fun x => z.map x.1 :=
    fun h => by simp only [j', h]
  have hnew : ∀ {c e o}, j c = none → j' c = some (e, o) → ∃ d, u₁.map c = some (d, 0) ∧
      z.map d = some (e, o) ∧ ¬ valid_block u.left c ∧ valid_block L₁ c ∧ ¬ valid_block m d := by
    intro c e o h k
    rw [hj'₂ h] at k
    obtain ⟨⟨d, q⟩, h₁, h₂⟩ := Option.bind_eq_some_iff.mp k
    cases u₁.ren.delta h₁
    exact ⟨d, h₁, h₂, hfresh (hunknown h) h₁⟩
  have hown : ∀ {c}, valid_block m c → z.map c = some (c, 0) := fun h => hz.incr (if_pos h)
  have hWr : ∀ {c}, ¬ valid_block u.left c → valid_block L₁ c → ∀ o, Wr u.left L₁ Z c o :=
    fun h k _ => .inr ⟨h, k⟩
  have hbase : ∀ {c}, valid_block w.left c → valid_block u.left c := fun h => hu.left h
  -- a block that the typed run knew before the call
  have hknown : ∀ {c d o}, u₁.map c = some (d, o) → valid_block m d ∨ valid_block u.left c →
      j c = some (d, 0) ∧ valid_block u.left c := by
    intro c d o h hd
    cases u₁.ren.delta h
    cases hw : w₁.map c with
    | none => exact (hd.elim (hfresh hw h).2.2 (hfresh hw h).1).elim
    | some y =>
      obtain ⟨y, q⟩ := y
      have := hle.incr hw
      rw [h] at this; cases this
      have hv := Mem.valid_block_inject_1 hw w₁.inj
      rw [hl₁] at hv
      rw [hw₁] at hw
      exact ⟨(known_some hw).2, hv⟩
  have link : ∀ {c d e o₁ o₂}, u₁.map c = some (d, o₁) → z.map d = some (e, o₂) →
      o₁ = 0 ∧ j' c = some (e, o₂) := by
    intro c d e o₁ o₂ h k
    cases u₁.ren.delta h
    refine ⟨rfl, ?_⟩
    cases hjc : j c with
    | none => rw [hj'₂ hjc, h]; exact k
    | some x =>
      cases hw : w₁.map c with
      | none =>
        obtain ⟨h₁, h₂, _⟩ := hfresh hw h
        rw [hroom c (hWr h₁ h₂ k₀)] at hjc
        contradiction
      | some y =>
        obtain ⟨y, q⟩ := y
        have h₁ := hle.incr hw
        rw [h] at h₁
        rw [hw₁] at hw
        have h₂ := (known_some hw).2
        cases h₁
        rw [hown (hr.valid h₂)] at k
        cases k
        exact hj'₁ h₂
  have hincr : inject_incr j j' := fun _ _ _ h => hj'₁ h
  have hzr : ∀ {c}, valid_block m c → valid_block z.right c := fun h => hz.right h
  -- the bytes that the call writes in a known block, and the other ones
  have wrote : ∀ {c e o}, j c = some (e, 0) → Wr u.left L₁ Z c o → valid_block u.left c ∧ Writes Z c o ∧
      u₁.map c = some (e, 0) := by
    intro c e o h hW
    rcases hW with ⟨hvc, hZ⟩ | ⟨h₁, h₂⟩
    · refine ⟨hvc, hZ, ?_⟩
      obtain ⟨k, lo, hi, hk, ha, hio⟩ := hZ
      obtain ⟨a', _, h₁⟩ := forall2_left hlog _ ha
      cases h₁ with
      | bytes hmc =>
        have := (hknown hmc (.inr hvc)).1
        rw [h] at this; cases this
        exact hmc
    · rw [hroom c (hWr h₁ h₂ k₀)] at h; contradiction
  have left : ∀ {c e o}, j c = some (e, 0) → Wr u.left L₁ Z c o → ∀ {k p},
      (Mem.perm u₁.left c o k p ↔ Mem.perm L₁ c o k p) := fun h hW =>
    hagree.perm_iff (.inl (.inr (wrote h hW).2.1))
  have rest : ∀ {c e o}, j c = some (e, 0) → ¬ Wr u.left L₁ Z c o → view u₁.right e o = view (clean m) e o := by
    intro c e o h hW
    refine past'.same e o (hr.valid h) ?_
    rintro ⟨k, lo, hi, hk, ha, hio⟩
    obtain ⟨a₀, ha₀, h₁⟩ := forall2_right hlog _ ha
    cases h₁ with
    | bytes h₁ =>
      obtain ⟨h₂, h₃⟩ := hknown h₁ (.inl (hr.valid h))
      cases hr.ren.inj h₂ h
      exact hW (.inl ⟨h₃, k, lo, hi, hk, ha₀, hio⟩)
  have stay : ∀ {c e o}, j c = some (e, 0) → ¬ Wr u.left L₁ Z c o → ∀ {k p},
      (Mem.perm z.left e o k p ↔ Mem.perm m e o k p) := by
    intro c e o h hW k p
    have := congrArg Cell.perm (rest h hW)
    change PMap.get e u₁.right.mem_access o = PMap.get e m.mem_access o at this
    rw [hzl]; unfold Mem.perm; rw [this]
  have hperm : ∀ {c e o k p}, j' c = some (e, 0) → (merge (Wr u.left L₁ Z) (view L₁) σ c o).may k p →
      Mem.perm z.right e o k p := by
    intro c e o k p h hp
    cases hjc : j c with
    | some x =>
      rw [hj'₁ hjc] at h; cases h
      have hv := hr.valid hjc
      unfold merge at hp
      split at hp
      · rename_i hW
        have hp₁ := Mem.perm_inject (wrote hjc hW).2.2 u₁.inj ((left hjc hW).mpr hp)
        rw [← hzl, Int.add_zero] at hp₁
        simpa using Mem.perm_inject (hown hv) z.inj hp₁
      · rename_i hW
        simpa using Mem.perm_inject (hown hv) z.inj ((stay hjc hW).mpr (hr.perm hjc hp))
    | none =>
      obtain ⟨d, h₁, h₂, hn, hv, _⟩ := hnew hjc h
      rw [merge, if_pos (hWr hn hv o)] at hp
      have hp₁ := Mem.perm_inject h₁ u₁.inj ((hagree.perm_iff (.inr hn)).mpr hp)
      rw [← hzl, Int.add_zero] at hp₁
      simpa using Mem.perm_inject h₂ z.inj hp₁
  refine ⟨j', hincr, fun c x h k => ?_, val_trans link hrel hv₃, ?_⟩
  · obtain ⟨d, _, _, h₁, h₂, _⟩ := hnew (e := x.1) (o := x.2) h k
    exact hWr h₁ h₂ k₀
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, fun h => hzr (hr.right h), ?_, ?_, ?_, ?_, ?_⟩
  · intro c e o h
    cases hjc : j c with
    | none => obtain ⟨d, _, k, _⟩ := hnew hjc h; exact z.ren.delta k
    | some x => rw [hj'₁ hjc] at h; cases h; exact hr.ren.delta hjc
  · have key : ∀ {c c' e o o'}, j c = none → j' c = some (e, o) → j c' = some (e, o') → False := by
      intro c c' e o o' h k h'
      obtain ⟨d, _, hd, _, _, hn⟩ := hnew h k
      have := hown (hr.valid h')
      exact hn (z.ren.inj hd this ▸ hr.valid h')
    intro c c' e o o' h k
    cases hjc : j c with
    | none =>
      cases hjc' : j c' with
      | none =>
        obtain ⟨d, h₁, h₂, _⟩ := hnew hjc h
        obtain ⟨d', k₁, k₂, _⟩ := hnew hjc' k
        cases z.ren.inj h₂ k₂
        exact u₁.ren.inj h₁ k₁
      | some x => rw [hj'₁ hjc'] at k; cases k; exact (key hjc h hjc').elim
    | some x =>
      rw [hj'₁ hjc] at h; cases h
      cases hjc' : j c' with
      | none => exact (key hjc' k hjc).elim
      | some x => rw [hj'₁ hjc'] at k; cases k; exact hr.ren.inj hjc hjc'
  · exact fun c c' d h => hj'₁ (hr.incr _ _ _ h)
  · intro c e o h k
    cases hjc : j c with
    | some x => rw [hj'₁ hjc] at k; cases k; exact hr.fresh h hjc
    | none =>
      obtain ⟨d, _, hd, h₁, _, hn⟩ := hnew hjc k
      refine ⟨fun hv => h₁ (hbase hv), fun hv => ?_⟩
      exact (hz.fresh (if_neg hn) hd).2 (hr.right hv)
  · intro c e o h
    cases hjc : j c with
    | some x => rw [hj'₁ hjc] at h; cases h; exact hzr (hr.valid hjc)
    | none => obtain ⟨d, _, hd, _⟩ := hnew hjc h; exact Mem.valid_block_inject_2 hd z.inj
  · exact fun hv hp => hz.keeps (hr.right hv) (hr.keeps hv hp)
  · intro c x h o
    cases hjc : j c with
    | none =>
      obtain ⟨d, _, _, hn, hv, _⟩ := hnew (e := x.1) (o := x.2) hjc h
      rw [merge, merge, if_pos (hWr hn hv _), if_pos (hWr hn hv _)]
      simp [view]
    | some y =>
      by_cases hvc : valid_block u.left c
      · have hold := fun o => hr.whole hjc o
        have same : ∀ {o}, ¬ Writes Z c o → PMap.get c L₁.mem_access o = PMap.get c u.left.mem_access o :=
          fun hn => congrArg Cell.perm (past.same c _ hvc hn)
        have iff : ∀ {o}, Wr u.left L₁ Z c o ↔ Writes Z c o :=
          ⟨fun h => h.elim (·.2) fun h => (h.1 hvc).elim, fun h => .inl ⟨hvc, h⟩⟩
        unfold merge
        by_cases h₁ : Writes Z c (-margin) <;> by_cases h₂ : Writes Z c o
        · rw [if_pos (iff.mpr h₁), if_pos (iff.mpr h₂)]; simp [view]
        · rw [if_pos (iff.mpr h₁), if_neg (mt iff.mp h₂), touched hr hσ hjc hvc (.inr (.inr h₁)), ← same h₂]
          simp [view]
        · rw [if_neg (mt iff.mp h₁), if_pos (iff.mpr h₂), hold, touched hr hσ hjc hvc (.inl (.inr h₂))]
          have := congrArg Cell.all (past.same c _ hvc h₁)
          simp only [view, if_true] at this
          rw [← this]; rfl
        · rw [if_neg (mt iff.mp h₁), if_neg (mt iff.mp h₂)]; exact hold o
      · have none : ∀ {o}, ¬ Wr u.left L₁ Z c o := by
          rintro o (h | h)
          · exact hvc h.1
          · rw [hroom c (hWr h.1 h.2 k₀)] at hjc; contradiction
        rw [merge, merge, if_neg none, if_neg none]
        exact hr.whole hjc o
  · exact hperm
  · intro c e o k p h hp
    cases hjc : j c with
    | some x =>
      rw [hj'₁ hjc] at h; cases h
      have hv := hr.valid hjc
      have hz' := z.inj.mi_perm_inv e o e 0 k p (hown hv) (by simpa using hp)
      unfold merge
      split
      · rename_i hW
        have hm := (wrote hjc hW).2.2
        change Mem.perm L₁ c o k p ∨ ¬ Mem.perm L₁ c o .Max .Nonempty
        rw [← left hjc hW, ← left hjc hW]
        rcases hz' with h | h
        · rw [hzl] at h
          exact u₁.inj.mi_perm_inv c o e 0 k p hm (by simpa using h)
        · refine .inr fun hp => h ?_
          rw [hzl]; simpa using Mem.perm_inject hm u₁.inj hp
      · rename_i hW
        rcases hz' with h | h
        · exact hr.inv hjc ((stay hjc hW).mp h)
        · exact .inr fun hp => h ((stay hjc hW).mpr (hr.perm hjc hp))
    | none =>
      obtain ⟨d, h₁, h₂, hn, hv, _⟩ := hnew hjc h
      rw [merge, if_pos (hWr hn hv o)]
      change Mem.perm L₁ c o k p ∨ ¬ Mem.perm L₁ c o .Max .Nonempty
      have left : ∀ {k p}, Mem.perm L₁ c o k p ↔ Mem.perm u₁.left c o k p := (hagree.perm_iff (.inr hn)).symm
      rcases z.inj.mi_perm_inv d o e 0 k p h₂ (by simpa using hp) with h | h
      · rw [hzl] at h
        rw [left, left]
        exact u₁.inj.mi_perm_inv c o d 0 k p h₁ (by simpa using h)
      · refine .inr fun hp => h ?_
        rw [hzl]; simpa using Mem.perm_inject h₁ u₁.inj (left.mp hp)
  · intro c e o h hp
    cases hjc : j c with
    | none =>
      obtain ⟨d, h₁, h₂, hn, hv, _⟩ := hnew hjc h
      rw [merge, if_pos (hWr hn hv o)] at hp ⊢
      change Mem.perm L₁ c o .Cur .Readable at hp
      have hp₁ : Mem.perm u₁.left c o .Cur .Readable := (hagree.perm_iff (.inr hn)).mpr hp
      have hp₂ : Mem.perm z.left d o .Cur .Readable := by
        rw [hzl]; simpa using Mem.perm_inject h₁ u₁.inj hp₁
      have k₁ := u₁.inj.mi_inj.mi_memval _ _ _ _ h₁ hp₁
      have k₂ := z.inj.mi_inj.mi_memval _ _ _ _ h₂ hp₂
      rw [Int.add_zero, hagree.contents c o (alive hp) (.inr hn)] at k₁
      rw [Int.add_zero, hzl] at k₂
      exact memval_trans link k₁ k₂
    | some x =>
    rw [hj'₁ hjc] at h; cases h
    have hv := hr.valid hjc
    unfold merge at hp ⊢
    split at hp
    · rename_i hW
      rw [if_pos hW]
      obtain ⟨hvc, hZ, hmc⟩ := wrote hjc hW
      have hp₁ : Mem.perm u₁.left c o .Cur .Readable := (left hjc hW).mpr hp
      have h₁ := u₁.inj.mi_inj.mi_memval _ _ _ _ hmc hp₁
      have hp₂ : Mem.perm z.left e o .Cur .Readable := by
        rw [hzl]; simpa using Mem.perm_inject hmc u₁.inj hp₁
      have hz₂ := z.inj.mi_inj.mi_memval _ _ _ _ (hown hv) hp₂
      rw [Int.add_zero, hzl] at hz₂
      rw [Int.add_zero, hagree.contents c o (alive hp) (.inl (.inr hZ))] at h₁
      exact memval_trans link h₁ hz₂
    · rename_i hW
      rw [if_neg hW]
      have hp₂ : Mem.perm z.left e o .Cur .Readable := (stay hjc hW).mpr (hr.perm hjc hp)
      have hz₂ := z.inj.mi_inj.mi_memval _ _ _ _ (hown hv) hp₂
      rw [Int.add_zero, hzl] at hz₂
      have he : contents u₁.right e o = contents (clean m) e o := congrArg Cell.val (rest hjc hW)
      change memval_inject z.map (contents u₁.right e o) (contents z.right e o) at hz₂
      rw [he, clean_contents] at hz₂
      have hs := hr.read hjc hp
      revert hs hz₂
      generalize (σ c o).val = x
      generalize contents m e o = y
      generalize contents z.right e o = y'
      intro hz₂ hs
      cases hs with
      | undef => constructor
      | byte => cases hz₂; constructor
      | frag v₁ v₂ q n hv =>
        cases hz₂ with
        | frag _ v₃ _ _ hv' =>
          refine .frag _ _ _ _ ?_
          cases hv with
          | inject_ptr d p d' p' q hd he =>
            have hvd := hr.valid hd
            rw [tidy_valid hvd] at hv'
            cases hv' with
            | inject_ptr _ _ e p₂ q' hd' he' =>
              rw [hown hvd] at hd'
              cases hd'
              exact .inject_ptr _ _ _ _ _ (hj'₁ hd) (by rw [he', he, add_zero])
          | val_inject_undef => constructor
          | _ => cases hv'; constructor

/-! ## Calls that update slots

Two facts about a typed call and the slots that it only updates. They are
all that the order proof takes from the typed semantics about updates. On
this branch the logs have no updates, and both hold for that reason. -/

/-- A call moves the integers in the slots that it only updates. -/
theorem call_shifts {calm : Calm} (hX : X.Local calm) (hp : Flat code)
    (hc : callWith X N Λ code n b t vs m = some (v, L₁, Z)) : Shifts m L₁ Z :=
  (local_past (callWith_local hX hp n b t vs) hc).shifts fun _ => Upd.never

/-- The call when the caller has other integers in the slots that the call
    only updates: the typed run from a memory with these integers gives the
    same value and log, and leaves the integers moved alike. The cells after
    it are compared as far as a memory shows them: the permissions, and the
    contents that can be read. -/
theorem call_bumped {calm : Calm} (_hX : X.Local calm) (_hp : Flat code) {σ' : Cells} (hu : w ≤ u)
    (hc : callWith X N Λ code n b t vs u.left = some (v, L₁, Z))
    (hσ : ∀ c i, valid_block u.left c → Reads Z c i ∨ Sets Z c i → σ c i = view u.left c i)
    (_hn : ∀ r, Ups u.left Z r → ∃ d, On r σ (bump r d (view u.left)) ∧
      (d = 0 ∨ Clean (Rd u.left L₁ Z) (Ups u.left Z) r))
    (C : Carried (view u.left) (view L₁) σ σ' (Rd u.left L₁ Z) (Wr u.left L₁ Z) (Ups u.left Z)) :
    ∃ (u' : World) (L : Mem), u'.map = u.map ∧ w ≤ u' ∧
      callWith X N Λ code n b t vs u'.left = some (v, L, Z) ∧
      (∀ c i, valid_block u'.left c → Touches Z c i → σ c i = view u'.left c i) ∧
      (∀ c, valid_block u'.left c ↔ valid_block u.left c) ∧ (∀ c, valid_block L c ↔ valid_block L₁ c) ∧
      ∀ c i, Wr u.left L₁ Z c i → (σ' c i).perm = (view L c i).perm ∧ (σ' c i).all = (view L c i).all ∧
        ((view L c i).may .Cur .Readable → (σ' c i).val = (view L c i).val) := by
  refine ⟨u, L₁, rfl, hu, hc, fun c i hv ht => ?_, fun _ => Iff.rfl, fun _ => Iff.rfl, fun c i hw => ?_⟩
  · rcases ht with ht | ht
    · exact hσ c i hv (.inl ht)
    · rcases writes_cases ht with ht | ⟨r, hr, _⟩
      · exact hσ c i hv (.inr ht)
      · exact absurd hr Upd.never
  · rw [C.same c i hw fun ⟨r, hr, _⟩ => Upd.never hr.2]
    exact ⟨rfl, rfl, fun _ => rfl⟩

end

end LCC.Cfrontend.C2CProof.Objects
