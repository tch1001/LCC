/-
  Memories with other integers in some slots. `poke` replaces bytes,
  whatever the permissions are. `shift` moves the integer of a slot, and
  `cover` copies the integers of some slots to their images in another
  memory. The order proof needs them where two operands update the same
  slot: one of them starts from the integer that the other one leaves.
-/
import LCC.Cfrontend.C2CObjectCells

namespace LCC.Cfrontend.C2CProof.Objects

/-- The memory with the bytes `vs` from the offset `lo` of the block `b`. -/
def poke (m : Mem) (b : Block) (lo : Int) (vs : List Memval) : Mem where
  mem_contents := PMap.set b (Mem.setN vs lo (PMap.get b m.mem_contents)) m.mem_contents
  mem_access := m.mem_access
  nextblock := m.nextblock
  access_max := m.access_max
  nextblock_noaccess := m.nextblock_noaccess
  contents_default b0 := by
    rw [PMap.gsspec]
    by_cases hb : b0 = b
    · simp only [if_pos hb]
      rw [Mem.setN_default]
      exact m.contents_default b
    · simp only [if_neg hb]
      exact m.contents_default b0

theorem view_poke (m : Mem) (b : Block) (lo : Int) (vs : List Memval) :
    view (poke m b lo vs) = put (view m) b lo vs := view_put rfl rfl

theorem contents_poke (m : Mem) (b : Block) (lo : Int) (vs : List Memval) (c : Block) (i : Int) :
    contents (poke m b lo vs) c i =
      if c = b ∧ lo ≤ i ∧ i < lo + vs.length then vs.getD (i - lo).toNat .Undef else contents m c i := by
  have := congrArg Cell.val (congrFun (congrFun (view_poke m b lo vs) c) i)
  simp only [put] at this
  split at this <;> rename_i h
  · rw [if_pos h]; exact this
  · rw [if_neg h]; exact this

/-- The bytes of an integer. -/
theorem slot_byte {n : Nat} {lo o : Int} {c : Int → Memval} {bs : List Byte}
    (h : proj_bytes (bytes n lo c) = some bs) (h₁ : lo ≤ o) (h₂ : o < lo + n) : ∃ x, c o = .Byte x := by
  have e := inj_proj_bytes _ _ h
  have hk : (o - lo).toNat < n := by omega
  have := bytes_getD n lo c (o - lo).toNat hk
  rw [e, show lo + ((o - lo).toNat : Int) = o by omega] at this
  have hl : (o - lo).toNat < (inj_bytes bs).length := by rw [← e, bytes_length]; exact hk
  have hl' : (o - lo).toNat < bs.length := by simpa [inj_bytes] using hl
  rw [← this]
  unfold inj_bytes
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hl']
  exact ⟨_, rfl⟩

/-- The memory with the integer of a slot moved by `d`. -/
def shift (r : Slot) (d : Int) (m : Mem) : Mem :=
  match proj_bytes (bytes r.n r.lo (contents m r.b)) with
  | some bs => poke m r.b r.lo (inj_bytes (encode_int r.n (decode_int bs + d)))
  | none => m

theorem view_shift (r : Slot) (d : Int) (m : Mem) : view (shift r d m) = bump r d (view m) := by
  unfold shift bump
  change _ = match proj_bytes (bytes r.n r.lo (contents m r.b)) with | some bs => _ | none => _
  cases proj_bytes (bytes r.n r.lo (contents m r.b)) with
  | none => rfl
  | some bs => exact view_poke ..

theorem shift_access (r : Slot) (d : Int) (m : Mem) : (shift r d m).mem_access = m.mem_access := by
  unfold shift; split <;> rfl

theorem shift_next (r : Slot) (d : Int) (m : Mem) : (shift r d m).nextblock = m.nextblock := by
  unfold shift; split <;> rfl

/-- A slot that holds no integer after a move held none before it. -/
theorem On.none {r : Slot} {σ τ : Cells} {d : Int} (h : On r τ (bump r d σ))
    (hn : proj_bytes (bytes r.n r.lo (data τ r.b)) = none) : On r τ σ := by
  cases hp : proj_bytes (bytes r.n r.lo (data σ r.b)) with
  | none => rwa [bump_none hp] at h
  | some bs =>
    rw [h.listed, bump_bytes hp, proj_inj_bytes] at hn
    contradiction

/-- The memory `M` with the integers that the slots of `l` have in `m`,
    at the places where `f` maps them. -/
def cover (f : Val.Meminj) (m : Mem) : List Slot → Mem → Mem
  | [], M => M
  | r :: l, M => cover f m l (match f r.b, proj_bytes (bytes r.n r.lo (contents m r.b)) with
      | some (b', _), some bs => poke M b' r.lo (inj_bytes bs)
      | _, _ => M)

variable {f : Val.Meminj} {m : Mem}

theorem cover_access : ∀ (l : List Slot) (M : Mem), (cover f m l M).mem_access = M.mem_access
  | [], _ => rfl
  | r :: l, M => by
    rw [cover, cover_access l]
    split <;> rfl

theorem cover_next : ∀ (l : List Slot) (M : Mem), (cover f m l M).nextblock = M.nextblock
  | [], _ => rfl
  | r :: l, M => by
    rw [cover, cover_next l]
    split <;> rfl

/-- A byte that all slots at this place agree on. -/
theorem cover_keep {b' : Block} {o : Int} {x : Memval} : ∀ (l : List Slot) (M : Mem),
    (∀ r ∈ l, ∀ δ bs, f r.b = some (b', δ) → proj_bytes (bytes r.n r.lo (contents m r.b)) = some bs →
      r.lo ≤ o → o < r.lo + r.n → contents m r.b o = x) →
    contents M b' o = x → contents (cover f m l M) b' o = x
  | [], _, _, h => h
  | r :: l, M, hl, h => by
    rw [cover]
    refine cover_keep l _ (fun q hq => hl q (List.mem_cons_of_mem _ hq)) ?_
    split
    · rename_i c δ bs hf hp
      rw [contents_poke]
      split
      · rename_i hc
        have e := inj_proj_bytes _ _ hp
        have hn : (inj_bytes bs).length = r.n := by rw [← e, bytes_length]
        rw [hn] at hc
        rw [← hl r (List.mem_cons_self ..) δ bs (hc.1 ▸ hf) hp hc.2.1 hc.2.2, ← e,
          bytes_getD _ _ _ _ (by omega)]
        congr 1; omega
      · exact h
    · exact h

/-- The image of a slot has its integer. -/
theorem cover_at (hf : ∀ {b c b' d e}, f b = some (b', d) → f c = some (b', e) → b = c) {r : Slot} {b' : Block}
    {δ : Int} {bs : List Byte} {o : Int} (hb : f r.b = some (b', δ))
    (hp : proj_bytes (bytes r.n r.lo (contents m r.b)) = some bs) (h₁ : r.lo ≤ o) (h₂ : o < r.lo + r.n) :
    ∀ (l : List Slot) (M : Mem), r ∈ l → contents (cover f m l M) b' o = contents m r.b o
  | q :: l, M, hr => by
    by_cases hm : r ∈ l
    · rw [cover]; exact cover_at hf hb hp h₁ h₂ l _ hm
    · have : r = q := (List.mem_cons.mp hr).resolve_right hm
      subst this
      rw [cover]
      refine cover_keep l _ (fun q _ δ' _ hq _ _ _ => by rw [hf hq hb]) ?_
      rw [hb, hp]
      have e := inj_proj_bytes _ _ hp
      have hn : (inj_bytes bs).length = r.n := by rw [← e, bytes_length]
      rw [contents_poke, if_pos ⟨rfl, h₁, by rw [hn]; exact h₂⟩, ← e, bytes_getD _ _ _ _ (by omega)]
      congr 1; omega

end LCC.Cfrontend.C2CProof.Objects
