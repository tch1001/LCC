/- Blocks which `malloc` makes and `free` ends. The machine reserves a region
   for each block. The header, with the size of the block, exists in the
   expanded Asm only. A block keeps its address when it ends, but no size. -/
import LCC.X86.Binary.Calls.Helper

namespace LCC.Binary.Calls

open Asm AsmexpandProof
open AsmexpandProof.Open (outcome)

/-- m' has one more block, of n bytes after a header. -/
structure Added (m m' : LCC.Mem) (n : Nat) : Prop where
  cells : ∀ b o, b ≠ m.nextblock → cell m' b o = cell m b o
  perms : ∀ b o k p, b ≠ m.nextblock → (Mem.perm m' b o k p ↔ Mem.perm m b o k p)
  inside : ∀ o k p, Mem.perm m' m.nextblock o k p → -8 ≤ o ∧ o < n
  blank : ∀ o, 0 ≤ o → cell m' m.nextblock o = .Undef
  header : ∀ o, -8 ≤ o → o < 0 → HeaderCell n o (cell m' m.nextblock o)
  begun : Mem.perm m' m.nextblock (-8) .Cur .Nonempty
  next : m'.nextblock = m.nextblock.succ

/-- m' is m without this block of n bytes and its header. -/
structure Dropped (m m' : LCC.Mem) (b : LCC.Block) (n : Nat) : Prop where
  cells : ∀ b o, cell m' b o = cell m b o
  perms : ∀ b' o k p, b' ≠ b → (Mem.perm m' b' o k p ↔ Mem.perm m b' o k p)
  fewer : ∀ o k p, Mem.perm m' b o k p → Mem.perm m b o k p
  gone : ∀ o k p, Mem.perm m' b o k p → o < -8 ∨ n ≤ o
  next : m'.nextblock = m.nextblock

theorem store_put {ch m b o v m'} (h : Mem.store ch m b o v = some m') : Put m b o (encode_val ch v) m' :=
  storebytes_put (Mem.store_storebytes _ _ _ _ _ _ h)

theorem allocate_inv {vs m v m'} (h : Open.allocate vs m = some (v,m')) :
    ∃ n : Int64, vs = [.Vlong n] ∧ v = .Vptr m.nextblock POfs.zero ∧ Added m m' n.toNat := by
  unfold Open.allocate at h
  split at h <;> try contradiction
  next n =>
  obtain ⟨m₂,hs,h⟩ := Option.map_eq_some_iff.mp h
  cases h
  rcases ha : Mem.alloc m (-8) (n.toNat : Int) with ⟨m₁,b⟩
  rw [ha] at hs
  dsimp only at hs ⊢
  have hb := Mem.alloc_result _ _ _ _ _ ha
  subst hb
  have put := store_put hs
  have len : ((encode_val Mptr (.Vlong n)).length : Int) = 8 := encode_length
  refine ⟨n,rfl,rfl,fun b o hb => ?_,fun b o k p hb => ?_,fun o k p h => ?_,fun o ho => ?_,fun o lo hi => ?_,?_,?_⟩
  · rw [put.old _ _ (.inl hb)]
    unfold cell
    rw [Mem.alloc_contents _ _ _ _ _ ha, PMap.gso _ _ _ _ hb]
  · rw [put.perm]
    exact ⟨fun h => Mem.perm_alloc_4 _ _ _ _ _ ha _ _ _ _ h hb,Mem.perm_alloc_1 _ _ _ _ _ ha _ _ _ _⟩
  · exact Mem.perm_alloc_3 _ _ _ _ _ ha o k p (put.perm.mp h)
  · rw [put.old _ _ (.inr (.inr (by omega)))]
    unfold cell
    rw [Mem.alloc_contents _ _ _ _ _ ha, PMap.gss]
    rfl
  · refine ⟨lo,?_⟩
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have hk : (o+8).toNat < (encode_val Mptr (.Vlong n)).length := by omega
    have := put.new (o+8).toNat _ (List.getElem?_eq_getElem hk)
    rw [show (-8 : Int) + ((o+8).toNat : Nat) = o by omega] at this
    rw [this, List.getElem?_eq_getElem hk]
  · exact put.perm.mpr (Mem.perm_implies _ _ _ _ _ _ (Mem.perm_alloc_2 _ _ _ _ _ ha _ _ (by omega)) (.perm_any_N _))
  · rw [Mem.nextblock_store _ _ _ _ _ _ hs, Mem.nextblock_alloc _ _ _ _ _ ha]

/-- The size in a header, from its cells. -/
theorem header_load {m b n} {k : Int64} (small : n < 2^64)
    (h : ∀ o, o < 0 → Mem.perm m b o .Cur .Nonempty → HeaderCell n o (cell m b o))
    (hl : Mem.load Mptr m b (-8) = some (.Vlong k)) : k.toNat = n := by
  have access := Mem.load_valid_access _ _ _ _ _ hl
  have hv := Mem.load_result _ _ _ _ _ hl
  have hz : size_chunk Mptr = 8 := rfl
  have hs : size_chunk_nat Mptr = 8 := rfl
  have cells : Mem.getN (size_chunk_nat Mptr) (-8) (PMap.get b m.mem_contents) =
      encode_val Mptr (.Vlong (BitVec.ofNat 64 n)) := by
    apply List.ext_getElem?
    intro i
    by_cases hi : i < 8
    · rw [getN_get (by rw [hs]; exact hi)]
      have := (h (-8 + i) (by omega) (Mem.perm_implies _ _ _ _ _ _ (access.1 _ (by omega)) (.perm_any_N _))).2
      rw [show (-8 + (i : Int) + 8).toNat = i by omega] at this
      exact this.symm
    · rw [List.getElem?_eq_none (by rw [Mem.getN_length, hs]; omega),
        List.getElem?_eq_none (by rw [encode_val_length, hs]; omega)]
  rw [cells] at hv
  have hr : decode_val Mptr (encode_val Mptr (.Vlong (BitVec.ofNat 64 n))) = .Vlong (BitVec.ofNat 64 n) :=
    decode_encode_val_general (.Vlong (BitVec.ofNat 64 n)) Mptr Mptr
  rw [hr] at hv
  injection hv with hv
  rw [hv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]

theorem release_inv {vs m v m'} (h : Open.release vs m = some (v,m')) :
    v = .Vundef ∧ (vs = [.Vlong 0] ∧ m' = m ∨ ∃ b n, vs = [.Vptr b POfs.zero] ∧
      Mem.load Mptr m b (-8) = some (.Vlong n) ∧ Mem.perm m b (-8) .Cur .Nonempty ∧ Dropped m m' b n.toNat) := by
  unfold Open.release at h
  split at h <;> try contradiction
  · split at h <;> cases h
    next hn => subst hn; exact ⟨rfl,.inl ⟨rfl,rfl⟩⟩
  · next b o =>
    split at h <;> try contradiction
    next ho =>
    subst ho
    split at h <;> try contradiction
    next n hl =>
    obtain ⟨m₂,hf,h⟩ := Option.map_eq_some_iff.mp h
    cases h
    refine ⟨rfl,.inr ⟨b,n,rfl,hl,?_,?_⟩⟩
    · exact Mem.perm_implies _ _ _ _ _ _ ((Mem.load_valid_access _ _ _ _ _ hl).1 _ ⟨Int.le_refl _,by decide⟩) (.perm_any_N _)
    · refine ⟨fun b' o => ?_,fun b' o k p hb => ?_,fun o k p h => ?_,fun o k p h => ?_,Mem.nextblock_free _ _ _ _ _ hf⟩
      · unfold cell
        rw [Mem.free_contents _ _ _ _ _ hf]
      · exact ⟨Mem.perm_free_3 _ _ _ _ _ hf _ _ _ _,Mem.perm_free_1 _ _ _ _ _ hf _ _ _ _ (.inl hb)⟩
      · exact Mem.perm_free_3 _ _ _ _ _ hf _ _ _ _ h
      · have : ¬ (-8 ≤ o ∧ o < (n.toNat : Int)) := fun hin => Mem.perm_free_2 _ _ _ _ _ hf o k p hin h
        omega

/-! ## Correspondence -/

theorem Added.forget {m m' n b lost} (h : Added m m' n) (hb : b ≠ m.nextblock) :
    Added (AsmexpandProof.forget b lost m) (AsmexpandProof.forget b lost m') n := by
  have same : ∀ {m : LCC.Mem} {b' o}, b' ≠ b → cell (AsmexpandProof.forget b lost m) b' o = cell m b' o := by
    intro m b' o hb'
    unfold cell
    rw [forget_get, if_neg fun h => hb' h.1]
  refine ⟨fun b' o hn => ?_,h.perms,h.inside,fun o lo => ?_,fun o lo hi => ?_,h.begun,h.next⟩
  · have := h.cells b' o hn
    unfold cell at this ⊢
    rw [forget_get, forget_get, this]
  · exact (same (Ne.symm hb)).trans (h.blank o lo)
  · change HeaderCell n o (cell (AsmexpandProof.forget b lost m') m.nextblock o)
    rw [same (Ne.symm hb)]
    exact h.header o lo hi

theorem Dropped.forget {m m' n b b' lost} (h : Dropped m m' b' n) :
    Dropped (AsmexpandProof.forget b lost m) (AsmexpandProof.forget b lost m') b' n := by
  refine ⟨fun b' o => ?_,h.perms,h.fewer,h.gone,h.next⟩
  have := h.cells b' o
  unfold cell at this ⊢
  rw [forget_get, forget_get, this]

theorem MemRel.added {w m m' mm n} (h : MemRel w m mm) (add : Added m m' n) (hs : w.stk ≠ m.nextblock) :
    MemRel w m' mm := by
  refine ⟨fun b o p hp live => ?_,fun o ho => by rw [add.cells _ _ hs]; exact h.fresh o ho⟩
  by_cases hb : b = m.nextblock
  · subst hb
    unfold World.addr at hp
    rw [if_neg (Ne.symm hs)] at hp
    obtain ⟨_,_,_,lo,_⟩ := World.data_some hp
    rw [add.blank o lo]
    trivial
  · rw [add.cells _ _ hb]
    exact h.cells _ _ _ hp fun hs => (add.perms _ _ _ _ hb).mp (live hs)

/-- The region of the new block has no address of a byte in use. -/
theorem Data.added {w m m' mm a n} (h : Data w m mm) (add : Added m m' n) (hp : w.place m.nextblock = some (a,n))
    (hc : w.code m.nextblock = none) (hj : w.joined m.nextblock = false)
    (apart : ∀ b a' n' (o : Nat), b ≠ m.nextblock → w.place b = some (a',n') → Mem.perm m b o .Cur .Nonempty →
      a' + o < a ∨ a + n ≤ a' + o) : Data w m' mm := by
  have only : ∀ {b o k p}, Mem.perm m' b o k p → b ≠ m.nextblock → Mem.perm m b o k p := fun h hb =>
    (add.perms _ _ _ _ hb).mp h
  refine ⟨fun b a' n' hb o k p hq => ?_,fun b a' n' hb i hq => ?_,fun b b' a₁ n₁ a₂ n₂ o o' h1 h2 hne hj' lo lo' hq hq' => ?_,
    fun b hb o k p hq => ?_,fun hf b hb hs o k p hq => ?_,fun b hb o k hq => ?_,fun b a' n' hb o lo hq => ?_,
    fun b h1 h2 => ?_⟩
  · by_cases e : b = m.nextblock
    · subst e
      cases hp.symm.trans hb
      exact (add.inside _ _ _ hq).2
    · exact h.bounded _ _ _ hb _ _ _ (only hq e)
  · by_cases e : b = m.nextblock
    · subst e
      rw [add.blank _ (Int.natCast_nonneg _)]
      exact ⟨trivial,trivial⟩
    · rw [add.cells _ _ e]
      exact h.clean _ _ _ hb i (only hq e)
  · by_cases e : b = m.nextblock <;> by_cases e' : b' = m.nextblock
    · exact absurd (e.trans e'.symm) hne
    · subst e
      cases hp.symm.trans h1
      have := (add.inside _ _ _ hq).2
      have := apart b' _ _ o'.toNat e' h2 (by rw [Int.toNat_of_nonneg lo']; exact only hq' e')
      omega
    · subst e'
      cases hp.symm.trans h2
      have := (add.inside _ _ _ hq').2
      have := apart b _ _ o.toNat e h1 (by rw [Int.toNat_of_nonneg lo]; exact only hq e)
      omega
    · exact h.single _ _ _ _ _ _ _ _ h1 h2 hne hj' lo lo' (only hq e) (only hq' e')
  · have e : b ≠ m.nextblock := by rintro rfl; rw [hc] at hb; exact nomatch hb
    exact h.inert _ hb _ _ _ (only hq e)
  · have e : b ≠ m.nextblock := by rintro rfl; rw [hp] at hb; exact nomatch hb
    exact h.rest hf _ hb hs _ _ _ (only hq e)
  · have e : b ≠ m.nextblock := by rintro rfl; rw [hj] at hb; exact nomatch hb
    exact h.frozen _ hb _ _ (only hq e)
  · by_cases e : b = m.nextblock
    · subst e
      cases hp.symm.trans hb
      exact add.header _ (add.inside _ _ _ hq).1 lo
    · rw [add.cells _ _ e]
      exact h.header _ _ _ hb _ lo (only hq e)
  · rw [add.next] at h2
    rcases Pos.lt_succ_inv h2 with h2 | rfl
    · exact h.made b h1 h2
    · rw [hp]; rfl

theorem Dropped.perm {m m' b n} (h : Dropped m m' b n) {b' o k p} (hp : Mem.perm m' b' o k p) : Mem.perm m b' o k p := by
  by_cases e : b' = b
  · subst e; exact h.fewer _ _ _ hp
  · exact (h.perms _ _ _ _ e).mp hp

theorem MemRel.dropped {w m m' mm b n} (h : MemRel w m mm) (d : Dropped m m' b n) : MemRel w m' mm :=
  ⟨fun b o p hp live => by rw [d.cells]; exact h.cells _ _ _ hp fun hs => d.perm (live hs),
    fun o ho => by rw [d.cells]; exact h.fresh o ho⟩

theorem Data.dropped {w m m' mm b n} (h : Data w m mm) (d : Dropped m m' b n) : Data w m' mm :=
  ⟨fun b a n hb o k p hq => h.bounded _ _ _ hb _ _ _ (d.perm hq),
    fun b a n hb i hq => by rw [d.cells]; exact h.clean _ _ _ hb _ (d.perm hq),
    fun _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 => h.single _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 (d.perm h7) (d.perm h8),
    fun b hb o k p hq => h.inert _ hb _ _ _ (d.perm hq),fun hf b hb hs o k p hq => h.rest hf _ hb hs _ _ _ (d.perm hq),
    fun b hb o k hq => h.frozen _ hb _ _ (d.perm hq),
    fun b a n hb o lo hq => by rw [d.cells]; exact h.header _ _ _ hb _ lo (d.perm hq),
    fun b h1 h2 => h.made b h1 (d.next ▸ h2)⟩

/-! ## The size of a block that has ended -/

/-- Other places for data. -/
def World.move (w : World) (p : LCC.Block → Option (Nat × Nat)) : World := { w with place := p }

/-- Some blocks without contents have lost their size. -/
def Shrunk (w : World) (m : LCC.Mem) (p : LCC.Block → Option (Nat × Nat)) : Prop :=
  ∀ b, p b = w.place b ∨ ∃ a n, w.place b = some (a,n) ∧ p b = some (a,0) ∧ ∀ o k q, Mem.perm m b o k q → o < -8

section Move
variable {w : World} {m : LCC.Mem} {p : LCC.Block → Option (Nat × Nat)}

theorem Shrunk.first (h : Shrunk w m p) (b : LCC.Block) : (p b).map Prod.fst = (w.place b).map Prod.fst := by
  rcases h b with h | ⟨a,n,h1,h2,_⟩
  · rw [h]
  · rw [h1, h2]; rfl

theorem Shrunk.present (h : Shrunk w m p) (b : LCC.Block) : (p b).isSome = (w.place b).isSome := by
  have := congrArg Option.isSome (h.first b)
  simpa only [Option.isSome_map] using this

theorem Shrunk.origin (h : Shrunk w m p) (b : LCC.Block) : (w.move p).origin b = w.origin b := by
  unfold World.origin
  change (if b = w.stk then _ else (p b).map _) = _
  split
  · rfl
  · have := congrArg (Option.map (BitVec.ofNat 64)) (h.first b)
    simpa only [Option.map_map, Function.comp_def] using this

theorem Shrunk.wide (h : Shrunk w m p) (b : LCC.Block) : (w.move p).wide.origin b = w.wide.origin b := by
  unfold World.origin
  change (if b = w.stk then _ else ((p b).or _).map _) = if b = w.stk then _ else ((w.place b).or _).map _
  split
  · rfl
  · rcases h b with h | ⟨a,n,h1,h2,_⟩
    · rw [h]; rfl
    · rw [h1, h2]; rfl

private theorem rel_same {w w' : World} (h : ∀ b, w'.origin b = w.origin b) : Rel w' = Rel w := by
  funext v x
  cases v with
  | Vptr b o => simp only [Rel, h]
  | _ => rfl

theorem Shrunk.rel (h : Shrunk w m p) : Rel (w.move p) = Rel w := rel_same h.origin

theorem Shrunk.known (h : Shrunk w m p) : Known (w.move p) = Known w := by
  funext v
  cases v with
  | Vptr b o =>
    change ((p b).isSome = true ∨ _) = _
    rw [h.present]
    rfl
  | _ => rfl

theorem Shrunk.clean (h : Shrunk w m p) : Clean (w.move p) = Clean w := by
  funext v x
  unfold Clean
  rw [h.known, rel_same h.wide]

private theorem mrel_same {w w' : World} (h : Rel w' = Rel w) : MRel w' = MRel w := by
  funext c y
  cases c with
  | Fragment v q k => cases q <;> simp only [MRel, h]
  | _ => rfl

theorem Shrunk.cell (h : Shrunk w m p) : CleanCell (w.move p) = CleanCell w := by
  funext c y
  unfold CleanCell
  rw [mrel_same (rel_same h.wide)]
  cases c with
  | Fragment v q k =>
    change (Known (w.move p) v ∧ _) = _
    rw [h.known]
    rfl
  | _ => rfl

theorem Shrunk.addr (h : Shrunk w m p) {b o x} (hx : (w.move p).addr b o = some x) : w.addr b o = some x := by
  unfold World.addr at hx ⊢
  change (if b = w.stk then _ else _) = _ at hx
  split
  · next hs => rw [if_pos hs] at hx; exact hx
  · next hs =>
    rw [if_neg hs] at hx
    obtain ⟨a,n,hp,lo,hi,rfl⟩ := World.data_some hx
    rcases h b with h | ⟨_,_,_,h2,_⟩
    · unfold World.data
      rw [show w.place b = some (a,n) from h.symm.trans hp]
      dsimp only
      rw [if_pos ⟨lo,hi⟩]
    · cases h2.symm.trans hp
      omega

theorem Shrunk.mem (h : Shrunk w m p) {mm} (hm : MemRel w m mm) : MemRel (w.move p) m mm :=
  ⟨fun b o x hx live => by rw [mrel_same h.rel]; exact hm.cells _ _ _ (h.addr hx) live,hm.fresh⟩

theorem Shrunk.data (h : Shrunk w m p) {mm} (hd : Data w m mm) : Data (w.move p) m mm := by
  have old : ∀ {b a n o k q}, p b = some (a,n) → Mem.perm m b o k q → (0 ≤ o ∨ -8 ≤ o) → w.place b = some (a,n) := by
    intro b a n o k q hp hq lo
    rcases h b with h | ⟨_,_,_,_,h3⟩
    · exact h.symm.trans hp
    · have := h3 _ _ _ hq
      omega
  refine ⟨fun b a n hp o k q hq => ?_,fun b a n hp i hq => ?_,fun b b' a n a' n' o o' h1 h2 h3 h4 h5 h6 h7 h8 => ?_,
    hd.inert,fun hf b hb hs o k q hq => ?_,hd.frozen,fun b a n hp o lo hq => ?_,
    fun b h1 h2 => (h.present b).trans (hd.made b h1 h2)⟩
  · by_cases lo : 0 ≤ o
    · exact hd.bounded _ _ _ (old hp hq (.inl lo)) _ _ _ hq
    · omega
  · rw [h.cell]
    exact hd.clean _ _ _ (old hp hq (.inl (Int.natCast_nonneg _))) _ hq
  · exact hd.single _ _ _ _ _ _ _ _ (old h1 h7 (.inl h5)) (old h2 h8 (.inl h6)) h3 h4 h5 h6 h7 h8
  · refine hd.rest hf b ?_ hs _ _ _ hq
    have := h.present b
    rw [show p b = none from hb] at this
    exact Option.isNone_iff_eq_none.mp (by rw [← Option.not_isSome, ← this]; rfl)
  · rcases h b with e | ⟨a',n',h1,h2,h3⟩
    · exact hd.header _ _ _ (e.symm.trans hp) _ lo hq
    · have := (hd.header _ _ _ h1 _ lo hq).1
      have := h3 _ _ _ hq
      omega

end Move

def Env.move (E : Env) (p : LCC.Block → Option (Nat × Nat)) : Env := { E with w := E.w.move p }

theorem Frame.move {E : Env} {m m' mm A e cs p} (h : Frame E m mm A e cs) (hp : Shrunk E.w m' p) :
    Frame (E.move p) m mm A e cs :=
  ⟨h.saved,h.value,h.slot,fun o ho => ⟨(h.spill o ho).1,by
    change ∀ i : Nat, i < 8 → CleanCell (E.w.move p) _ _
    rw [hp.cell]; exact (h.spill o ho).2⟩⟩

theorem Stack.move {E : Env} {m m' mm e cs args result p} (h : Stack E m mm e cs args result) (hp : Shrunk E.w m' p) :
    Stack (E.move p) m mm e cs args result := by
  induction h with
  | base hs => exact .base (E := E.move p) hs
  | call t l a b asm ret fr k room _ ih =>
    refine .call (E := E.move p) t l a ⟨b.link,b.plain,?_,b.short,b.stale,b.wide⟩ asm ret (fr.move hp) k room ih
    change ∀ r, _ → _ ∧ Clean (E.w.move p) _ _ ∨ _
    rw [hp.clean]
    exact b.clean

/-! ## Calls -/

theorem loadv_same {m m' : LCC.Mem} {ch b o v} (cells : ∀ x, cell m' b x = cell m b x)
    (perms : ∀ x k p, Mem.perm m b x k p → Mem.perm m' b x k p) (h : Mem.loadv ch m (.Vptr b o) = some v) :
    Mem.loadv ch m' (.Vptr b o) = some v := by
  obtain ⟨ha,hv⟩ := loadv_inv h
  have ha' : Mem.valid_access m' ch b (POfs.unsigned o) .Readable := ⟨fun x hx => perms _ _ _ (ha.1 x hx),ha.2⟩
  have hg : Mem.getN (size_chunk_nat ch) (POfs.unsigned o) (PMap.get b m'.mem_contents) =
      Mem.getN (size_chunk_nat ch) (POfs.unsigned o) (PMap.get b m.mem_contents) :=
    Mem.getN_exten _ _ _ _ fun i _ => cells i
  unfold Mem.loadv at h ⊢
  dsimp only at h ⊢
  unfold Mem.load
  split at h <;> try contradiction
  next hb => rw [if_pos hb, if_pos ha', hg, ← hv]

theorem Above.same {E : Env} {m m₁ m₂ : LCC.Mem} {mm mm' e} (h : Above E m m₁ mm mm' e)
    (cells : ∀ x, cell m₂ E.w.stk x = cell m₁ E.w.stk x)
    (perms : ∀ x k p, Mem.perm m₁ E.w.stk x k p → Mem.perm m₂ E.w.stk x k p) : Above E m m₂ mm mm' e :=
  ⟨fun ch j v h1 h2 h3 h4 => loadv_same cells perms (h.asm ch j v h1 h2 h3 h4),h.bytes,
    fun o h1 h2 => (cells o).trans (h.cells o h1 h2)⟩

/-- `malloc` returns the address of a new region. -/
theorem Entered.provided {E : Env} {ge : genv} (good : E.Good ge) {rs m m' s e cs v ra t a y}
    (h : Entered E rs m s e cs 0 y) (wide : y.short = false) (one : Open.allocate [rs (.IR .RDI)] m = some (v,m'))
    (top : Mem.loadv Mptr m (.Vptr E.w.stk (ofs (e : Int))) = some ra)
    (place : E.w.place m.nextblock = some (a,(s.regs 7).toNat)) (hs : E.w.stk ≠ m.nextblock)
    (hc : E.w.code m.nextblock = none) (hj : E.w.joined m.nextblock = false)
    (apart : ∀ b a' n' (o : Nat), b ≠ m.nextblock → E.w.place b = some (a',n') → Mem.perm m b o .Cur .Nonempty →
      a' + o < a ∨ a + (s.regs 7).toNat ≤ a' + o)
    (res : t.regs 0 = BitVec.ofNat 64 a)
    (rip : t.rip = BitVec.ofNat 64 (read s.mem (s.regs rsp).toNat 8))
    (sp : t.regs rsp = s.regs rsp + 8) (kept : ∀ r ∈ callee, t.regs r = s.regs r)
    (region : ∀ a, E.w.top - e ≤ a → a < E.w.top + 8 → t.mem a = s.mem a)
    (data : ∀ b a n (i : Nat), E.w.place b = some (a,n) → Mem.perm m b i .Cur .Nonempty → t.mem (a+i) = s.mem (a+i))
    (good' : (E.renew t.mem).Good ge) :
    Arrives (E.renew t.mem) (Open.resumed (outcome (ef_sig .EF_malloc)) v ra E.w.stk (ofs (e : Int)) rs m') t := by
  obtain ⟨h1,h2,h3⟩ := call_memory good.fits h.low h.mem h.data region data
  obtain ⟨n,hn,rfl,add⟩ := allocate_inv one
  have hn : rs (.IR .RDI) = .Vlong n := (List.cons.inj hn).1
  have hr := h.regs .RDI
  rw [hn] at hr
  have hr : s.regs 7 = n := hr
  rw [hr] at place apart
  have add := add.forget (lost := Lost e) hs
  have clean : Clean E.w (.Vptr m.nextblock POfs.zero) (result (ef_sig .EF_malloc) t) := by
    refine ⟨.inl ?_,?_⟩
    · rw [place]; rfl
    · intro x hx
      unfold World.origin at hx
      change (if m.nextblock = E.w.stk then _ else ((E.w.place _).or _).map _) = _ at hx
      rw [if_neg (Ne.symm hs), place] at hx
      cases hx
      rw [show result (ef_sig .EF_malloc) t = t.regs 0 from rfl, res]
      exact (BitVec.add_zero _).symm
  refine Stack.returned (E := E.renew t.mem) good' (m' := forget E.w.stk (Lost e) m') (h.stack.renew t.mem) wide h.low
    h.regs h.sp h.kept top (Above.same (E := E.renew t.mem) ⟨h3.asm,h3.bytes,h3.cells⟩ (fun x => add.cells _ _ hs)
      fun x k p hp => (add.perms _ _ _ _ hs).mpr hp) (h1.added add hs) (fun o k p hp => ?_)
    (h2.added add place hc hj apart) (fun _ _ _ => rfl) region clean.rel (fun _ => clean) rip sp kept
  · exact h.bounded o k p ((add.perms _ _ _ _ hs).mp hp)

/-- `free` returns. The rest of memory is as before in the world where the
    block has no size. -/
theorem Entered.released {E : Env} {ge : genv} (good : E.Good ge) {rs m m' s e cs ra t b n p y}
    (h : Entered E rs m s e cs 0 y) (wide : y.short = false) (drop : Dropped m m' b n) (hs : E.w.stk ≠ b) (shrunk : Shrunk E.w m' p)
    (top : Mem.loadv Mptr m (.Vptr E.w.stk (ofs (e : Int))) = some ra)
    (rip : t.rip = BitVec.ofNat 64 (read s.mem (s.regs rsp).toNat 8))
    (sp : t.regs rsp = s.regs rsp + 8) (kept : ∀ r ∈ callee, t.regs r = s.regs r)
    (region : ∀ a, E.w.top - e ≤ a → a < E.w.top + 8 → t.mem a = s.mem a)
    (data : ∀ b a n (i : Nat), p b = some (a,n) → Mem.perm m' b i .Cur .Nonempty → t.mem (a+i) = s.mem (a+i))
    (good' : ((E.move p).renew t.mem).Good ge) :
    Arrives ((E.move p).renew t.mem) (Open.resumed (outcome (ef_sig .EF_free)) .Vundef ra E.w.stk (ofs (e : Int)) rs m') t := by
  have same : ∀ {ch o v}, Mem.loadv ch m (.Vptr E.w.stk o) = some v → Mem.loadv ch m' (.Vptr E.w.stk o) = some v :=
    fun hv => loadv_same (fun x => drop.cells _ _) (fun x k q hp => (drop.perms _ _ _ _ hs).mpr hp) hv
  have stack : Stack E m' s.mem e cs 0 y :=
    h.stack.above good ⟨fun _ _ _ _ _ _ hv => same hv,fun _ _ _ => rfl,fun _ _ _ => drop.cells _ _⟩ h.low
  have bounded : Bounded m' E.w.stk := fun o k q hp => h.bounded o k q ((drop.perms _ _ _ _ hs).mp hp)
  obtain ⟨h1,h2,h3⟩ := call_memory (E := E.move p) good'.fits h.low (shrunk.mem (h.mem.dropped drop))
    (shrunk.data (h.data.dropped drop)) region data
  have regs : RegRel (E.w.move p) rs s.regs := by
    unfold RegRel
    rw [shrunk.rel]
    exact h.regs
  exact Stack.returned (E := (E.move p).renew t.mem) good' (m := m') (m' := forget E.w.stk (Lost e) m')
    ((stack.move shrunk).renew t.mem) wide h.low regs h.sp h.kept (same top) ⟨h3.asm,h3.bytes,h3.cells⟩ h1 bounded h2
    (fun _ _ _ => rfl) region trivial (fun _ => ⟨trivial,trivial⟩) rip sp kept

/-- Nothing ends when `free` is called with a null pointer. -/
theorem Dropped.refl (m : LCC.Mem) : Dropped m m m.nextblock 0 := by
  refine ⟨fun _ _ => rfl,fun _ _ _ _ _ => .rfl,fun _ _ _ h => h,fun o k p h => ?_,rfl⟩
  exact absurd (Mem.perm_valid_block _ _ _ _ _ h) (Pos.lt_irrefl _)

theorem Shrunk.refl (w : World) (m : LCC.Mem) : Shrunk w m w.place := fun _ => .inl rfl

/-! ## All blocks during an execution -/

abbrev Places := LCC.Block → Option (Nat × Nat)

/-- One more block, or another place for one. -/
def put (heap : Places) (b : LCC.Block) (x : Nat × Nat) : Places := fun b' => if b' = b then some x else heap b'

theorem put_self {heap : Places} {b x} : put heap b x b = some x := if_pos rfl
theorem put_other {heap : Places} {b x b'} (h : b' ≠ b) : put heap b x b' = heap b' := if_neg h

theorem put_inv {heap : Places} {b x b' y} (h : put heap b x b' = some y) : b' = b ∧ y = x ∨ b' ≠ b ∧ heap b' = some y := by
  unfold put at h
  split at h
  · next hb => cases h; exact .inl ⟨hb,rfl⟩
  · next hb => exact .inr ⟨hb,h⟩

def Extends (h h' : Places) : Prop := ∀ b x, h b = some x → h' b = some x

/-- `heap` has the place of each block that `malloc` has made, and H are the
    regions of those in use. -/
structure Heap (owns : Nat → Prop) (heap : Places) (H : List (Nat × Nat)) (stk : LCC.Block) (m : LCC.Mem) : Prop where
  stack : Pos.lt stk m.nextblock
  old : ∀ b x, heap b = some x → Pos.lt b m.nextblock
  known : ∀ b o k p, Pos.lt stk b → Mem.perm m b o k p → (heap b).isSome = true
  low : ∀ b o k p, o < 0 → Mem.perm m b o k p → Pos.lt stk b
  floor : ∀ b o k p, Mem.perm m b o k p → -8 ≤ o
  roof : ∀ b x o k p, heap b = some x → Mem.perm m b o k p → o < x.2
  /-- A block which has ended has no size. -/
  ended : ∀ b x, heap b = some x → x.2 = 0 ∨ ∃ o k p, Mem.perm m b o k p
  live : ∀ b x o k p, heap b = some x → Mem.perm m b o k p → x ∈ H
  apart : ∀ b b' x x' o o' k k' p p', heap b = some x → heap b' = some x' → b ≠ b' → Mem.perm m b o k p →
    Mem.perm m b' o' k' p' → x.1 ≠ x'.1
  owned : ∀ b x, heap b = some x → owns x.1 ∧ ∀ a, x.1 ≤ a → a < x.1 + x.2 → owns a

theorem Heap.held {owns heap H stk m} (h : Heap owns heap H stk m) {b a n x} (hb : heap b = some (a,n)) (lo : a ≤ x)
    (hi : x < a + n) : Held H x := by
  rcases h.ended _ _ hb with h0 | ⟨o,k,p,hp⟩
  · dsimp only at h0; omega
  · exact ⟨_,h.live _ _ _ _ _ hb hp,lo,hi⟩

/-- Other contents, in the same blocks. -/
theorem Heap.same {owns heap H stk m m'} (h : Heap owns heap H stk m) (e : footprint m' = footprint m) :
    Heap owns heap H stk m' := by
  have hn : m'.nextblock = m.nextblock := congrArg Prod.fst e
  have ha : m'.mem_access = m.mem_access := congrArg Prod.snd e
  have hp : ∀ {b o k p}, Mem.perm m' b o k p ↔ Mem.perm m b o k p := by intros; unfold Mem.perm; rw [ha]
  exact ⟨by rw [hn]; exact h.stack,by rw [hn]; exact h.old,fun _ _ _ _ hs h' => h.known _ _ _ _ hs (hp.mp h'),
    fun _ _ _ _ lo h' => h.low _ _ _ _ lo (hp.mp h'),fun _ _ _ _ h' => h.floor _ _ _ _ (hp.mp h'),
    fun _ _ _ _ _ hb h' => h.roof _ _ _ _ _ hb (hp.mp h'),
    fun _ _ hb => (h.ended _ _ hb).imp_right fun ⟨o,k,p,h'⟩ => ⟨o,k,p,hp.mpr h'⟩,
    fun _ _ _ _ _ hb h' => h.live _ _ _ _ _ hb (hp.mp h'),
    fun _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 => h.apart _ _ _ _ _ _ _ _ _ _ h1 h2 h3 (hp.mp h4) (hp.mp h5),h.owned⟩

theorem Heap.added {owns heap H stk m m' a n} (h : Heap owns heap H stk m) (add : Added m m' n)
    (new : ∀ x ∈ H, x.1 ≠ a) (own : owns a ∧ ∀ x, a ≤ x → x < a + n → owns x) :
    Heap owns (put heap m.nextblock (a,n)) ((a,n) :: H) stk m' := by
  have fresh : ∀ {b o k p}, Mem.perm m b o k p → b ≠ m.nextblock := by
    rintro b o k p hp rfl
    exact Pos.lt_irrefl _ (Mem.perm_valid_block _ _ _ _ _ hp)
  constructor
  · rw [add.next]; exact Pos.lt_trans_succ h.stack
  · intro b x hb
    rw [add.next]
    rcases put_inv hb with ⟨rfl,_⟩ | ⟨_,hb⟩
    · exact Pos.lt_succ _
    · exact Pos.lt_trans_succ (h.old _ _ hb)
  · intro b o k p hs hp
    by_cases e : b = m.nextblock
    · subst e; rw [put_self]; rfl
    · rw [put_other e]; exact h.known _ _ _ _ hs ((add.perms _ _ _ _ e).mp hp)
  · intro b o k p lo hp
    by_cases e : b = m.nextblock
    · subst e; exact h.stack
    · exact h.low _ _ _ _ lo ((add.perms _ _ _ _ e).mp hp)
  · intro b o k p hp
    by_cases e : b = m.nextblock
    · subst e; exact (add.inside _ _ _ hp).1
    · exact h.floor _ _ _ _ ((add.perms _ _ _ _ e).mp hp)
  · intro b x o k p hb hp
    rcases put_inv hb with ⟨rfl,rfl⟩ | ⟨e,hb⟩
    · exact (add.inside _ _ _ hp).2
    · exact h.roof _ _ _ _ _ hb ((add.perms _ _ _ _ e).mp hp)
  · intro b x hb
    rcases put_inv hb with ⟨rfl,rfl⟩ | ⟨e,hb⟩
    · exact .inr ⟨_,_,_,add.begun⟩
    · exact (h.ended _ _ hb).imp_right fun ⟨o,k,p,hp⟩ => ⟨o,k,p,(add.perms _ _ _ _ e).mpr hp⟩
  · intro b x o k p hb hp
    rcases put_inv hb with ⟨rfl,rfl⟩ | ⟨e,hb⟩
    · exact .head _
    · exact .tail _ (h.live _ _ _ _ _ hb ((add.perms _ _ _ _ e).mp hp))
  · intro b b' x x' o o' k k' p p' hb hb' hne hp hp'
    rcases put_inv hb with ⟨rfl,rfl⟩ | ⟨e,hb⟩ <;> rcases put_inv hb' with ⟨rfl,rfl⟩ | ⟨e',hb'⟩
    · exact absurd rfl hne
    · exact Ne.symm (new _ (h.live _ _ _ _ _ hb' ((add.perms _ _ _ _ e').mp hp')))
    · exact new _ (h.live _ _ _ _ _ hb ((add.perms _ _ _ _ e).mp hp))
    · exact h.apart _ _ _ _ _ _ _ _ _ _ hb hb' hne ((add.perms _ _ _ _ e).mp hp) ((add.perms _ _ _ _ e').mp hp')
  · intro b x hb
    rcases put_inv hb with ⟨rfl,rfl⟩ | ⟨e,hb⟩
    · exact own
    · exact h.owned _ _ hb

/-- Nothing is left of a block after `free`. -/
theorem Heap.finished {owns heap H stk m m' b a n} (h : Heap owns heap H stk m) (drop : Dropped m m' b n)
    (hb : heap b = some (a,n)) : ∀ o k p, ¬ Mem.perm m' b o k p := by
  intro o k p hp
  have := drop.gone _ _ _ hp
  have := h.floor _ _ _ _ (drop.fewer _ _ _ hp)
  have := h.roof _ _ _ _ _ hb (drop.fewer _ _ _ hp)
  dsimp only at this
  omega

theorem Heap.dropped {owns heap H stk m m' b a n} (h : Heap owns heap H stk m) (drop : Dropped m m' b n)
    (hb : heap b = some (a,n)) (use : ∃ o k p, Mem.perm m b o k p) :
    Heap owns (put heap b (a,0)) (H.filter (·.1 ≠ a)) stk m' := by
  have none := h.finished drop hb
  have stay : ∀ {b' x o k p}, b' ≠ b → heap b' = some x → Mem.perm m' b' o k p → x ∈ H.filter (·.1 ≠ a) := by
    intro b' x o k p e hx hp
    obtain ⟨_,_,_,hu⟩ := use
    refine List.mem_filter.mpr ⟨h.live _ _ _ _ _ hx (drop.perm hp),decide_eq_true ?_⟩
    exact h.apart _ _ _ _ _ _ _ _ _ _ hx hb e (drop.perm hp) hu
  constructor
  · rw [drop.next]; exact h.stack
  · intro b' x hx
    rw [drop.next]
    rcases put_inv hx with ⟨rfl,_⟩ | ⟨_,hx⟩
    · exact h.old _ _ hb
    · exact h.old _ _ hx
  · intro b' o k p hs hp
    by_cases e : b' = b
    · subst e; rw [put_self]; rfl
    · rw [put_other e]; exact h.known _ _ _ _ hs (drop.perm hp)
  · exact fun b' o k p lo hp => h.low _ _ _ _ lo (drop.perm hp)
  · exact fun b' o k p hp => h.floor _ _ _ _ (drop.perm hp)
  · intro b' x o k p hx hp
    rcases put_inv hx with ⟨rfl,rfl⟩ | ⟨e,hx⟩
    · exact (none _ _ _ hp).elim
    · exact h.roof _ _ _ _ _ hx (drop.perm hp)
  · intro b' x hx
    rcases put_inv hx with ⟨rfl,rfl⟩ | ⟨e,hx⟩
    · exact .inl rfl
    · exact (h.ended _ _ hx).imp_right fun ⟨o,k,p,hp⟩ => ⟨o,k,p,(drop.perms _ _ _ _ e).mpr hp⟩
  · intro b' x o k p hx hp
    rcases put_inv hx with ⟨rfl,rfl⟩ | ⟨e,hx⟩
    · exact (none _ _ _ hp).elim
    · exact stay e hx hp
  · intro b₁ b₂ x x' o o' k k' p p' hx hx' hne hp hp'
    rcases put_inv hx with ⟨rfl,rfl⟩ | ⟨e,hx⟩
    · exact (none _ _ _ hp).elim
    rcases put_inv hx' with ⟨rfl,rfl⟩ | ⟨e',hx'⟩
    · exact (none _ _ _ hp').elim
    exact h.apart _ _ _ _ _ _ _ _ _ _ hx hx' hne (drop.perm hp) (drop.perm hp')
  · intro b' x hx
    rcases put_inv hx with ⟨rfl,rfl⟩ | ⟨e,hx⟩
    · refine ⟨(h.owned _ _ hb).1,fun x lo hi => ?_⟩
      dsimp only at lo hi
      omega
    · exact h.owned _ _ hx

theorem Env.Room.put {E : Env} {heap : Places} (h : E.Room heap) {b a n} (new : Pos.lt E.w.stk b)
    (range : 0 < a ∧ a + n < 2^64) (apart : a + n ≤ E.w.top - E.w.depth ∨ E.w.top + 8 ≤ a)
    (constant : ∀ f ∈ E.table, ∀ x ∈ f.texts, ∀ i < x.2.length, E.bias + x.1 + i < a ∨ a + n ≤ E.bias + x.1 + i) :
    E.Room (put heap b (a,n)) := by
  constructor
  · intro b' x hx
    rcases put_inv hx with ⟨rfl,_⟩ | ⟨_,hx⟩
    · exact new
    · exact h.new _ _ hx
  · intro b' a' n' hx
    rcases put_inv hx with ⟨_,e⟩ | ⟨_,hx⟩
    · cases e; exact range
    · exact h.range _ _ _ hx
  · intro b' a' n' hx
    rcases put_inv hx with ⟨_,e⟩ | ⟨_,hx⟩
    · cases e; exact apart
    · exact h.apart _ _ _ hx
  · intro f hf x hx i hi b' a' n' hp
    rcases put_inv hp with ⟨_,e⟩ | ⟨_,hp⟩
    · cases e; exact constant f hf x hx i hi
    · exact h.constant f hf x hx i hi _ _ _ hp

end LCC.Binary.Calls
