/-
  The memory of the running program during a full expression, and the
  cells of the rules. The world `w` relates the memories at the start.
-/
import LCC.Cfrontend.C2CObjectContext

namespace LCC.Cfrontend.C2CProof.Objects
open Csem Ctypes Cop
open Mem (perm valid_block Renaming)
open Cparser.CSemantics.Objects (margin)

/-- A typed memory, a memory of the program and a renaming of blocks. -/
abbrev World := Cparser.CSemantics.Objects.World

/-- The memory `m` has the contents and permissions σ, with block numbers
    mapped by `j`. -/
structure Realizes (w : World) (j : Val.Meminj) (σ : Cells) (m : Mem) : Prop where
  ren : Renaming j
  incr : inject_incr w.map j
  fresh : ∀ {b b' d}, w.map b = none → j b = some (b', d) →
    ¬ valid_block w.left b ∧ ¬ valid_block w.right b'
  valid : ∀ {b b' d}, j b = some (b', d) → valid_block m b'
  right : ∀ {b}, valid_block w.right b → valid_block m b
  keeps : ∀ {b n}, valid_block w.right b → Mem.Owns w.right b n → Mem.Owns m b n
  whole : ∀ {b x}, j b = some x → ∀ o, (σ b (-margin)).all o = (σ b o).perm
  perm : ∀ {b b' o k p}, j b = some (b', 0) → (σ b o).may k p → Mem.perm m b' o k p
  inv : ∀ {b b' o k p}, j b = some (b', 0) → Mem.perm m b' o k p →
    (σ b o).may k p ∨ ¬ (σ b o).may .Max .Nonempty
  read : ∀ {b b' o}, j b = some (b', 0) → (σ b o).may .Cur .Readable →
    memval_inject j (σ b o).val (contents m b' o)

variable {w : World} {j : Val.Meminj} {σ σ' : Cells} {m m' : Mem} {b b' : Block}

/-- Only the permissions of the cells and the contents that can be read
    say something about a memory. -/
theorem Realizes.cong {τ : Cells} (h : Realizes w j σ m)
    (hp : ∀ b o, (τ b o).perm = (σ b o).perm ∧ (τ b o).all = (σ b o).all)
    (hv : ∀ b o, (σ b o).may .Cur .Readable → (τ b o).val = (σ b o).val) : Realizes w j τ m where
  ren := h.ren
  incr := h.incr
  fresh := h.fresh
  valid := h.valid
  right := h.right
  keeps := h.keeps
  whole {b x} hb o := by rw [(hp b _).2, (hp b o).1]; exact h.whole hb o
  perm {b b' o k p} hb hc := h.perm hb (by unfold Cell.may at hc ⊢; rwa [← (hp b o).1])
  inv {b b' o k p} hb hc := by
    have := h.inv hb hc
    unfold Cell.may at this ⊢
    rwa [(hp b o).1]
  read {b b' o} hb hc := by
    have hc' : (σ b o).may .Cur .Readable := by unfold Cell.may at hc ⊢; rwa [← (hp b o).1]
    rw [hv b o hc']
    exact h.read hb hc'

theorem add_zero (o : Ptrofs) : POfs.add o (POfs.repr 0) = o := by
  simp [POfs.add, POfs.repr, I64.add, I64.repr]

/-- The start of a full expression, in any cells that agree with the memory
    in the old blocks. -/
theorem start (w : World) {σ : Cells} (hσ : ∀ b o, valid_block w.left b → σ b o = view w.left b o) :
    Realizes w w.map σ w.right where
  ren := w.ren
  incr := fun _ _ _ h => h
  fresh h k := by rw [h] at k; contradiction
  valid h := Mem.valid_block_inject_2 h w.inj
  right h := h
  keeps _ h := h
  whole {b x} h o := by
    have hv := Mem.valid_block_inject_1 (delta := x.2) h w.inj
    rw [hσ _ _ hv, hσ _ _ hv]; simp [view]
  perm h hp := by
    rw [hσ _ _ (Mem.valid_block_inject_1 h w.inj)] at hp
    simpa using Mem.perm_inject h w.inj hp
  inv h hp := by
    rw [hσ _ _ (Mem.valid_block_inject_1 h w.inj)]
    have := w.inj.mi_perm_inv _ _ _ _ _ _ h (by simpa using hp)
    simpa [view, Cell.may, Mem.perm] using this
  read h hp := by
    rw [hσ _ _ (Mem.valid_block_inject_1 h w.inj)] at hp ⊢
    simpa [view, contents] using w.inj.mi_inj.mi_memval _ _ _ _ h hp

namespace Realizes

theorem old (h : Realizes w j σ m) (hj : j b = some (b', 0)) (hv : valid_block w.left b) :
    w.map b = some (b', 0) := by
  cases hm : w.map b with
  | none => exact absurd hv (h.fresh hm hj).1
  | some x => rcases x with ⟨c, d⟩; rw [h.incr _ _ _ hm] at hj; cases hj; rfl

theorem range (h : Realizes w j σ m) (hj : j b = some (b', 0)) {lo hi : Int} {k : PermKind}
    {p : Permission} (hp : Span σ b lo hi k p) : Mem.range_perm m b' lo hi k p :=
  fun o ho => h.perm hj (hp o ho)

theorem access (h : Realizes w j σ m) (hj : j b = some (b', 0)) {c : MemoryChunk} {o : Int}
    {p : Permission} (hp : Access σ c b o p) : Mem.valid_access m c b' o p :=
  ⟨h.range hj hp.1, hp.2⟩

theorem knows (h : Realizes w j σ m) (L : Foot) : Knows j σ L m :=
  ⟨h.ren, fun _ hj hp => h.perm hj (by unfold Cell.may; rwa [← h.whole hj])⟩

theorem pointer (h : Realizes w j σ m) {o : Ptrofs} {v : Val}
    (hv : Val.inject j (.Vptr b o) v) : ∃ b', v = .Vptr b' o ∧ j b = some (b', 0) := by
  cases hv with
  | inject_ptr _ _ b' _ d hj he =>
    cases h.ren.delta hj
    exact ⟨b', by rw [he, add_zero], hj⟩

theorem ptr (hj : j b = some (b', 0)) (o : Ptrofs) : Val.inject j (.Vptr b o) (.Vptr b' o) :=
  .inject_ptr b o b' o 0 hj (add_zero o).symm

theorem bytes (h : Realizes w j σ m) (hj : j b = some (b', 0)) {n : Nat} {o : Int}
    (hp : Span σ b o (o + n) .Cur .Readable) :
    ListForall2 (memval_inject j) (Objects.bytes n o (data σ b))
      (Mem.getN n o (PMap.get b' m.mem_contents)) := by
  rw [getN_bytes]
  refine bytes_inject (fun i h₁ h₂ => ?_) fun _ _ _ h => h
  have hp := hp i ⟨h₁, h₂⟩
  exact h.read hj hp

private theorem forall2_length {α β} {P : α → β → Prop} {xs : List α} {ys : List β}
    (h : ListForall2 P xs ys) : xs.length = ys.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

private theorem forall2_get {xs ys : List Memval} (h : ListForall2 (memval_inject j) xs ys) (n : Nat) :
    memval_inject j (xs.getD n .Undef) (ys.getD n .Undef) := by
  induction h generalizing n with
  | nil => exact .undef _
  | cons ha _ ih =>
    cases n with
    | zero => exact ha
    | succ n => simpa using ih n

/-- Corresponding bytes are written on both sides. -/
theorem put (h : Realizes w j σ m) (hj : j b = some (b', 0)) {o : Int} {xs ys : List Memval}
    (hx : ListForall2 (memval_inject j) xs ys) (hc : view m' = Objects.put (view m) b' o ys)
    (ha : m'.mem_access = m.mem_access) (hn : m'.nextblock = m.nextblock) :
    Realizes w j (Objects.put σ b o xs) m' := by
  have hp : ∀ {c i k p}, Mem.perm m' c i k p ↔ Mem.perm m c i k p := by
    intro c i k p; unfold Mem.perm; rw [ha]
  have hv : ∀ {c}, valid_block m' c ↔ valid_block m c := by
    intro c; unfold valid_block; rw [hn]
  refine ⟨h.ren, h.incr, h.fresh, fun k => hv.mpr (h.valid k), fun k => hv.mpr (h.right k),
    fun k k' => (h.keeps k k').of_iff fun _ _ _ => hp, fun k o => ?_, fun k k' => hp.mpr (h.perm k (by unfold Cell.may at *; rwa [(put_perm ..).1] at k')),
    fun k k' => by unfold Cell.may; rw [(put_perm ..).1]; exact h.inv k (hp.mp k'), fun {c c' i} k k' => ?_⟩
  · rw [(put_perm ..).1, (put_perm ..).2]; exact h.whole k o
  unfold Cell.may at k'
  rw [(put_perm ..).1] at k'
  change memval_inject j _ (view m' c' i).val
  rw [hc]
  simp only [Objects.put, forall2_length hx]
  have he : c = b ↔ c' = b' := by
    constructor
    · rintro rfl; have := k.symm.trans hj; cases this; rfl
    · rintro rfl; exact h.ren.inj k hj
  by_cases hr : c = b ∧ o ≤ i ∧ i < o + ys.length
  · rw [if_pos hr, if_pos ⟨he.mp hr.1, hr.2⟩]
    exact forall2_get hx _
  · rw [if_neg hr, if_neg fun hr' => hr ⟨he.mpr hr'.1, hr'.2⟩]
    exact h.read k k'

/-! ## Access -/

variable {ge : genv} {ty : Ctypes.type} {o : Ptrofs} {f : bitfield} {v v' x : Val} {X W : Foot} {t : Trace}

/-- No object of the program is a volatile global. An access through a
    volatile type is an ordinary one then. -/
def Still (ge : genv) : Prop := ∀ b, Genv.block_is_volatile ge.genv_genv b = false

/-- The carrier of a bit-field has the same number on both sides. -/
theorem carrier (h : Realizes w j σ m) (hj : j b = some (b', 0)) {sz : intsize} {c : Int32}
    (h₁ : POfs.unsigned o + size_chunk (chunk_for_carrier sz) ≤ I64.modulus)
    (h₂ : Access σ (chunk_for_carrier sz) b (POfs.unsigned o) .Readable) (h₃ : Carries σ b o sz c) :
    Mem.loadv (chunk_for_carrier sz) m (.Vptr b' o) = some (.Vint c) := by
  have ha := h.access hj h₂
  simp only [Mem.loadv, if_pos h₁, Mem.load, if_pos ha, Option.some.injEq]
  have hi := decode_val_inject j _ _ (chunk_for_carrier sz)
    (h.bytes hj (n := size_chunk_nat (chunk_for_carrier sz)) (by rw [← size_chunk_conv]; exact h₂.1))
  rw [h₃] at hi
  generalize decode_val _ _ = x at hi ⊢
  cases hi
  rfl

theorem fetch (h : Realizes w j σ m) (hq : Still ge) (hf : Fetch ty σ b o f v X) (hj : j b = some (b', 0)) :
    ∃ v', deref_loc ge ty m b' o f E0 v' ∧ Val.inject j v v' ∧
      ∀ t u, deref_loc ge ty m b' o f t u → t = E0 ∧ u = v' := by
  cases hf with
  | value chunk h₁ h₃ h₄ =>
    have ha := h.access hj h₄
    have hl : Mem.loadv chunk m (.Vptr b' o) = some (decode_val chunk
        (Mem.getN (size_chunk_nat chunk) (POfs.unsigned o) (PMap.get b' m.mem_contents))) := by
      simp only [Mem.loadv, if_pos h₃, Mem.load, if_pos ha]
    refine ⟨_, ?_, decode_val_inject _ _ _ _ (h.bytes hj ?_), ?_⟩
    · cases h₂ : type_is_volatile ty with
      | false => exact .deref_loc_value _ _ h₁ h₂ hl
      | true => exact .deref_loc_volatile _ _ _ h₁ h₂ (.volatile_load_nonvol _ _ _ _ _ (hq b') hl)
    · rw [← size_chunk_conv]; exact h₄.1
    · intro t u hu
      cases hu with
      | deref_loc_value _ _ hm _ hl' =>
        cases h₁.symm.trans hm; cases hl.symm.trans hl'; exact ⟨rfl, rfl⟩
      | deref_loc_volatile _ _ _ hm _ hl' =>
        cases h₁.symm.trans hm
        cases hl' with
        | volatile_load_vol _ _ _ hv => exact nomatch (hq b').symm.trans hv
        | volatile_load_nonvol _ _ hl' => cases hl.symm.trans hl'; exact ⟨rfl, rfl⟩
      | deref_loc_reference hm => rw [h₁] at hm; contradiction
      | deref_loc_copy hm => rw [h₁] at hm; contradiction
  | reference h₁ =>
    refine ⟨_, .deref_loc_reference h₁, ptr hj o, fun t u hu => ?_⟩
    cases hu with
    | deref_loc_value _ _ hm => rw [h₁] at hm; contradiction
    | deref_loc_volatile _ _ _ hm => rw [h₁] at hm; contradiction
    | deref_loc_reference | deref_loc_copy => exact ⟨rfl, rfl⟩
  | copy h₁ =>
    refine ⟨_, .deref_loc_copy h₁, ptr hj o, fun t u hu => ?_⟩
    cases hu with
    | deref_loc_value _ _ hm => rw [h₁] at hm; contradiction
    | deref_loc_volatile _ _ _ hm => rw [h₁] at hm; contradiction
    | deref_loc_reference | deref_loc_copy => exact ⟨rfl, rfl⟩
  | bits h₁ h₂ h₃ h₄ =>
    obtain ⟨⟨a, rfl⟩, hp, hw, hs⟩ := h₁
    have hl := h.carrier hj h₂ h₃ h₄
    refine ⟨_, .deref_loc_bitfield _ _ _ _ _ (.load_bitfield_intro _ _ _ _ _ _ _ _ _ hp hw hs rfl hl),
      .inject_int _, fun t u hu => ?_⟩
    cases hu with
    | deref_loc_bitfield _ _ _ _ _ hu =>
      cases hu with
      | load_bitfield_intro _ _ _ _ _ _ _ _ _ _ _ _ _ hl' => cases hl.symm.trans hl'; exact ⟨rfl, rfl⟩

theorem store (h : Realizes w j σ m) (hq : Still ge) (hs : Store ge.genv_cenv ty σ b o f v x σ' X W)
    (hj : j b = some (b', 0)) (hv : Val.inject j v v') :
    ∃ m' x', assign_loc ge ty m b' o f v' E0 m' x' ∧ Val.inject j x x' ∧ Realizes w j σ' m' ∧
      ∀ t m₁ u, assign_loc ge ty m b' o f v' t m₁ u → t = E0 ∧ m₁ = m' ∧ u = x' := by
  cases hs with
  | value chunk _ h₁ h₃ h₄ =>
    have ha := h.access hj h₄
    obtain ⟨m', hm⟩ := Mem.valid_access_store m chunk b' (POfs.unsigned o) v' ha
    have hs : Mem.storev chunk m (.Vptr b' o) v' = some m' := by
      simp only [Mem.storev, if_pos h₃, hm]
    refine ⟨m', v', ?_, hv, ?_, ?_⟩
    · cases h₂ : type_is_volatile ty with
      | false => exact .assign_loc_value _ _ _ h₁ h₂ hs
      | true => exact .assign_loc_volatile _ _ _ _ h₁ h₂ (.volatile_store_nonvol _ _ _ _ _ _ (hq b') hs)
    · refine h.put hj (encode_val_inject _ _ _ _ hv) (store_view hm) ?_
        (Mem.nextblock_store _ _ _ _ _ _ hm)
      unfold Mem.store at hm; rw [if_pos ha] at hm; cases hm; rfl
    · intro t m₁ u hu
      cases hu with
      | assign_loc_value _ _ _ hm' _ hs' =>
        cases h₁.symm.trans hm'; cases hs.symm.trans hs'; exact ⟨rfl, rfl, rfl⟩
      | assign_loc_volatile _ _ _ _ hm' _ hs' =>
        cases h₁.symm.trans hm'
        cases hs' with
        | volatile_store_vol _ _ _ hv => exact nomatch (hq b').symm.trans hv
        | volatile_store_nonvol _ _ _ hs' => cases hs.symm.trans hs'; exact ⟨rfl, rfl, rfl⟩
      | assign_loc_copy _ _ _ _ hm' => rw [h₁] at hm'; contradiction
  | copy c q h₁ h₂ h₃ h₄ h₅ h₆ =>
    obtain ⟨c', rfl, hc⟩ := h.pointer hv
    have hp := sizeof_pos ge.genv_cenv ty
    have hr := h.range hc h₅
    have hw := h.range hj h₆
    have hl : Mem.loadbytes m c' (POfs.unsigned q) (sizeof ge.genv_cenv ty) =
        some (Mem.getN (sizeof ge.genv_cenv ty).toNat (POfs.unsigned q)
          (PMap.get c' m.mem_contents)) := by simp only [Mem.loadbytes, if_pos hr]
    obtain ⟨m', hm⟩ : ∃ m', Mem.storebytes m b' (POfs.unsigned o)
        (Mem.getN (sizeof ge.genv_cenv ty).toNat (POfs.unsigned q)
          (PMap.get c' m.mem_contents)) = some m' := by
      unfold Mem.storebytes
      rw [if_pos (by rw [Mem.getN_length, Int.toNat_of_nonneg hp]; exact hw)]
      exact ⟨_, rfl⟩
    refine ⟨m', _, .assign_loc_copy _ _ _ _ h₁ h₂ h₃ ?_ hl hm, hv, ?_, ?_⟩
    · refine h₄.imp (fun hne he => hne ?_) id
      subst he; exact h.ren.inj hc hj
    · refine h.put hj (h.bytes hc (by rw [Int.toNat_of_nonneg hp]; exact h₅)) (storebytes_view hm) ?_
        (Mem.nextblock_storebytes _ _ _ _ _ hm)
      unfold Mem.storebytes at hm; split at hm
      · cases hm; rfl
      · contradiction
    · intro t m₁ u hu
      cases hu with
      | assign_loc_value _ _ _ hm' => rw [h₁] at hm'; contradiction
      | assign_loc_volatile _ _ _ _ hm' => rw [h₁] at hm'; contradiction
      | assign_loc_copy _ _ _ _ _ _ _ _ hl' hm' =>
        cases hl.symm.trans hl'; cases hm.symm.trans hm'; exact ⟨rfl, rfl, rfl⟩
  | @bits sz sg pos width c n h₁ h₂ h₃ h₄ =>
    obtain ⟨⟨a, rfl⟩, hp, hw, hz⟩ := h₁
    cases hv
    have hl := h.carrier hj h₂ ⟨fun i hi => (h₃.1 i hi).implies (by constructor), h₃.2⟩ h₄
    have ha := h.access hj h₃
    obtain ⟨m', hm⟩ := Mem.valid_access_store m _ b' (POfs.unsigned o)
      (.Vint (Cparser.CSemantics.Objects.insertBits (first_bit sz pos width) width c n)) ha
    have hs : Mem.storev (chunk_for_carrier sz) m (.Vptr b' o)
        (.Vint (Cparser.CSemantics.Objects.insertBits (first_bit sz pos width) width c n)) = some m' := by
      simp only [Mem.storev, if_pos h₂, hm]
    refine ⟨m', _, .assign_loc_bitfield _ _ _ _ _ _ _
      (.store_bitfield_intro _ _ _ _ _ _ _ _ _ _ _ hp hw hz rfl hl hs), .inject_int _, ?_, ?_⟩
    · refine h.put hj (encode_val_inject _ _ _ _ (.inject_int _)) (store_view hm) ?_
        (Mem.nextblock_store _ _ _ _ _ _ hm)
      unfold Mem.store at hm; rw [if_pos ha] at hm; cases hm; rfl
    · intro t m₁ u hu
      cases hu with
      | assign_loc_bitfield _ _ _ _ _ _ _ hu =>
        cases hu with
        | store_bitfield_intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hl' hs' =>
          cases hl.symm.trans hl'
          cases hs.symm.trans hs'
          exact ⟨rfl, rfl, rfl⟩

end Realizes
end LCC.Cfrontend.C2CProof.Objects
