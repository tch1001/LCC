/-
  The memory of the running program during a full expression, and the
  cells of the rules. The world `w` relates the memories at the start.
  Since then only contents have changed, and blocks were created. The
  typed memory `M` at the end has the permissions of all of them.
-/
import LCC.Cfrontend.C2CObjectContext

namespace LCC.Cfrontend.C2CProof.Objects
open Csem Ctypes Cop
open Mem (perm valid_block Renaming)

/-- A typed memory, a memory of the program and a renaming of blocks. -/
abbrev World := Cparser.CSemantics.Objects.World

/-- The memory `m` has the contents σ, with block numbers mapped by `j`. -/
structure Realizes (M : Mem) (w : World) (j : Val.Meminj) (σ : Cells) (m : Mem) : Prop where
  ren : Renaming j
  incr : inject_incr w.map j
  fresh : ∀ {b b' d}, w.map b = none → j b = some (b', d) →
    ¬ valid_block w.left b ∧ ¬ valid_block w.right b'
  valid : ∀ {b b' d}, j b = some (b', d) → valid_block m b'
  right : ∀ {b}, valid_block w.right b → valid_block m b
  keeps : ∀ {b n}, valid_block w.right b → Mem.Owns w.right b n → Mem.Owns m b n
  perm : ∀ {b b' o k p}, j b = some (b', 0) → Mem.perm M b o k p → Mem.perm m b' o k p
  inv : ∀ {b b' o k p}, j b = some (b', 0) → Mem.perm m b' o k p →
    Mem.perm M b o k p ∨ ¬ Mem.perm M b o .Max .Nonempty
  read : ∀ {b b' o}, j b = some (b', 0) → Mem.perm M b o .Cur .Readable →
    memval_inject j (σ b o) (contents m b' o)

variable {M : Mem} {w : World} {j : Val.Meminj} {σ σ' : Cells} {m m' : Mem} {b b' : Block}

theorem add_zero (o : Ptrofs) : POfs.add o (POfs.repr 0) = o := by
  simp [POfs.add, POfs.repr, I64.add, I64.repr]

/-- The start of a full expression, in any cells with the contents of the
    old blocks. -/
theorem start (w : World) {σ : Cells} (hM : Grows w.left M)
    (hσ : ∀ b o, valid_block w.left b → σ b o = contents w.left b o) :
    Realizes M w w.map σ w.right where
  ren := w.ren
  incr := fun _ _ _ h => h
  fresh h k := by rw [h] at k; contradiction
  valid h := Mem.valid_block_inject_2 h w.inj
  right h := h
  keeps _ h := h
  perm h hp := by
    simpa using Mem.perm_inject h w.inj ((hM.perm_iff (Mem.valid_block_inject_1 h w.inj)).mp hp)
  inv h hp := by
    simp only [hM.perm_iff (Mem.valid_block_inject_1 h w.inj)]
    have := w.inj.mi_perm_inv _ _ _ _ _ _ h (by simpa using hp)
    simpa using this
  read h hp := by
    replace hp := (hM.perm_iff (Mem.valid_block_inject_1 h w.inj)).mp hp
    rw [hσ _ _ (Mem.perm_valid_block _ _ _ _ _ hp)]
    simpa [contents] using w.inj.mi_inj.mi_memval _ _ _ _ h hp

namespace Realizes

theorem old (h : Realizes M w j σ m) (hj : j b = some (b', 0)) (hv : valid_block w.left b) :
    w.map b = some (b', 0) := by
  cases hm : w.map b with
  | none => exact absurd hv (h.fresh hm hj).1
  | some x => rcases x with ⟨c, d⟩; rw [h.incr _ _ _ hm] at hj; cases hj; rfl

theorem range (h : Realizes M w j σ m) (hj : j b = some (b', 0)) {lo hi : Int} {k : PermKind}
    {p : Permission} (hp : Mem.range_perm M b lo hi k p) : Mem.range_perm m b' lo hi k p :=
  fun o ho => h.perm hj (hp o ho)

theorem access (h : Realizes M w j σ m) (hj : j b = some (b', 0)) {c : MemoryChunk} {o : Int}
    {p : Permission} (hp : Mem.valid_access M c b o p) : Mem.valid_access m c b' o p :=
  ⟨h.range hj hp.1, hp.2⟩

theorem pointer (h : Realizes M w j σ m) {o : Ptrofs} {v : Val}
    (hv : Val.inject j (.Vptr b o) v) : ∃ b', v = .Vptr b' o ∧ j b = some (b', 0) := by
  cases hv with
  | inject_ptr _ _ b' _ d hj he =>
    cases h.ren.delta hj
    exact ⟨b', by rw [he, add_zero], hj⟩

theorem ptr (hj : j b = some (b', 0)) (o : Ptrofs) : Val.inject j (.Vptr b o) (.Vptr b' o) :=
  .inject_ptr b o b' o 0 hj (add_zero o).symm

theorem bytes (h : Realizes M w j σ m) (hj : j b = some (b', 0)) {n : Nat} {o : Int}
    (hp : Mem.range_perm M b o (o + n) .Cur .Readable) :
    ListForall2 (memval_inject j) (Objects.bytes n o (σ b))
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
theorem put (h : Realizes M w j σ m) (hj : j b = some (b', 0)) {o : Int} {xs ys : List Memval}
    (hx : ListForall2 (memval_inject j) xs ys) (hc : contents m' = Objects.put (contents m) b' o ys)
    (ha : m'.mem_access = m.mem_access) (hn : m'.nextblock = m.nextblock) :
    Realizes M w j (Objects.put σ b o xs) m' := by
  have hp : ∀ {c i k p}, Mem.perm m' c i k p ↔ Mem.perm m c i k p := by
    intro c i k p; unfold Mem.perm; rw [ha]
  have hv : ∀ {c}, valid_block m' c ↔ valid_block m c := by
    intro c; unfold valid_block; rw [hn]
  refine ⟨h.ren, h.incr, h.fresh, fun k => hv.mpr (h.valid k), fun k => hv.mpr (h.right k),
    fun k k' => (h.keeps k k').of_iff fun _ _ _ => hp, fun k k' => hp.mpr (h.perm k k'), fun k k' => h.inv k (hp.mp k'),
    fun {c c' i} k k' => ?_⟩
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

/-! ## Operators -/

theorem valid_pointer (h : Realizes M w j σ m) (b : Block) (ofs : Ptrofs) (c : Block) (d : Int)
    (hj : j b = some (c, d)) (hp : Mem.valid_pointer M b (POfs.unsigned ofs) = true) :
    Mem.valid_pointer m c (POfs.unsigned (POfs.add ofs (POfs.repr d))) = true := by
  cases h.ren.delta hj
  rw [add_zero]
  exact (Mem.valid_pointer_nonempty_perm _ _ _).mpr
    (h.perm hj ((Mem.valid_pointer_nonempty_perm _ _ _).mp hp))

theorem weak_pointer (h : Realizes M w j σ m) (b : Block) (ofs : Ptrofs) (c : Block) (d : Int)
    (hj : j b = some (c, d)) (hp : Mem.weak_valid_pointer M b (POfs.unsigned ofs) = true) :
    Mem.weak_valid_pointer m c (POfs.unsigned (POfs.add ofs (POfs.repr d))) = true := by
  cases h.ren.delta hj
  rw [add_zero]
  have k : ∀ i, Mem.valid_pointer M b i = true → Mem.valid_pointer m c i = true := fun i hi =>
    (Mem.valid_pointer_nonempty_perm _ _ _).mpr
      (h.perm hj ((Mem.valid_pointer_nonempty_perm _ _ _).mp hi))
  rw [Mem.weak_valid_pointer_spec] at hp ⊢
  exact hp.imp (k _) (k _)

theorem cast (h : Realizes M w j σ m) {v v' u : Val} {s t : Ctypes.type} (hv : Val.inject j v v')
    (hs : sem_cast v s t M = some u) : ∃ u', sem_cast v' s t m = some u' ∧ Val.inject j u u' :=
  sem_cast_inj j _ _ h.weak_pointer _ _ _ _ _ hs hv

theorem truth (h : Realizes M w j σ m) {v v' : Val} {t : Ctypes.type} {c : Bool}
    (hv : Val.inject j v v') (hs : bool_val v t M = some c) : bool_val v' t m = some c :=
  bool_val_inj j _ _ h.weak_pointer _ _ _ _ hs hv

theorem unary (h : Realizes M w j σ m) {v v' u : Val} {op : unary_operation} {t : Ctypes.type}
    (hv : Val.inject j v v') (hs : sem_unary_operation op v t M = some u) :
    ∃ u', sem_unary_operation op v' t m = some u' ∧ Val.inject j u u' :=
  sem_unary_operation_inj j _ _ h.weak_pointer _ _ _ _ _ hs hv

theorem binary (h : Realizes M w j σ m) {v v' x x' u : Val} {ce : composite_env}
    {op : binary_operation} {s t : Ctypes.type} (hv : Val.inject j v v') (hx : Val.inject j x x')
    (hs : sem_binary_operation ce op v s x t M = some u) :
    ∃ u', sem_binary_operation ce op v' s x' t m = some u' ∧ Val.inject j u u' := by
  refine sem_binary_operation_inj j _ _ h.valid_pointer h.weak_pointer ?_ ?_ _ _ _ _ _ _ _ _ _ hs hv hx
  · intro b ofs c d hj _
    cases h.ren.delta hj
    have := I64.unsigned_range_2 ofs
    have hz : POfs.unsigned (POfs.repr 0) = 0 := rfl
    rw [hz, Int.add_zero]
    exact this
  · intro b₁ o₁ b₂ o₂ c₁ d₁ c₂ d₂ hne _ _ h₁ h₂
    refine .inl fun he => hne ?_
    subst he
    exact h.ren.inj h₁ h₂

/-! ## Access -/

variable {ge : genv} {ty : Ctypes.type} {o : Ptrofs} {f : bitfield} {v v' x : Val} {X W : Foot} {t : Trace}

/-- No object of the program is a volatile global. An access through a
    volatile type is an ordinary one then. -/
def Still (ge : genv) : Prop := ∀ b, Genv.block_is_volatile ge.genv_genv b = false

/-- The carrier of a bit-field has the same number on both sides. -/
theorem carrier (h : Realizes M w j σ m) (hj : j b = some (b', 0)) {sz : intsize} {c : Int32}
    (h₁ : POfs.unsigned o + size_chunk (chunk_for_carrier sz) ≤ I64.modulus)
    (h₂ : Mem.valid_access M (chunk_for_carrier sz) b (POfs.unsigned o) .Readable) (h₃ : Carries σ b o sz c) :
    Mem.loadv (chunk_for_carrier sz) m (.Vptr b' o) = some (.Vint c) := by
  have ha := h.access hj h₂
  simp only [Mem.loadv, if_pos h₁, Mem.load, if_pos ha, Option.some.injEq]
  have hi := decode_val_inject j _ _ (chunk_for_carrier sz)
    (h.bytes hj (n := size_chunk_nat (chunk_for_carrier sz)) (by rw [← size_chunk_conv]; exact h₂.1))
  rw [h₃] at hi
  generalize decode_val _ _ = x at hi ⊢
  cases hi
  rfl

theorem fetch (h : Realizes M w j σ m) (hq : Still ge) (hf : Fetch M ty σ b o f v X) (hj : j b = some (b', 0)) :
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

theorem store (h : Realizes M w j σ m) (hq : Still ge) (hs : Store M ge.genv_cenv ty σ b o f v x σ' X W)
    (hj : j b = some (b', 0)) (hv : Val.inject j v v') :
    ∃ m' x', assign_loc ge ty m b' o f v' E0 m' x' ∧ Val.inject j x x' ∧ Realizes M w j σ' m' ∧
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
    · refine h.put hj (encode_val_inject _ _ _ _ hv) (store_contents hm) ?_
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
    · refine h.put hj (h.bytes hc (by rw [Int.toNat_of_nonneg hp]; exact h₅)) (storebytes_contents hm) ?_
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
    have hl := h.carrier hj h₂ (Mem.valid_access_implies _ _ _ _ _ _ h₃ (by constructor)) h₄
    have ha := h.access hj h₃
    obtain ⟨m', hm⟩ := Mem.valid_access_store m _ b' (POfs.unsigned o)
      (.Vint (Cparser.CSemantics.Objects.insertBits (first_bit sz pos width) width c n)) ha
    have hs : Mem.storev (chunk_for_carrier sz) m (.Vptr b' o)
        (.Vint (Cparser.CSemantics.Objects.insertBits (first_bit sz pos width) width c n)) = some m' := by
      simp only [Mem.storev, if_pos h₂, hm]
    refine ⟨m', _, .assign_loc_bitfield _ _ _ _ _ _ _
      (.store_bitfield_intro _ _ _ _ _ _ _ _ _ _ _ hp hw hz rfl hl hs), .inject_int _, ?_, ?_⟩
    · refine h.put hj (encode_val_inject _ _ _ _ (.inject_int _)) (store_contents hm) ?_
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
