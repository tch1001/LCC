/-
  One memory block for the whole stack. Each frame of the source, a block of
  its own there, is a range of the stack block. The bytes of the stack block
  that no live frame covers are spare: writable in the target and out of
  reach of the source.
-/
import LCC.AArch64.ExpandFrames

namespace LCC.AArch64.Expand
open Asm

/-- Bytes of the stack block that belong to no live frame. -/
def Spare (j : Meminj) (m tm : Mem) (stk : Block) (x : Int) : Prop :=
  Mem.perm tm stk x .Cur .Freeable ∧ loc_out_of_reach j m stk x

/-- Global blocks below `bound` stay where they are; the stack is the block
    `stk` of `size` bytes. -/
structure Shared (bound stk : Block) (size : Int) (j : Meminj) (m tm : Mem) : Prop where
  inj : Mem.inject j m tm
  globals : ∀ b, Pos.lt b bound → j b = some (b, 0)
  apart : ∀ b b' d, j b = some (b', d) → Pos.lt b' bound → b' = b
  next : Pos.le bound m.nextblock
  stack : Pos.le bound stk
  valid : Mem.valid_block tm stk
  range : ∀ x k p, Mem.perm tm stk x k p → 0 ≤ x ∧ x < size

variable {bound stk : Block} {size : Int} {j j' : Meminj} {m m' tm tm' : Mem}

theorem Shared.symbols (h : Shared bound stk size j m tm) {F V : Type} {ge : LCC.Genv.T F V}
    (low : Pos.le ge.genv_next bound) : meminj_preserves_globals ge j := by
  have below : ∀ {b g}, LCC.Genv.find_def ge b = some g → Pos.lt b bound := by
    intro b g hg
    exact Pos.lt_le_trans (ge.genv_defs_range hg) low
  have var : ∀ {b gv}, LCC.Genv.find_var_info ge b = some gv → Pos.lt b bound := by
    intro b gv hv
    unfold LCC.Genv.find_var_info at hv
    split at hv
    · rename_i hd
      exact below hd
    · contradiction
  refine ⟨fun id b hs => h.globals b (Pos.lt_le_trans (ge.genv_symb_range hs) low),
    fun b gv hv => h.globals b (var hv), fun b₁ b₂ d gv hv hj => h.apart b₁ b₂ d hj (var hv)⟩

/-! ## Changes that leave the spare bytes alone -/

/-- What is spare before is spare after. -/
def Spares (stk : Block) (j j' : Meminj) (m m' tm tm' : Mem) : Prop :=
  ∀ x, Spare j m tm stk x → Spare j' m' tm' stk x

theorem Spares.of_perm (hm : ∀ b x k p, Mem.perm m' b x k p → Mem.perm m b x k p)
    (ht : ∀ x k p, Mem.perm tm stk x k p → Mem.perm tm' stk x k p) :
    Spares stk j j m m' tm tm' :=
  fun x h => ⟨ht x _ _ h.1, fun b d hj hp => h.2 b d hj (hm _ _ _ _ hp)⟩

/-- Parallel stores at related addresses. -/
theorem Shared.store {chunk : MemoryChunk} {a a' v v' : Val} (h : Shared bound stk size j m tm)
    (s : Mem.storev chunk m a v = some m') (ha : Val.inject j a a') (hv : Val.inject j v v') :
    ∃ tm', Mem.storev chunk tm a' v' = some tm' ∧ Shared bound stk size j m' tm' ∧
      Spares stk j j m m' tm tm' := by
  obtain ⟨tm', s', inj⟩ := Mem.storev_mapped_inject h.inj s ha hv
  have back : ∀ {m m' : Mem} {a v : Val}, Mem.storev chunk m a v = some m' →
      ∃ b o, Mem.store chunk m b o v = some m' := by
    intro m m' a v s
    cases a <;> simp only [Mem.storev] at s <;> try contradiction
    split at s
    · exact ⟨_, _, s⟩
    · contradiction
  obtain ⟨b, o, r⟩ := back s
  obtain ⟨b', o', r'⟩ := back s'
  refine ⟨tm', s', ⟨inj, h.globals, h.apart, ?_, h.stack, ?_, ?_⟩, ?_⟩
  · rw [Mem.nextblock_store _ _ _ _ _ _ r]
    exact h.next
  · exact Mem.store_valid_block_1 _ _ _ _ _ _ r' _ h.valid
  · exact fun x k p hp => h.range x k p (Mem.perm_store_2 _ _ _ _ _ _ r' _ _ _ _ hp)
  · exact .of_perm (fun _ _ _ _ => Mem.perm_store_2 _ _ _ _ _ _ r _ _ _ _)
      (fun _ _ _ => Mem.perm_store_1 _ _ _ _ _ _ r' _ _ _ _)

/-- The target memory may become more defined, as long as it does not grow. -/
theorem Shared.extended (h : Shared bound stk size j m tm) (e : Mem.«extends» tm tm')
    (less : Bounded tm tm') : Shared bound stk size j m tm' ∧ Spares stk j j m m tm tm' := by
  refine ⟨⟨Mem.inject_extends_compose h.inj e, h.globals, h.apart, h.next, h.stack, ?_,
    fun x k p hp => h.range x k p (less _ _ _ _ hp)⟩,
    .of_perm (fun _ _ _ _ hp => hp) (fun _ _ _ => Mem.perm_extends e)⟩
  have v := h.valid
  unfold Mem.valid_block at v ⊢
  rwa [← e.mext_next]

/-- Stores into spare bytes are invisible to the source. -/
theorem Shared.fills {lo hi : Int} (h : Shared bound stk size j m tm) (f : Fills stk lo hi tm tm')
    (spare : ∀ x, lo ≤ x → x < hi → Spare j m tm stk x) :
    Shared bound stk size j m tm' ∧ Spares stk j j m m tm tm' := by
  induction f with
  | refl => exact ⟨h, fun _ hx => hx⟩
  | @store tm₀ tm₁ tm₂ chunk a v s hl hh tail ih =>
    have keep : Spares stk j j m m tm₀ tm₁ :=
      .of_perm (fun _ _ _ _ hp => hp) (fun _ _ _ => Mem.perm_store_1 _ _ _ _ _ _ s _ _ _ _)
    have inj := Mem.store_outside_inject h.inj (fun b d q hj hp h₁ h₂ =>
      (spare (q + d) (by omega) (by omega)).2 b d hj (by
        rw [Int.add_sub_cancel]
        exact Mem.perm_cur_max _ _ _ _ (Mem.perm_implies _ _ _ _ _ _ hp (by constructor)))) s
    have one : Shared bound stk size j m tm₁ := ⟨inj, h.globals, h.apart, h.next, h.stack,
      Mem.store_valid_block_1 _ _ _ _ _ _ s _ h.valid,
      fun x k p hp => h.range x k p (Mem.perm_store_2 _ _ _ _ _ _ s _ _ _ _ hp)⟩
    obtain ⟨last, rest⟩ := ih one (fun x h₁ h₂ => keep x (spare x h₁ h₂))
    exact ⟨last, fun x hx => rest x (keep x hx)⟩

/-- A library function gets the spare bytes below the stack pointer. -/
theorem Shared.yield {q : Int} (h : Shared bound stk size j m tm) (low : Expanded.libraryStack ≤ q) (high : q ≤ POfs.max_unsigned)
    (spare : ∀ x, 0 ≤ x → x < q → Spare j m tm stk x) :
    ∃ tm₁, Expanded.yield (.Vptr stk (POfs.repr q)) tm = some tm₁ ∧ Shared bound stk size j m tm₁ ∧ Spares stk j j m m tm tm₁ := by
  have pos : 0 ≤ q := Int.le_trans (by decide) low
  have e : POfs.unsigned (POfs.repr q) = q := I64.unsigned_repr _ pos high
  obtain ⟨tm₁, s⟩ := Mem.range_perm_storebytes tm stk 0 (List.replicate q.toNat .Undef) fun x hx => by
    simp only [List.length_replicate] at hx
    exact Mem.perm_implies _ _ _ _ _ _ (spare x hx.1 (by omega)).1 (by constructor)
  refine ⟨tm₁, by simp only [Expanded.yield, e, if_pos low]; exact s, ⟨?_, h.globals, h.apart, h.next, h.stack,
    Mem.storebytes_valid_block_1 _ _ _ _ _ s _ h.valid,
    fun x k p hp => h.range x k p (Mem.perm_storebytes_2 _ _ _ _ _ s _ _ _ _ hp)⟩,
    .of_perm (fun _ _ _ _ hp => hp) (fun _ _ _ => Mem.perm_storebytes_1 _ _ _ _ _ s _ _ _ _)⟩
  refine Mem.storebytes_outside_inject h.inj s fun b d x hj hp h₁ h₂ => ?_
  simp only [List.length_replicate] at h₂
  refine (spare (x + d) h₁ (by omega)).2 b d hj ?_
  rw [Int.add_sub_cancel]
  exact Mem.perm_cur_max _ _ _ _ (Mem.perm_implies _ _ _ _ _ _ hp (by constructor))

/-- A frame of the source takes spare bytes. -/
theorem Shared.alloc {sz δ : Int} {b : Block} (h : Shared bound stk size j m tm)
    (a : Mem.alloc m 0 sz = (m', b)) (lo : 0 ≤ δ) (al : δ % 16 = 0) (small : size ≤ POfs.max_unsigned)
    (spare : ∀ x, δ ≤ x → x < δ + sz → Spare j m tm stk x) (fit : δ + sz ≤ size) (pos : 0 ≤ sz) :
    ∃ j', Shared bound stk size j' m' tm ∧ inject_incr j j' ∧ j' b = some (stk, δ) ∧
      ∀ x, (x < δ ∨ δ + sz ≤ x) → Spare j m tm stk x → Spare j' m' tm stk x := by
  obtain ⟨j', inj, incr, at_b, other⟩ := Mem.alloc_left_mapped_inject h.inj a h.valid
    ⟨lo, by omega⟩ (fun x k p hp => .inr (by have := h.range x k p hp; omega))
    (fun x k p h₁ h₂ => by
      have full := (spare (x + δ) (by omega) (by omega)).1
      have any := Mem.perm_implies _ _ _ _ _ p full (by constructor)
      cases k with
      | Cur => exact any
      | Max => exact Mem.perm_cur_max _ _ _ _ any)
    (by
      unfold Mem.inj_offset_aligned min_safe_alignment
      split <;> (try split) <;> (try split) <;> (try split) <;> omega)
    (fun b' d x k p hj hp h₁ h₂ => (spare (x + d) (by omega) (by omega)).2 b' d hj (by
      rw [Int.add_sub_cancel]
      have any := Mem.perm_implies _ _ _ _ _ .Nonempty hp (by constructor)
      cases k with
      | Cur => exact Mem.perm_cur_max _ _ _ _ any
      | Max => exact any))
  have fresh : b = m.nextblock := Mem.alloc_result _ _ _ _ _ a
  refine ⟨j', ⟨inj, ?_, ?_, ?_, h.stack, h.valid, h.range⟩, incr, at_b, ?_⟩
  · exact fun b' hb => incr _ _ _ (h.globals b' hb)
  · intro b₁ b₂ d hj hb
    by_cases e : b₁ = b
    · subst e
      rw [at_b] at hj
      cases hj
      exact absurd (Pos.lt_le_trans hb h.stack) (Pos.lt_irrefl _)
    · rw [other _ e] at hj
      exact h.apart _ _ _ hj hb
  · rw [Mem.nextblock_alloc _ _ _ _ _ a]
    exact Pos.le_trans h.next (Pos.le_succ _)
  · intro x out s
    refine ⟨s.1, fun b₁ d hj hp => ?_⟩
    by_cases e : b₁ = b
    · subst e
      rw [at_b] at hj
      cases hj
      have := Mem.perm_alloc_3 _ _ _ _ _ a _ _ _ hp
      omega
    · rw [other _ e] at hj
      exact s.2 _ _ hj (Mem.perm_alloc_4 _ _ _ _ _ a _ _ _ _ hp e)

/-- A released frame becomes spare; the target memory does not change. -/
theorem Shared.free {sz δ : Int} {b : Block} (h : Shared bound stk size j m tm)
    (f : Mem.free m b 0 sz = some m') (at_b : j b = some (stk, δ)) :
    Shared bound stk size j m' tm ∧ Spares stk j j m m' tm tm ∧
      ∀ x, δ ≤ x → x < δ + sz → Spare j m' tm stk x := by
  have less : ∀ b x k p, Mem.perm m' b x k p → Mem.perm m b x k p :=
    fun b' x k p => Mem.perm_free_3 _ _ _ _ _ f b' x k p
  refine ⟨⟨Mem.free_left_inject h.inj f, h.globals, h.apart, ?_, h.stack, h.valid, h.range⟩,
    .of_perm less (fun _ _ _ hp => hp), ?_⟩
  · rw [Mem.nextblock_free _ _ _ _ _ f]
    exact h.next
  · intro x h₁ h₂
    have own := Mem.free_range_perm _ _ _ _ _ f (x - δ) ⟨by omega, by omega⟩
    refine ⟨?_, fun b₁ d hj hp => ?_⟩
    · have := Mem.perm_inject at_b h.inj own
      rwa [Int.sub_add_cancel] at this
    · by_cases e : b₁ = b
      · subst e
        rw [at_b] at hj
        cases hj
        exact Mem.perm_free_2 _ _ _ _ _ f _ _ _ ⟨by omega, by omega⟩ hp
      · have := h.inj.mi_no_overlap b₁ stk d b stk δ (x - d) (x - δ) e hj at_b (less _ _ _ _ hp)
          (Mem.perm_cur_max _ _ _ _ (Mem.perm_implies _ _ _ _ _ _ own (by constructor)))
        rcases this with h | h
        · exact h rfl
        · omega

/-- External calls run on both sides, and may allocate new blocks. -/
theorem Shared.external [ExternalCalls] {F V F' V' : Type} {ef : ExternalFunction}
    {ge : LCC.Genv.T F V} {tge : LCC.Genv.T F' V'} {vs ws : List Val} {t : Trace} {v : Val}
    (h : Shared bound stk size j m tm) (low : Pos.le ge.genv_next bound)
    (same : Senv.equiv (LCC.Genv.to_senv ge) (LCC.Genv.to_senv tge))
    (call : external_call ef (LCC.Genv.to_senv ge) vs m t v m') (args : Val.inject_list j vs ws) :
    ∃ j' w tm', external_call ef (LCC.Genv.to_senv tge) ws tm t w tm' ∧ Val.inject j' v w ∧
      Shared bound stk size j' m' tm' ∧ inject_incr j j' ∧ Spares stk j j' m m' tm tm' := by
  have spec := external_call_spec ef
  obtain ⟨j', w, tm', call', res, inj, _, out, incr, sep⟩ := spec.ec_mem_inject _ _ _ _ _ _ _ _ _ _
    (meminj_preserves_globals_symbols_inject (h.symbols low)) call h.inj args
  have nt : ∀ b, Mem.valid_block tm b → Mem.valid_block tm' b :=
    fun b => spec.ec_valid_block _ _ _ _ _ _ b call'
  have wide : ∀ b, Mem.valid_block m b → Mem.valid_block m' b :=
    fun b => spec.ec_valid_block _ _ _ _ _ _ b call
  refine ⟨j', w, tm', spec.ec_symbols_preserved _ _ _ _ _ _ _ same call', res,
    ⟨inj, ?_, ?_, ?_, h.stack, nt _ h.valid, ?_⟩, incr, ?_⟩
  · exact fun b hb => incr _ _ _ (h.globals b hb)
  · intro b b' d hj hb
    cases old : j b with
    | some q =>
      obtain ⟨c, e⟩ := q
      have := (incr _ _ _ old).symm.trans hj
      cases this
      exact h.apart _ _ _ old hb
    | none =>
      exact absurd (Pos.lt_trans hb (Nat.lt_of_le_of_lt h.stack h.valid)) (sep _ _ _ old hj).2
  · refine Classical.byContradiction fun hn => ?_
    have lt : Pos.lt m'.nextblock bound := Nat.lt_of_not_le hn
    exact Pos.lt_irrefl _ (wide m'.nextblock (Pos.lt_le_trans lt h.next))
  · intro x k p hp
    have hp : Mem.perm tm' stk x .Max p := by
      cases k with
      | Cur => exact Mem.perm_cur_max _ _ _ _ hp
      | Max => exact hp
    exact h.range x .Max p (spec.ec_max_perm _ _ _ _ _ _ _ _ _ call' h.valid hp)
  · intro x s
    refine ⟨Mem.perm_unchanged_on out s.2 s.1, fun b d hj hp => ?_⟩
    cases old : j b with
    | some q =>
      obtain ⟨c, e⟩ := q
      have := (incr _ _ _ old).symm.trans hj
      cases this
      exact s.2 _ _ old (spec.ec_max_perm _ _ _ _ _ _ _ _ _ call
        (Mem.valid_block_inject_1 old h.inj) hp)
    | none => exact (sep _ _ _ old hj).2 h.valid

/-- The stack block is allocated before the program starts. -/
theorem Shared.initial (a : Mem.alloc m 0 size = (tm, stk))
    (inj : Mem.inject (Mem.flat_inj m.nextblock) m m) :
    Shared m.nextblock stk size (Mem.flat_inj m.nextblock) m tm ∧
      ∀ x, 0 ≤ x → x < size → Spare (Mem.flat_inj m.nextblock) m tm stk x := by
  have fresh : stk = m.nextblock := Mem.alloc_result _ _ _ _ _ a
  have flat : ∀ b b' d, Mem.flat_inj m.nextblock b = some (b', d) → b' = b ∧ Pos.lt b m.nextblock := by
    intro b b' d hj
    unfold Mem.flat_inj at hj
    split at hj
    · cases hj
      exact ⟨rfl, by assumption⟩
    · contradiction
  refine ⟨⟨Mem.alloc_right_inject inj a, ?_, fun b b' d hj _ => (flat b b' d hj).1, Pos.le_refl _,
    fresh ▸ Pos.le_refl _, Mem.valid_new_block _ _ _ _ _ a, ?_⟩, ?_⟩
  · intro b hb
    unfold Mem.flat_inj
    rw [if_pos hb]
  · exact fun x k p hp => Mem.perm_alloc_3 _ _ _ _ _ a _ _ _ hp
  · intro x h₁ h₂
    refine ⟨Mem.perm_alloc_2 _ _ _ _ _ a _ _ ⟨h₁, h₂⟩, fun b d hj _ => ?_⟩
    obtain ⟨rfl, hb⟩ := flat _ _ _ hj
    exact Pos.lt_irrefl _ (fresh ▸ hb)

end LCC.AArch64.Expand
