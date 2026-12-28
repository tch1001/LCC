/-
  Ranges with the bytes of an integer (`solid`).

  Not used by the semantics yet. It is the test that `discard` needs before it
  turns the read and the write of a counting statement into an update: eight
  fragments of a `Vlong` load as that `long`, so a range that holds an integer
  need not have the bytes of one (see docs/progress/Round3-typed.md, limits of
  round 3). The lemmas here are what the two simulations of `discard` need for
  that change: the test has the same answer on both sides of an injection when
  the left side loads an integer, and in memories that agree on the range.
-/
import LCC.Cparser.ObjectSemantics

namespace LCC.Cparser.CSemantics.Objects

/-- The range of the first entry of a log can be read in `m` and has the bytes of an integer. -/
def solid (m : Mem) : Log → Bool
  | .bytes _ b lo hi :: _ =>
      match Mem.loadbytes m b lo (hi - lo) with
      | some vs => (proj_bytes vs).isSome
      | none => false
  | _ => false

theorem solid_iff {m : Mem} {k : Touch} {b : Block} {lo hi : Int} {X : Log} :
    solid m (.bytes k b lo hi :: X) = true ↔
      Mem.range_perm m b lo hi .Cur .Readable ∧
        ∃ bs, proj_bytes (Mem.getN (hi - lo).toNat lo (PMap.get b m.mem_contents)) = some bs := by
  simp only [solid, Mem.loadbytes]
  rw [show lo + (hi - lo) = hi by omega]
  by_cases hr : Mem.range_perm m b lo hi .Cur .Readable
  · simp only [if_pos hr, Option.isSome_iff_exists]
    exact ⟨fun h => ⟨hr, h⟩, fun h => h.2⟩
  · simp only [if_neg hr]
    exact ⟨fun h => by simp at h, fun h => absurd h.1 hr⟩

/-- The test depends on the permissions of the range and on the contents that can be read. -/
theorem solid_congr {m m' : Mem} {k : Touch} {b : Block} {lo hi : Int} {X : Log}
    (ha : ∀ o, lo ≤ o → o < hi → PMap.get b m'.mem_access o = PMap.get b m.mem_access o)
    (hc : ∀ o, lo ≤ o → o < hi → Mem.perm m b o .Cur .Readable →
      ZMap.get o (PMap.get b m'.mem_contents) = ZMap.get o (PMap.get b m.mem_contents)) :
    solid m' (.bytes k b lo hi :: X) = solid m (.bytes k b lo hi :: X) := by
  have hp : Mem.range_perm m' b lo hi .Cur .Readable ↔ Mem.range_perm m b lo hi .Cur .Readable :=
    forall_congr' fun o => forall_congr' fun hr => by unfold Mem.perm; rw [ha o hr.1 hr.2]
  rw [Bool.eq_iff_iff, solid_iff, solid_iff, hp]
  refine and_congr_right fun hr => ?_
  rw [Mem.getN_exten _ _ _ _ fun i hi => hc i hi.1 (by omega) (hr i ⟨hi.1, by omega⟩)]

/-- Bytes of an integer on the left of an injection are the same bytes on the right. -/
theorem solid_inject {f : Val.Meminj} {m m' : Mem} (hinj : Mem.inject f m m') {b b' : Block}
    (hb : f b = some (b', 0)) {k k' : Touch} {lo hi : Int} {X X' : Log}
    (h : solid m (.bytes k b lo hi :: X) = true) : solid m' (.bytes k' b' lo hi :: X') = true := by
  simp only [solid] at h ⊢
  cases hl : Mem.loadbytes m b lo (hi - lo) with
  | none => rw [hl] at h; cases h
  | some vs =>
    rw [hl] at h
    obtain ⟨vs', hl', hvs⟩ := Mem.loadbytes_inject hinj hl hb
    rw [Int.add_zero] at hl'
    obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.mp h
    simp only [hl', proj_bytes_inject f vs vs' hvs bs hbs, Option.isSome_some]

/-- The other direction, for a range from which the left side loads an `int` or a `long`: if the
    right side has the bytes of an integer, so has the left side. Fragments of a `long` on the left
    are fragments on the right, and anything else does not load as an integer. -/
theorem solid_of_inject {f : Val.Meminj} {m m' : Mem} (hinj : Mem.inject f m m') {b b' : Block}
    (hb : f b = some (b', 0)) {c : MemoryChunk} {lo : Int} {v : Val} (hl : Mem.load c m b lo = some v)
    (hv : (c = .Mint32 ∧ ∃ n, v = .Vint n) ∨ (c = .Mint64 ∧ ∃ n, v = .Vlong n)) {k k' : Touch} {X X' : Log}
    (h : solid m' (.bytes k' b' lo (lo + size_chunk c) :: X') = true) :
    solid m (.bytes k b lo (lo + size_chunk c) :: X) = true := by
  have ha := Mem.load_valid_access _ _ _ _ _ hl
  have hr := Mem.load_result _ _ _ _ _ hl
  have hn : (lo + size_chunk c - lo).toNat = size_chunk_nat c := by
    rw [show lo + size_chunk c - lo = size_chunk c by omega]; rfl
  rw [solid_iff, hn] at h ⊢
  refine ⟨ha.1, ?_⟩
  have hlb : Mem.loadbytes m b lo (size_chunk c) =
      some (Mem.getN (size_chunk_nat c) lo (PMap.get b m.mem_contents)) := by
    unfold Mem.loadbytes; rw [if_pos ha.1]; rfl
  obtain ⟨vs', hl', hvs⟩ := Mem.loadbytes_inject hinj hlb hb
  rw [Int.add_zero] at hl'
  have hvs' : vs' = Mem.getN (size_chunk_nat c) lo (PMap.get b' m'.mem_contents) := by
    unfold Mem.loadbytes at hl'
    split at hl'
    · exact (Option.some.inj hl').symm
    · cases hl'
  subst hvs'
  cases hp : proj_bytes (Mem.getN (size_chunk_nat c) lo (PMap.get b m.mem_contents)) with
  | some bs => exact ⟨bs, rfl⟩
  | none =>
    exfalso
    rcases hv with ⟨rfl, n, rfl⟩ | ⟨rfl, n, rfl⟩
    · simp [decode_val, hp, Archi.ptr64] at hr
    · obtain ⟨bs, hbs⟩ := h.2
      generalize Mem.getN (size_chunk_nat .Mint64) lo (PMap.get b m.mem_contents) = l at hp hr hvs
      generalize Mem.getN (size_chunk_nat .Mint64) lo (PMap.get b' m'.mem_contents) = l' at hbs hvs
      cases hvs with
      | nil => simp [proj_bytes] at hp
      | @cons a a' l l' ha' _ =>
        cases ha' with
        | byte x => simp [decode_val, hp, proj_value, Val.load_result] at hr
        | undef mv => simp [decode_val, hp, proj_value, Val.load_result] at hr
        | frag v1 v2 q j _ => simp [proj_bytes] at hbs

end LCC.Cparser.CSemantics.Objects
