/-
  `malloc` and `free` with the meaning that CompCert gives them. A block from
  `malloc` has a header before its start with its size, so it differs from
  every object of a function and every global variable. `malloc` always
  succeeds, as in CompCert. `free` takes the permissions from the block, and
  its log has a write to all of it. So an evaluation order in which another
  operand uses the pointer is a conflict, before or after the call.

  `heap X` is a model with the two functions, and `X` for all other names.
  `allocator X` has only `malloc`.
-/
import LCC.Cparser.ObjectModel

namespace LCC.Cparser.CSemantics.Objects
open Mem (perm valid_block Owns)
open Scalars (Fits)

namespace Heap

/-- A new block of `n` bytes. -/
def malloc (n : Ptrofs) (m : Mem) : Option (Out Val) :=
  let (m₁, b) := Mem.alloc m (-margin) (POfs.unsigned n)
  (Mem.store Mptr m₁ b (-margin) (Vptrofs n)).map fun m₂ => (.Vptr b POfs.zero, m₂, [])

/-- The size in the header. -/
def size : Val → Option Ptrofs
  | .Vlong n => if Archi.ptr64 then some (POfs.of_int64 n) else none
  | .Vint n => if Archi.ptr64 then none else some (POfs.of_int n)
  | _ => none

/-- Give a block from `malloc` back. -/
def free (b : Block) (m : Mem) : Option (Out Val) := do
  let n ← size (← Mem.load Mptr m b (-margin))
  let m₁ ← Mem.free m b (-margin) (POfs.unsigned n)
  return (Vundef, m₁, [.bytes .read b (-margin) 0, .bytes .write b (-margin) (POfs.unsigned n)])

end Heap

/-- `malloc` and `free`, called with the types of the C library, and `X` for all other functions. -/
def heap (X : Model) : Model := fun name sg vs m =>
  if name == "malloc" then
    if sg = ef_sig .EF_malloc then
      match vs with
      | [v] => (Heap.size v).bind fun n => Heap.malloc n m
      | _ => none
    else none
  else if name == "free" then
    if sg = ef_sig .EF_free then
      match vs with
      | [.Vptr b o] => if o = POfs.zero then Heap.free b m else none
      | [v] => if v = Vnullptr then some (Vundef, m, []) else none
      | _ => none
    else none
  else X name sg vs m

/-- `heap X` without `free`. -/
def allocator (X : Model) : Model := fun name sg vs m => if name == "free" then none else heap X name sg vs m

/-! ## The steps are those of CompCert -/

theorem Heap.size_iff {v : Val} {n : Ptrofs} : Heap.size v = some n ↔ v = Vptrofs n := by
  cases v <;> simp [Heap.size, Vptrofs, Archi.ptr64, POfs.of_int64_eq, POfs.to_int64_eq]

theorem Heap.malloc_iff {n : Ptrofs} {m m' : Mem} {v : Val} {X : Log} :
    Heap.malloc n m = some (v, m', X) ↔ ∃ m₁ b, Mem.alloc m (-margin) (POfs.unsigned n) = (m₁, b) ∧
      Mem.store Mptr m₁ b (-margin) (Vptrofs n) = some m' ∧ v = .Vptr b POfs.zero ∧ X = [] := by
  unfold Heap.malloc
  cases Mem.alloc m (-margin) (POfs.unsigned n) with
  | mk m₁ b =>
    simp only [Option.map_eq_some_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨_, h, rfl, rfl, rfl⟩; exact ⟨_, _, ⟨rfl, rfl⟩, h, rfl, rfl⟩
    · rintro ⟨_, _, ⟨rfl, rfl⟩, h, rfl, rfl⟩; exact ⟨_, h, rfl, rfl, rfl⟩

theorem Heap.free_iff {b : Block} {m m' : Mem} {v : Val} {X : Log} :
    Heap.free b m = some (v, m', X) ↔ ∃ n, Mem.load Mptr m b (-margin) = some (Vptrofs n) ∧
      Mem.free m b (-margin) (POfs.unsigned n) = some m' ∧ v = Vundef ∧
      X = [.bytes .read b (-margin) 0, .bytes .write b (-margin) (POfs.unsigned n)] := by
  constructor
  · intro h
    obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨n, hn, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨m₁, hf, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    cases Heap.size_iff.mp hn
    exact ⟨n, hx, hf, rfl, rfl⟩
  · rintro ⟨n, hx, hf, rfl, rfl⟩
    exact Option.bind_eq_some_iff.mpr ⟨_, hx, Option.bind_eq_some_iff.mpr ⟨n, Heap.size_iff.mpr rfl,
      Option.bind_eq_some_iff.mpr ⟨_, hf, rfl⟩⟩⟩

variable {X : Model} {name : String} {sg : Signature} {vs : List Val} {m m' : Mem} {v : Val} {Y : Log}

theorem heap_other (h₁ : name ≠ "malloc") (h₂ : name ≠ "free") : heap X name sg vs m = X name sg vs m := by
  simp [heap, h₁, h₂]

theorem heap_malloc [ExternalCalls] (h : heap X "malloc" sg vs m = some (v, m', Y)) :
    sg = ef_sig .EF_malloc ∧ Y = [] ∧ ∀ ge, external_call .EF_malloc ge vs m E0 v m' := by
  simp only [heap, beq_self_eq_true, if_true] at h
  split at h
  · rename_i hs
    split at h
    · obtain ⟨n, hn, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨m₁, b, ha, hst, rfl, rfl⟩ := Heap.malloc_iff.mp h
      cases Heap.size_iff.mp hn
      exact ⟨hs, rfl, fun ge => .intro n m m₁ b m' ha hst⟩
    · cases h
  · cases h

theorem heap_free [ExternalCalls] (h : heap X "free" sg vs m = some (v, m', Y)) :
    sg = ef_sig .EF_free ∧ ∀ ge, external_call .EF_free ge vs m E0 v m' := by
  simp only [heap, show ("free" == "malloc") = false from rfl, beq_self_eq_true, Bool.false_eq_true, if_true,
    if_false] at h
  split at h
  · rename_i hs
    refine ⟨hs, fun ge => ?_⟩
    split at h
    · split at h
      · rename_i b o ho
        subst ho
        obtain ⟨n, hl, hf, rfl, rfl⟩ := Heap.free_iff.mp h
        have hz : POfs.unsigned POfs.zero = 0 := rfl
        exact .ptr b POfs.zero n m m' (by rw [hz, Int.zero_sub]; exact hl) (by rw [hz, Int.zero_sub, Int.zero_add]; exact hf)
      · cases h
    · split at h
      · rename_i hv; subst hv; cases h; exact .null m
      · cases h
    · cases h
  · cases h

/-! ## Related memories -/

variable {w : World}

theorem Vptrofs_rel {n : Ptrofs} {v : Val} (h : w.rel (Vptrofs n) v) : v = Vptrofs n := by
  simp only [Vptrofs, Archi.ptr64, if_true] at h ⊢
  cases h; rfl

theorem Heap.malloc_sim (n : Ptrofs) : Sim w World.rel (Heap.malloc n w.left) (Heap.malloc n w.right) := by
  rintro ⟨v, m, X⟩ h
  obtain ⟨m₁, b, ha, hst, rfl, rfl⟩ := Heap.malloc_iff.mp h
  obtain ⟨u, hu, h₁, h₂, hb⟩ := alloc_sim w (-margin) (Int.le_refl (POfs.unsigned n))
  cases ha' : Mem.alloc w.right (-margin) (POfs.unsigned n) with
  | mk m₁' b' =>
  rw [ha] at h₁ hb
  rw [ha'] at h₂ hb
  dsimp only at h₁ h₂ hb
  subst h₁ h₂
  obtain ⟨m', hst', hi⟩ := Mem.store_mapped_inject u.inj hst hb (Val.inject_ptrofs _ n)
  rw [Int.add_zero] at hst'
  obtain ⟨z, hz, hmap, rfl, rfl⟩ := u.write hi (Mem.nextblock_store _ _ _ _ _ _ hst)
    (Mem.nextblock_store _ _ _ _ _ _ hst') fun b o k p => ⟨Mem.perm_store_2 _ _ _ _ _ _ hst' b o k p,
      Mem.perm_store_1 _ _ _ _ _ _ hst' b o k p⟩
  exact ⟨_, Heap.malloc_iff.mpr ⟨_, _, ha', hst', rfl, rfl⟩, z, w.le_trans hu hz, rfl, rfl, .nil,
    z.rel_ptr (hb.mono hz) _⟩

/-- `free` takes away permissions, but not those of an object of a function. -/
theorem Heap.free_sim {b b' : Block} (hb : w.maps b b') :
    Sim w World.rel (Heap.free b w.left) (Heap.free b' w.right) := by
  rintro ⟨v, m, X⟩ h
  obtain ⟨n, hl, hf, rfl, rfl⟩ := Heap.free_iff.mp h
  obtain ⟨x, hl', hx⟩ := Mem.load_inject w.inj hl hb
  cases Vptrofs_rel hx
  obtain ⟨m', hf', hi⟩ := Mem.free_parallel_inject w.inj hf hb
  simp only [Int.add_zero] at hl' hf'
  have hhead : perm w.right b' (-margin) .Max .Nonempty := by
    refine Mem.perm_cur_max _ _ _ _ (Mem.perm_implies _ _ _ _ _ _
      (Mem.free_range_perm _ _ _ _ _ hf' _ ⟨Int.le_refl _, ?_⟩) (.perm_F_any _))
    have := (I64.unsigned_range_2 n).1
    have : 0 < margin := size_chunk_pos _
    change _ < I64.unsigned n
    omega
  let u : World := ⟨w.map, m, m', w.ren, hi⟩
  have hu : w ≤ u := by
    refine ⟨fun h => h, fun h k => by rw [h] at k; contradiction, fun h => ?_, fun h => ?_, fun {c k} hv h => ?_⟩
    · exact Mem.valid_block_free_1 _ _ _ _ _ hf _ h
    · exact Mem.valid_block_free_1 _ _ _ _ _ hf' _ h
    · have hc : c ≠ b' := fun he => h.start _ (by have : 0 < margin := size_chunk_pos _; omega) (he ▸ hhead)
      exact h.of_iff fun o k p => ⟨Mem.perm_free_3 _ _ _ _ _ hf' _ _ _ _,
        Mem.perm_free_1 _ _ _ _ _ hf' _ _ _ _ (.inl hc)⟩
  exact ⟨_, Heap.free_iff.mpr ⟨n, hl', hf', rfl, rfl⟩, u, hu, rfl, rfl, .cons (.bytes hb) (.cons (.bytes hb) .nil), .val_inject_undef _⟩

theorem heap_natural (hX : X.Natural) : (heap X).Natural := by
  intro name sg w vs vs' hvs
  unfold heap
  split
  · split
    · cases hvs with
      | nil => exact .none
      | cons hv h => cases h with
        | nil =>
          intro r hr
          dsimp only at hr
          obtain ⟨n, hn, h⟩ := Option.bind_eq_some_iff.mp hr
          cases Heap.size_iff.mp hn
          cases Vptrofs_rel hv
          dsimp only
          rw [Heap.size_iff.mpr rfl]
          exact Heap.malloc_sim n r h
        | cons => exact .none
    · exact .none
  · split
    · split
      · cases hvs with
        | nil => exact .none
        | cons hv h => cases h with
          | cons => cases hv <;> exact .none
          | nil =>
            cases hv with
            | inject_ptr b o b' o' d hj he =>
              obtain ⟨_, h, hb⟩ := w.ptr_rel (.inject_ptr b o b' o' d hj he)
              cases h
              dsimp only
              split
              · exact Heap.free_sim hb
              · exact .none
            | inject_long n =>
              dsimp only
              split
              · exact Sim.done w.le_refl .nil (.val_inject_undef _)
              · exact .none
            | val_inject_undef => exact .none
            | _ => dsimp only; rw [if_neg nofun]; exact .none
      · exact .none
    · exact hX _ _ _ _ _ hvs

theorem allocator_natural (hX : X.Natural) : (allocator X).Natural := by
  intro name sg w vs vs' hvs
  unfold allocator
  split
  · exact .none
  · exact heap_natural hX _ _ _ _ _ hvs

theorem allocator_heap {r : Out Val} (h : allocator X name sg vs m = some r) : heap X name sg vs m = some r := by
  unfold allocator at h; split at h
  · cases h
  · exact h

/-! ## The two functions touch what their logs say -/

variable {calm : Calm}

/-- `malloc` changes nothing but the new block, which is not dead. -/
theorem Heap.malloc_local (n : Ptrofs) (hc : calm.dead = false) : Local (Heap.malloc n) calm := by
  refine After.of_plain ?_ fun m v m₂ L h => by
    obtain ⟨_, _, _, _, _, rfl⟩ := Heap.malloc_iff.mp h
    rfl
  intro m v m₂ L h
  obtain ⟨m₁, b, ha, hst, rfl, rfl⟩ := Heap.malloc_iff.mp h
  have hput := Mem.store_put hst
  have hb : b = m.nextblock := Mem.alloc_result _ _ _ _ _ ha
  have ha₁ : m₁ = (Mem.alloc m (-margin) (POfs.unsigned n)).1 := by rw [ha]
  have hframe : ∀ k, Pos.le k m.nextblock → Mem.Frame k (Writes []) m m₂ := fun k hk => by
    refine ((ha₁ ▸ alloc_frame (W := fun _ _ => False) m _ _ hk : Mem.Frame k _ m m₁).trans
      (hput.frame (W := fun c _ => c = b) fun _ _ _ => rfl)).mono fun c _ hc h => ?_
    rcases h with h | h
    · exact h.elim
    · subst h hb; exact absurd (Pos.lt_le_trans hc hk) (Pos.lt_irrefl _)
  refine ⟨fun _ _ h => absurd h Reads.nil, fun _ _ h => absurd h Writes.nil, fun k hk => (hframe k hk).rest,
    fun _ => (hframe _ (Pos.le_refl _)).access, fun h => (by rw [hc] at h; cases h), fun F m' hs _ => ?_⟩
  have hs : Mem.Agree (fun b o => F b o ∨ ¬ valid_block m b) m m' :=
    hs.mono fun _ _ hv h => h.resolve_right fun h => h hv
  obtain ⟨hs₁, he⟩ := alloc_same hs (-margin) (POfs.unsigned n)
  rw [← ha₁, ha] at *
  obtain ⟨m₂', hst', hs₂⟩ := hs₁.store hst fun _ _ _ => .inr (hb ▸ Pos.lt_irrefl _)
  exact ⟨m₂', Heap.malloc_iff.mpr ⟨_, b, Prod.ext rfl he, hst', rfl, rfl⟩, hs₂.mono fun _ _ _ h => .inl h⟩

theorem free_reads {b c : Block} {n o : Int} (h : -margin ≤ o ∧ o < 0) (e : c = b) :
    Reads [.bytes .read b (-margin) 0, .bytes .write b (-margin) n] c o :=
  e ▸ ⟨_, _, .head _, h.1, h.2⟩

theorem free_writes {b c : Block} {n o : Int} :
    Writes [.bytes .read b (-margin) 0, .bytes .write b (-margin) n] c o ↔ c = b ∧ -margin ≤ o ∧ o < n := by
  constructor
  · rintro ⟨k, _, _, hk, h, ho⟩
    simp only [List.mem_cons, Access.bytes.injEq, List.not_mem_nil, or_false] at h
    rcases h with ⟨rfl, -⟩ | ⟨-, rfl, rfl, rfl⟩
    · exact absurd rfl hk
    · exact ⟨rfl, ho⟩
  · rintro ⟨rfl, ho⟩
    exact ⟨.write, _, _, nofun, .tail _ (.head _), ho⟩

/-- `free` changes only the permissions of its block. -/
theorem Heap.free_local (b : Block) (hc : calm.same = false) : Local (Heap.free b) calm := by
  refine After.of_plain ?_ fun m v m₁ L h => by
    obtain ⟨_, _, _, _, rfl⟩ := Heap.free_iff.mp h
    rfl
  intro m v m₁ L h
  obtain ⟨n, hl, hf, rfl, rfl⟩ := Heap.free_iff.mp h
  have hn := (I64.unsigned_range_2 n).1
  have hm : 0 < margin := size_chunk_pos _
  have hv : valid_block m b := Mem.valid_access_valid_block _ _ _ _
    (Mem.valid_access_implies _ _ _ _ _ _ (Mem.load_valid_access _ _ _ _ _ hl) (by constructor))
  have hr : Mem.range_perm m b (-margin) (POfs.unsigned n) .Cur .Freeable := Mem.free_range_perm _ _ _ _ _ hf
  have he : m₁ = Mem.unchecked_free m b (-margin) (POfs.unsigned n) := Mem.free_result _ _ _ _ _ hf
  have hother : ∀ c, c ≠ b → PMap.get c m₁.mem_access = PMap.get c m.mem_access := fun c hc => by
    rw [he]; simp only [Mem.unchecked_free, PMap.gso _ _ _ _ hc]
  refine ⟨fun _ _ h => absurd h Reads.nil, fun _ _ h => absurd h Writes.nil, fun k hk => ⟨?_, ?_, ?_, ?_, ?_⟩,
    fun h => (by rw [hc] at h; cases h), fun _ c hc => ?_, fun F m' hs hF => ?_⟩
  · rw [he]; exact Pos.le_refl _
  · intro c _ h
    exact hother c fun e => h (free_writes.mpr ⟨e, Int.le_refl _, by change _ < POfs.unsigned n; change 0 ≤ POfs.unsigned n at hn; omega⟩)
  · intro c o _ h
    by_cases e : c = b
    · subst e
      rw [he]
      simp only [Mem.unchecked_free, PMap.gss]
      funext k
      rw [if_neg]
      intro h'
      exact h (free_writes.mpr ⟨rfl, h'⟩)
    · rw [hother c e]
  · exact fun c o k p _ h => Mem.perm_free_3 _ _ _ _ _ hf _ _ _ _ h
  · intro c o _ _; rw [he]; rfl
  · rw [hother c fun e => hc (e ▸ hv)]
    exact Mem.Dead.refl m c hc
  · obtain ⟨m₁', hf', h₁⟩ := free_same hs hf fun o h₁ h₂ => hF b o (.inr (free_writes.mpr ⟨rfl, h₁, h₂⟩))
    refine ⟨m₁', Heap.free_iff.mpr ⟨n, ?_, hf', rfl, rfl⟩, h₁⟩
    rw [hs.load fun i h₁ h₂ => hF b i (.inl (free_reads ⟨h₁, ?_⟩ rfl))]
    · exact hl
    · change i < -margin + margin at h₂; omega

/-- A weaker property than that of `X`. -/
theorem Model.Local.weaken {calm' : Calm} (hX : X.Local calm) (h₁ : calm'.same = true → calm.same = true)
    (h₂ : calm'.dead = true → calm.dead = true) : X.Local calm' := fun name sg vs m a m₁ L h =>
  let ⟨r, w, f, s, d, e⟩ := hX name sg vs m a m₁ L h
  ⟨r, w, f, fun h => s (h₁ h), fun h => d (h₂ h), e⟩

theorem heap_local (hX : X.Local calm) : (heap X).Local ⟨false, false⟩ := by
  intro name sg vs
  unfold heap
  split
  · split
    · split
      · exact After.fixed fun n _ => Heap.malloc_local n rfl
      · exact .none
    · exact .none
  · split
    · split
      · split
        · split
          · exact Heap.free_local _ rfl
          · exact .none
        · split
          · exact .pure
          · exact .none
        · exact .none
      · exact .none
    · exact hX.weaken (by simp) (by simp) name sg vs

/-- Without `free` the permissions of the old blocks stay. -/
theorem allocator_local (hX : X.Local calm) (hc : calm.same = true) : (allocator X).Local ⟨true, false⟩ := by
  intro name sg vs
  unfold allocator
  split
  · exact .none
  · rename_i hf
    unfold heap
    split
    · split
      · split
        · exact After.fixed fun n _ => Heap.malloc_local n rfl
        · exact .none
      · exact .none
    · exact hX.weaken (fun _ => hc) (by simp) name sg vs

end LCC.Cparser.CSemantics.Objects
