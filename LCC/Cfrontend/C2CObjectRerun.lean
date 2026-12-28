/-
  A call from a memory in which other integers stand in the slots that the
  call only updates. The order proof needs it where two operands update the
  same slot: the second one starts from the integer that the first leaves.

  `shiftAll` is that memory. `Reruns` is the one fact about the typed
  semantics that remains: the run from that memory gives the same value and
  log, and leaves the integers moved alike. `call_rerun` derives from it
  what `site_arena` uses about a call (the statement of `call_bumped`): the
  world of the caller with the integers copied to the other side is again
  a world.

  `RerunsBytes` is the same fact in the form in which the typed semantics
  can state it, by the bytes of the integers (`Reruns.of_bytes`).

  `Shifts.of_bytes` does the same for the other fact about a call, that it
  moves the integers in the slots that it only updates (`call_shifts`).

  On this branch the logs have no updates. Then the other memory has the
  same cells, and `RerunsBytes` follows from the locality of the typed
  semantics (`call_bytes`). `call_bumped` is `call_rerun` with it. With
  updates in the logs only `call_bytes` needs a new proof, and
  `call_reruns` the fact that a slot which a log only updates has the bytes
  of an integer before the run.
-/
import LCC.Cfrontend.C2CObjectMove

namespace LCC.Cfrontend.C2CProof.Objects
open Cparser
open Cparser.CSemantics.Objects hiding Local World Room join events_append
open Mem (valid_block perm Renaming)

/-! ## The integers of several slots moved -/

/-- The memory with the integer of each slot `r` of `l` moved by `amt r`. -/
def shiftAll (amt : Slot → Int) : List Slot → Mem → Mem
  | [], m => m
  | r :: l, m => shiftAll amt l (shift r (amt r) m)

variable {amt : Slot → Int}

theorem shiftAll_access : ∀ (l : List Slot) (m : Mem), (shiftAll amt l m).mem_access = m.mem_access
  | [], _ => rfl
  | r :: l, m => by rw [shiftAll, shiftAll_access l, shift_access]

theorem shiftAll_next : ∀ (l : List Slot) (m : Mem), (shiftAll amt l m).nextblock = m.nextblock
  | [], _ => rfl
  | r :: l, m => by rw [shiftAll, shiftAll_next l, shift_next]

/-- Outside of the slots nothing changes. -/
theorem shiftAll_out {b : Block} {o : Int} : ∀ (l : List Slot) (m : Mem), (∀ r ∈ l, ¬ r.has b o) →
    view (shiftAll amt l m) b o = view m b o
  | [], _, _ => rfl
  | r :: l, m, h => by
    rw [shiftAll, shiftAll_out l _ fun q hq => h q (List.mem_cons_of_mem _ hq), view_shift,
      bump_out (h r (List.mem_cons_self ..))]

/-- A slot that is listed once and shares no byte with another one has its
    integer moved. -/
theorem shiftAll_on {r : Slot} (l : List Slot) : ∀ (m : Mem), r ∈ l → l.Nodup →
    (∀ q ∈ l, Meets r q → q = r) → On r (view (shiftAll amt l m)) (bump r (amt r) (view m)) := by
  induction l with
  | nil => intro m hr; cases hr
  | cons q l ih =>
    intro m hr hd hm
    rw [shiftAll]
    by_cases e : r = q
    · subst e
      have hn : r ∉ l := (List.nodup_cons.mp hd).1
      intro b o hb
      have out : ∀ q ∈ l, ¬ q.has b o := fun q hq hq' => by
        have e : q = r := hm q (List.mem_cons_of_mem _ hq) ⟨b, o, hb, hq'⟩
        exact hn (e ▸ hq)
      rw [shiftAll_out l _ out, view_shift]
    · have hr' : r ∈ l := (List.mem_cons.mp hr).resolve_left e
      have h := ih (shift q (amt q) m) hr' (List.nodup_cons.mp hd).2 fun q' hq' =>
        hm q' (List.mem_cons_of_mem _ hq')
      rw [view_shift] at h
      have step : On r (bump q (amt q) (view m)) (view m) := fun b o hb =>
        bump_out (fun hq => e (hm q (List.mem_cons_self ..) ⟨b, o, hb, hq⟩).symm) _ _
      exact h.trans (step.shift _)

/-! ## Slots from their bytes

The typed semantics states what an update does to a range by the bytes of
the integers before and after it. These two lemmas give the form of the
order proof. -/

/-- The integer of a slot after a move, from the bytes on both sides. -/
theorem On.of_bytes {r : Slot} {σ τ : Cells} {bs : List Byte} {d : Int}
    (hp : proj_bytes (bytes r.n r.lo (data σ r.b)) = some bs)
    (ha : ∀ o, r.lo ≤ o → o < r.lo + r.n →
      (τ r.b o).perm = (σ r.b o).perm ∧ (τ r.b o).all = (σ r.b o).all)
    (hb : bytes r.n r.lo (data τ r.b) = inj_bytes (encode_int r.n (decode_int bs + d))) :
    On r τ (bump r d σ) := by
  rintro b o ⟨rfl, h₁, h₂⟩
  rw [bump_of hp]
  have hlen : (inj_bytes (encode_int r.n (decode_int bs + d))).length = r.n := by rw [← hb, bytes_length]
  apply Cell.ext
  · show (τ r.b o).val = (put σ r.b r.lo _ r.b o).val
    unfold put
    rw [if_pos ⟨rfl, h₁, by rw [hlen]; exact h₂⟩, ← hb]
    show _ = (bytes r.n r.lo (data τ r.b)).getD (o - r.lo).toNat .Undef
    rw [bytes_getD _ _ _ _ (by omega)]
    simp only [data]; congr 2; omega
  · rw [(put_perm ..).1]; exact (ha o h₁ h₂).1
  · rw [(put_perm ..).2]; exact (ha o h₁ h₂).2

/-- The same from the two integers. -/
theorem On.of_ints {r : Slot} {σ τ : Cells} {x d : Int}
    (hσ : bytes r.n r.lo (data σ r.b) = inj_bytes (encode_int r.n x))
    (ha : ∀ o, r.lo ≤ o → o < r.lo + r.n →
      (τ r.b o).perm = (σ r.b o).perm ∧ (τ r.b o).all = (σ r.b o).all)
    (hτ : bytes r.n r.lo (data τ r.b) = inj_bytes (encode_int r.n (x + d))) : On r τ (bump r d σ) :=
  On.of_bytes (bs := encode_int r.n x) (by rw [hσ]; exact proj_inj_bytes _) ha (by
    rw [hτ, encode_int_congr (n := r.n) (x := decode_int (encode_int r.n x) + d) (y := x + d)
      (by rw [decode_encode_int, Int.emod_add_emod])])

/-- `Shifts` from the bytes, the form in which the typed semantics states
    what a run does to a range that its log only updates: the range starts
    at an offset that is not negative, keeps its permissions, and has the
    bytes of an integer before and after the run. -/
theorem Shifts.of_bytes {m m₁ : Mem} {Z : Log} (past : Past m m₁ Z)
    (H : ∀ r, valid_block m r.b → Only Z r → Upd Z r → 0 ≤ r.lo ∧
      (∀ o, r.lo ≤ o → o < r.lo + r.n → PMap.get r.b m₁.mem_access o = PMap.get r.b m.mem_access o) ∧
      ∃ bs e, proj_bytes (bytes r.n r.lo (contents m r.b)) = some bs ∧
        bytes r.n r.lo (contents m₁ r.b) = inj_bytes (encode_int r.n (decode_int bs + e))) :
    Shifts m m₁ Z := by
  intro r hv ho
  by_cases hu : Upd Z r
  · obtain ⟨h0, ha, bs, e, hbs, hb⟩ := H r hv ho hu
    refine ⟨e, On.of_bytes (σ := view m) (τ := view m₁) hbs (fun o h₁ h₂ => ⟨ha o h₁ h₂, ?_⟩) hb⟩
    have hm : 0 < margin := size_chunk_pos _
    change (if o = -margin then PMap.get r.b m₁.mem_access else fun _ _ => none) =
      (if o = -margin then PMap.get r.b m.mem_access else fun _ _ => none)
    rw [if_neg (by omega), if_neg (by omega)]
  · exact ⟨0, fun b o hb => by
      rw [bump_zero]; exact hb.1 ▸ past.same r.b o hv (ho.still hu (hb.1 ▸ hb))⟩

/-! ## The call from the other memory -/

/-- The fact about a typed computation `c` with the run `c m = (v, L₁, Z)`
    that `call_rerun` takes: from a memory `U` that differs from `m` only by
    other integers in slots that the log `Z` updates, and by another integer
    only where the log does nothing else with the slot, the computation gives
    the same value and log, and its memory differs from `L₁` by the same
    amounts in these slots, and nowhere else. The contents are compared at
    the bytes that exist after the run: the typed semantics says nothing
    about the others. -/
def Reruns (c : Mem → Option (Val × Mem × Log)) (m L₁ : Mem) (v : Val) (Z : Log) : Prop :=
  ∀ (amt : Slot → Int) (U : Mem), (∀ r, Ups m Z r → amt r = 0 ∨ Only Z r) →
    U.nextblock = m.nextblock → U.mem_access = m.mem_access →
    (∀ r, Ups m Z r → On r (view U) (bump r (amt r) (view m))) →
    (∀ b o, ¬ covers (Ups m Z) b o → view U b o = view m b o) →
    ∃ L, c U = some (v, L, Z) ∧ L.nextblock = L₁.nextblock ∧
      (∀ b, PMap.get b L.mem_access = PMap.get b L₁.mem_access) ∧
      (∀ r, Ups m Z r → ∀ b o, r.has b o → Mem.perm L₁ b o .Max .Nonempty →
        contents L b o = (bump r (amt r) (view L₁) b o).val) ∧
      ∀ b o, ¬ covers (Ups m Z) b o → Mem.perm L₁ b o .Max .Nonempty → contents L b o = contents L₁ b o

/-- `Reruns` in the form in which the typed semantics can state it: a set
    `P` of slots with amounts, each slot in a block of `m`, updated by the
    log and touched by nothing else in it, with the bytes of an integer in
    `m`; and a memory `U` that differs from `m` by the contents of these
    slots, which hold the integers moved by the amounts. The run from `U`
    gives the same value and log, and its memory differs from `L₁` by the
    same amounts: every slot of `P` has the bytes of an integer after both
    runs. -/
def RerunsBytes (c : Mem → Option (Val × Mem × Log)) (m L₁ : Mem) (v : Val) (Z : Log) : Prop :=
  ∀ (P : Slot → Int → Prop) (U : Mem),
    (∀ r d, P r d → valid_block m r.b ∧ Upd Z r ∧ Only Z r ∧
      ∃ bs, proj_bytes (bytes r.n r.lo (contents m r.b)) = some bs) →
    U.nextblock = m.nextblock → (∀ b, PMap.get b U.mem_access = PMap.get b m.mem_access) →
    (∀ b o, (∀ r d, P r d → ¬ r.has b o) → contents U b o = contents m b o) →
    (∀ r d bs, P r d → proj_bytes (bytes r.n r.lo (contents m r.b)) = some bs →
      bytes r.n r.lo (contents U r.b) = inj_bytes (encode_int r.n (decode_int bs + d))) →
    ∃ L, c U = some (v, L, Z) ∧ L.nextblock = L₁.nextblock ∧
      (∀ b, PMap.get b L.mem_access = PMap.get b L₁.mem_access) ∧
      (∀ b o, (∀ r d, P r d → ¬ r.has b o) → Mem.perm L₁ b o .Max .Nonempty →
        contents L b o = contents L₁ b o) ∧
      ∀ r d bs, P r d → proj_bytes (bytes r.n r.lo (contents m r.b)) = some bs →
        ∃ e, bytes r.n r.lo (contents L₁ r.b) = inj_bytes (encode_int r.n (decode_int bs + e)) ∧
          bytes r.n r.lo (contents L r.b) = inj_bytes (encode_int r.n (decode_int bs + e + d))

/-- `Reruns` from the bytes form, if a slot that the log only updates has
    the bytes of an integer before the run. -/
theorem Reruns.of_bytes {c : Mem → Option (Val × Mem × Log)} {m L₁ : Mem} {v : Val} {Z : Log}
    (H : RerunsBytes c m L₁ v Z)
    (solid : ∀ r, Ups m Z r → Only Z r → ∃ bs, proj_bytes (bytes r.n r.lo (contents m r.b)) = some bs) :
    Reruns c m L₁ v Z := by
  intro amt U hamt hUn hUa hUs hUo
  have only : ∀ {r}, Ups m Z r → amt r ≠ 0 → Only Z r := fun hr h0 => (hamt _ hr).resolve_left h0
  let P : Slot → Int → Prop := fun r d => Ups m Z r ∧ amt r ≠ 0 ∧ d = amt r
  -- a byte outside of the slots with another integer
  have out : ∀ {b o}, (∀ r d, P r d → ¬ r.has b o) → view U b o = view m b o := by
    intro b o h
    by_cases hcov : covers (Ups m Z) b o
    · obtain ⟨r, hr, hx⟩ := hcov
      have h0 : amt r = 0 := Classical.byContradiction fun h0 => h r (amt r) ⟨hr, h0, rfl⟩ hx
      have := hUs r hr b o hx
      rwa [h0, bump_zero] at this
    · exact hUo b o hcov
  obtain ⟨L, hL, hLn, hLa, hLo, hLs⟩ := H P U
    (fun r d hP => ⟨hP.1.1, hP.1.2, only hP.1 hP.2.1, solid r hP.1 (only hP.1 hP.2.1)⟩) hUn
    (fun b => by rw [hUa]) (fun b o h => congrArg Cell.val (out h))
    (fun r d bs hP hbs => by
      obtain ⟨hr, _, hd⟩ := hP
      subst hd
      have := (hUs r hr).listed
      rw [bump_bytes (σ := view m) hbs (amt r)] at this
      exact this)
  refine ⟨L, hL, hLn, hLa, fun r hr b o hx hp => ?_,
    fun b o hcov hp => hLo b o (fun r d hP hx => hcov ⟨r, hP.1, hx⟩) hp⟩
  by_cases h0 : amt r = 0
  · rw [h0, bump_zero]
    refine hLo b o (fun q d hP hxq => ?_) hp
    have e : r = q := (only hP.1 hP.2.1).2 r hr.2 ⟨b, o, hxq, hx⟩
    exact hP.2.1 (e ▸ h0)
  · obtain ⟨bs, hbs⟩ := solid r hr (only hr h0)
    obtain ⟨e, h₁, h₂⟩ := hLs r (amt r) bs ⟨hr, h0, rfl⟩ hbs
    have on : On r (view L) (bump r (amt r) (view L₁)) :=
      On.of_ints (σ := view L₁) (τ := view L) (x := decode_int bs + e) (d := amt r) h₁
        (fun o _ _ => ⟨by
          change PMap.get r.b L.mem_access o = PMap.get r.b L₁.mem_access o
          rw [hLa], by
          change (if o = -margin then PMap.get r.b L.mem_access else fun _ _ => none) =
            (if o = -margin then PMap.get r.b L₁.mem_access else fun _ _ => none)
          rw [hLa]⟩) h₂
    exact congrArg Cell.val (on b o hx)

section
variable {X : Model} {N : Names} {Λ : Layout} {code : Block → Option Callee} {n : Nat}
  {w u : World} {σ : Cells} {b : Block} {t : Ctypes.type} {vs : List Val} {v : Val} {L₁ : Mem} {Z : Log}

/-- The statement of `call_bumped` from `Reruns`: the caller has other
    integers in the slots that the call only updates. The world for the run
    is the one of the caller with these integers on both sides. -/
theorem call_rerun {σ' : Cells} (hu : w ≤ u)
    (hR : Reruns (callWith X N Λ code n b t vs) u.left L₁ v Z)
    (hσ : ∀ c i, valid_block u.left c → Reads Z c i ∨ Sets Z c i → σ c i = view u.left c i)
    (hn : ∀ r, Ups u.left Z r → ∃ d, On r σ (bump r d (view u.left)) ∧
      (d = 0 ∨ Clean (Rd u.left L₁ Z) (Ups u.left Z) r))
    (C : Carried (view u.left) (view L₁) σ σ' (Rd u.left L₁ Z) (Wr u.left L₁ Z) (Ups u.left Z)) :
    ∃ (u' : World) (L : Mem), u'.map = u.map ∧ w ≤ u' ∧
      callWith X N Λ code n b t vs u'.left = some (v, L, Z) ∧
      (∀ c i, valid_block u'.left c → Touches Z c i → σ c i = view u'.left c i) ∧
      (∀ c, valid_block u'.left c ↔ valid_block u.left c) ∧ (∀ c, valid_block L c ↔ valid_block L₁ c) ∧
      ∀ c i, Wr u.left L₁ Z c i → (σ' c i).perm = (view L c i).perm ∧ (σ' c i).all = (view L c i).all ∧
        ((view L c i).may .Cur .Readable → (σ' c i).val = (view L c i).val) := by
  classical
  -- the amount for each slot
  let amt : Slot → Int := fun r => if h : Ups u.left Z r then Classical.choose (hn r h) else 0
  have hamt : ∀ r, Ups u.left Z r → On r σ (bump r (amt r) (view u.left)) ∧
      (amt r = 0 ∨ Clean (Rd u.left L₁ Z) (Ups u.left Z) r) := by
    intro r hr
    have := Classical.choose_spec (hn r hr)
    simp only [amt, dif_pos hr]
    exact this
  have clean : ∀ {r}, Ups u.left Z r → amt r ≠ 0 → Clean (Rd u.left L₁ Z) (Ups u.left Z) r :=
    fun hr h0 => ((hamt _ hr).2).resolve_left h0
  -- the slots with another integer, each once
  obtain ⟨l₀, hl₀⟩ := Upd.list Z
  let l := (l₀.filter fun r => decide (Ups u.left Z r ∧ amt r ≠ 0)).dedup
  have hl : ∀ r, r ∈ l ↔ Ups u.left Z r ∧ amt r ≠ 0 := by
    intro r
    simp only [l, List.mem_dedup, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨hl₀ r h.1.2, h⟩⟩
  have hnd : l.Nodup := List.nodup_dedup _
  -- the memory of the caller
  let U := shiftAll amt l u.left
  have hUn : U.nextblock = u.left.nextblock := shiftAll_next ..
  have hUa : U.mem_access = u.left.mem_access := shiftAll_access ..
  have hUs : ∀ r, Ups u.left Z r → On r (view U) (bump r (amt r) (view u.left)) := by
    intro r hr
    by_cases h0 : amt r = 0
    · rw [h0, bump_zero]
      intro c i hc
      exact shiftAll_out l _ fun q hq hq' => by
        have hq₂ := (hl q).mp hq
        have e : r = q := (clean hq₂.1 hq₂.2).2 r hr ⟨c, i, hq', hc⟩
        exact hq₂.2 (e ▸ h0)
    · exact shiftAll_on l _ ((hl r).mpr ⟨hr, h0⟩) hnd fun q hq hm => (clean hr h0).2 q ((hl q).mp hq).1 hm
  have hUo : ∀ c i, ¬ covers (Ups u.left Z) c i → view U c i = view u.left c i := fun c i hn =>
    shiftAll_out l _ fun q hq hq' => hn ⟨q, ((hl q).mp hq).1, hq'⟩
  obtain ⟨L, hc', hLn, hLa, hLs, hLo⟩ := hR amt U
    (fun r hr => (hamt r hr).2.imp_right fun hc => Ups.only hc hr.1) hUn hUa hUs hUo
  -- the world with these integers on both sides
  have permU : ∀ {c o k p}, Mem.perm U c o k p ↔ Mem.perm u.left c o k p := by
    intro c o k p; unfold Mem.perm; rw [hUa]
  have permR : ∀ {c o k p}, Mem.perm (cover u.map U l₀ u.right) c o k p ↔ Mem.perm u.right c o k p := by
    intro c o k p; unfold Mem.perm; rw [cover_access]
  have validR : ∀ {c}, valid_block u.right c → valid_block (cover u.map U l₀ u.right) c := by
    intro c hc; unfold Mem.valid_block; rw [cover_next]; exact hc
  have validU : ∀ {c}, valid_block U c ↔ valid_block u.left c := by
    intro c; unfold Mem.valid_block; rw [hUn]
  have inj : Mem.inject u.map U (cover u.map U l₀ u.right) := u.ren.inject
    (fun c c' o k p hc h => permR.mpr (by simpa using Mem.perm_inject hc u.inj (permU.mp h)))
    (fun c c' o hc h => by
      change memval_inject _ (contents U c o) (contents (cover u.map U l₀ u.right) c' o)
      by_cases hd : ∃ q ∈ l₀, q.has c o ∧ ∃ bs, proj_bytes (bytes q.n q.lo (contents U q.b)) = some bs
      · obtain ⟨q, hq, ⟨rfl, h₁, h₂⟩, bs, hbs⟩ := hd
        rw [cover_at u.ren.inj hc hbs h₁ h₂ l₀ _ hq]
        obtain ⟨x, hx⟩ := slot_byte hbs h₁ h₂
        rw [hx]; constructor
      · have e : contents (cover u.map U l₀ u.right) c' o = contents u.right c' o :=
          cover_keep l₀ _ (fun q hq δ bs hf hbs h₁ h₂ =>
            absurd ⟨q, hq, ⟨u.ren.inj hc hf, h₁, h₂⟩, bs, hbs⟩ hd) rfl
        have e₂ : contents U c o = contents u.left c o := by
          by_cases hcov : covers (Ups u.left Z) c o
          · obtain ⟨q, hq, hx⟩ := hcov
            have hnone : proj_bytes (bytes q.n q.lo (data (view U) q.b)) = none := by
              cases hbs : proj_bytes (bytes q.n q.lo (data (view U) q.b)) with
              | none => rfl
              | some bs => exact absurd ⟨q, hl₀ q hq.2, hx, bs, hbs⟩ hd
            exact congrArg Cell.val ((hUs q hq).none hnone c o hx)
          · exact congrArg Cell.val (hUo c o hcov)
        rw [e, e₂]
        simpa [contents] using u.inj.mi_inj.mi_memval _ _ _ _ hc (permU.mp h))
    (fun c hc => u.inj.mi_freeblocks c (mt validU.mpr hc))
    (fun c c' d h => validR (Mem.valid_block_inject_2 h u.inj))
    (fun c c' o k p hc h => by
      have := u.inj.mi_perm_inv _ _ _ _ _ _ hc (by simpa using permR.mp h)
      exact this.imp permU.mpr (mt permU.mp))
  let u' : World := ⟨u.map, U, cover u.map U l₀ u.right, u.ren, inj⟩
  have hz : u ≤ u' := ⟨fun h => h, fun h k => by rw [h] at k; contradiction, fun h => validU.mpr h,
    fun h => validR h, fun _ h => h.of_iff fun _ _ _ => permR⟩
  refine ⟨u', L, rfl, World.le_trans hu hz, hc', ?_, fun c => validU,
    fun c => by unfold Mem.valid_block; rw [hLn], ?_⟩
  · intro c i hv ht
    change σ c i = view U c i
    by_cases hcov : covers (Ups u.left Z) c i
    · obtain ⟨r, hr, hx⟩ := hcov
      rw [(hamt r hr).1 c i hx, hUs r hr c i hx]
    · rw [hUo c i hcov]
      refine hσ c i (validU.mp hv) ?_
      rcases ht with ht | ht
      · exact .inl ht
      · rcases writes_cases ht with ht | ⟨r, hr, hx⟩
        · exact .inr ht
        · exact absurd ⟨r, ⟨hx.1 ▸ validU.mp hv, hr⟩, hx⟩ hcov
  · intro c i hw
    have same : (view L₁ c i).perm = (view L c i).perm ∧ (view L₁ c i).all = (view L c i).all := by
      constructor
      · change PMap.get c L₁.mem_access i = PMap.get c L.mem_access i
        rw [hLa c]
      · change (if i = -margin then PMap.get c L₁.mem_access else fun _ _ => none) =
          (if i = -margin then PMap.get c L.mem_access else fun _ _ => none)
        rw [hLa c]
    have alive : (view L c i).may .Cur .Readable → Mem.perm L₁ c i .Max .Nonempty := fun hp => by
      have hp' : Mem.perm L₁ c i .Cur .Readable := by
        change Mem.perm_order' (PMap.get c L.mem_access i .Cur) .Readable at hp
        rw [hLa c] at hp
        exact hp
      exact Mem.perm_cur_max _ _ _ _ (Mem.perm_implies _ _ _ _ _ _ hp' (by constructor))
    by_cases hcov : covers (Ups u.left Z) c i
    · obtain ⟨r, hr, hx⟩ := hcov
      rw [C.moved r (amt r) hr (hamt r hr).1 (hamt r hr).2 c i hx]
      have hb := bump_perm r (amt r) (view L₁) c i
      exact ⟨hb.1.trans same.1, hb.2.trans same.2, fun hp => (hLs r hr c i hx (alive hp)).symm⟩
    · rw [C.same c i hw hcov]
      exact ⟨same.1, same.2, fun hp => (hLo c i hcov (alive hp)).symm⟩

/-! ## The two facts about a typed call

They are all that the order proof takes from the typed semantics about
updates: `call_shifts` and `call_bytes`. On this branch the logs have no
updates, and both hold for that reason. -/

/-- A call moves the integers in the slots that it only updates. With
    updates in the logs, the last argument is the fact to take from the
    typed semantics. -/
theorem call_shifts {calm : Calm} {m : Mem} (hX : X.Local calm) (hp : Flat code)
    (hc : callWith X N Λ code n b t vs m = some (v, L₁, Z)) : Shifts m L₁ Z :=
  Shifts.of_bytes (local_past (callWith_local hX hp n b t vs) hc) fun _ _ _ hu => absurd hu Upd.never

/-- `RerunsBytes` on this branch, where the logs have no updates: the other
    memory has the same cells, and the typed semantics is local. With updates
    in the logs this is the fact to take from the typed semantics. -/
theorem call_bytes {calm : Calm} {m : Mem} (hX : X.Local calm) (hp : Flat code)
    (hc : callWith X N Λ code n b t vs m = some (v, L₁, Z)) :
    RerunsBytes (callWith X N Λ code n b t vs) m L₁ v Z := by
  intro P U hP hUn hUa hUo _
  have empty : ∀ r d, ¬ P r d := fun r d h => Upd.never (hP r d h).2.1
  have same : ∀ c i, view U c i = view m c i := fun c i => by
    apply Cell.ext
    · exact hUo c i fun r d h => absurd h (empty r d)
    · change PMap.get c U.mem_access i = PMap.get c m.mem_access i
      rw [hUa c]
    · change (if i = -margin then PMap.get c U.mem_access else fun _ _ => none) =
        (if i = -margin then PMap.get c m.mem_access else fun _ _ => none)
      rw [hUa c]
  have hl : Cparser.CSemantics.Objects.Local (callWith X N Λ code n b t vs) calm :=
    callWith_local hX hp n b t vs
  have agree : Mem.Agree (Touches Z) m U :=
    ⟨hUn, fun c o _ => by rw [hUa c], fun c _ => hUa c, fun c o _ _ => congrArg Cell.val (same c o)⟩
  obtain ⟨L, hL, ha⟩ := hl.fresh hc agree fun _ _ h => h
  have p₁ : Past m L₁ Z := local_past hl hc
  have p₂ : Past U L Z := local_past hl hL
  have validU : ∀ {c}, valid_block m c → valid_block U c := by
    intro c hc; unfold Mem.valid_block; rw [hUn]; exact hc
  have cell : ∀ c o, valid_block m c → ¬ Writes Z c o → view L c o = view L₁ c o := fun c o hv hw =>
    (p₂.same c o (validU hv) hw).trans ((same c o).trans (p₁.same c o hv hw).symm)
  refine ⟨L, hL, ha.next, fun c => ?_, fun c o _ hperm => ?_, fun r d _ h => absurd h (empty r d)⟩
  · funext o
    by_cases hv : valid_block m c
    · by_cases hw : Writes Z c o
      · exact ha.byte c o (.inl (.inr hw))
      · exact congrArg Cell.perm (cell c o hv hw)
    · exact ha.byte c o (.inr hv)
  · by_cases hv : valid_block m c
    · by_cases hw : Writes Z c o
      · exact ha.contents c o hperm (.inl (.inr hw))
      · exact congrArg Cell.val (cell c o hv hw)
    · exact ha.contents c o hperm (.inr hv)

/-- `Reruns` for a call. The second argument says that a slot that the log
    only updates has the bytes of an integer before the run; on this branch
    there is no such slot. -/
theorem call_reruns {calm : Calm} {m : Mem} (hX : X.Local calm) (hp : Flat code)
    (hc : callWith X N Λ code n b t vs m = some (v, L₁, Z)) :
    Reruns (callWith X N Λ code n b t vs) m L₁ v Z :=
  Reruns.of_bytes (call_bytes hX hp hc) fun _ hr _ => absurd hr.2 Upd.never

/-- The call when the caller has other integers in the slots that the call
    only updates: the typed run from a memory with these integers gives the
    same value and log, and leaves the integers moved alike. The cells after
    it are compared as far as a memory shows them: the permissions, and the
    contents that can be read. -/
theorem call_bumped {calm : Calm} (hX : X.Local calm) (hp : Flat code) {σ' : Cells} (hu : w ≤ u)
    (hc : callWith X N Λ code n b t vs u.left = some (v, L₁, Z))
    (hσ : ∀ c i, valid_block u.left c → Reads Z c i ∨ Sets Z c i → σ c i = view u.left c i)
    (hn : ∀ r, Ups u.left Z r → ∃ d, On r σ (bump r d (view u.left)) ∧
      (d = 0 ∨ Clean (Rd u.left L₁ Z) (Ups u.left Z) r))
    (C : Carried (view u.left) (view L₁) σ σ' (Rd u.left L₁ Z) (Wr u.left L₁ Z) (Ups u.left Z)) :
    ∃ (u' : World) (L : Mem), u'.map = u.map ∧ w ≤ u' ∧
      callWith X N Λ code n b t vs u'.left = some (v, L, Z) ∧
      (∀ c i, valid_block u'.left c → Touches Z c i → σ c i = view u'.left c i) ∧
      (∀ c, valid_block u'.left c ↔ valid_block u.left c) ∧ (∀ c, valid_block L c ↔ valid_block L₁ c) ∧
      ∀ c i, Wr u.left L₁ Z c i → (σ' c i).perm = (view L c i).perm ∧ (σ' c i).all = (view L c i).all ∧
        ((view L c i).may .Cur .Readable → (σ' c i).val = (view L c i).val) :=
  call_rerun hu (call_reruns hX hp hc) hσ hn C

end

end LCC.Cfrontend.C2CProof.Objects
