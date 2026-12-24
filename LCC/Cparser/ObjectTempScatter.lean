/-
  Literals in the initializer of a local object and the assignments of
  `scatter`. On the left the literal is a new block, which is then copied to
  the object. On the right the same values are stored in the object at once.
-/
import LCC.Cparser.ObjectTempPass
import LCC.Cparser.ObjectTwin

namespace LCC.Cparser.CSemantics.Objects.Temp
open Mem (perm valid_block Beside Kept Wrote)
open Ctypes (access_mode type_is_volatile)

variable {w : World} {Γ Γ' : Ctx} {x : Nat} {a a₀ b c : Block} {d n q : Int} {m m₁ m₂ m' m₁' : Mem} {X Y X' Y' : Log}

/-! ## Values that do not depend on the object -/

/-- The object `x` is `a₀` on the left and `a` on the right, and no other name is it. -/
structure Target (w : World) (Γ Γ' : Ctx) (x : Nat) (a₀ a : Block) : Prop where
  ctx : CtxT w Γ Γ'
  maps : w.maps a₀ a
  left : Γ.find x = some a₀
  right : Γ'.find x = some a
  others : ∀ i c, i ≠ x → Γ.find i = some c → c ≠ a₀
  strings : ∀ l c, Γ.layout.literal l = some c → c ≠ a₀

theorem same_map {u v : World} {S : Block → Prop} (h : Into S X v u) (hl : u.left = v.left) : u.map = v.map := by
  funext c
  cases hv : v.map c with
  | some r => exact h.incr hv
  | none =>
    cases hu : u.map c with
    | none => rfl
    | some r =>
      refine absurd ?_ (h.fresh hv hu).1
      rw [← hl]
      exact Mem.valid_block_inject_1 hu u.inj

/-- Reads of the right side that the left side has too. -/
def Common (w : World) (X X' : Log) : Prop := ∀ r ∈ X', isRead r ∧ ∃ l ∈ X, isRead l ∧ AccessRel w l r

theorem isRead_iff {r : Access} : isRead r ↔ ∃ b lo hi, r = .bytes .read b lo hi := by
  cases r with
  | event => simp [isRead]
  | bytes k => cases k <;> simp [isRead]

/-- The value of a clear expression, in the new left memory and in the changed right one. -/
theorem clear_value (T : Target w Γ Γ' x a₀ a) (hm : Mem.inject w.map m w.right)
    (ho : ∀ c, valid_block w.left c → valid_block m c) (hr : Beside a w.right m') {e : C.exp}
    (he : clear Γ.names x e) {t : Ctypes.type} (ht : Γ.type e = some t) {v : Val}
    (hv : rvalue Γ.names.toComposites t (Objects.eval Γ m e) = some (v, m₁, X)) :
    m₁ = m ∧ X.all isRead ∧ ∃ v' X', rvalue Γ.names.toComposites t (Objects.eval Γ' m' e) = some (v', m', X') ∧
      w.rel v v' ∧ X'.all isRead ∧ Common w X X' := by
  have hread := clear_reading he
  let W : World := ⟨w.map, m, w.right, w.ren, hm⟩
  have hW : Ext w W := ⟨fun h => h, fun h => ho _ h, fun h => h, fun _ h => h⟩
  obtain ⟨hpass, htemps⟩ := reading_pass (N := Γ.names) (base := ⟨0, false⟩) 0 hread
  have hR : Ready W Γ' ⟨0, false⟩ 0 (temps Γ.names e) := by
    rw [htemps]
    exact ⟨by constructor, fun b ⟨_, _, _, h, _⟩ => absurd h (by simp), fun h => by cases h⟩
  have sim := rvalue_simT (K := Γ.names.toComposites) (t := t) (pass_sim e 0 W Γ Γ' (T.ctx.mono hW) hR ⟨t, ht⟩).1
  rw [hpass, eval_reading hread] at sim
  obtain ⟨⟨v', m₂', X'⟩, hv', u, hu, h₁, h₂, hX, hval⟩ := sim _ hv
  obtain ⟨rfl, -, hXr, -⟩ := rvalue_looks (K := Γ.names.toComposites) (t := t) (eval_looks (Γ := Γ) e hread) m v m₁ X hv
  obtain ⟨rfl, -, hXr', hsame⟩ := rvalue_looks (K := Γ.names.toComposites) (t := t) (eval_looks (Γ := Γ') e hread) w.right v' m₂' X' hv'
  have hmap : u.map = w.map := same_map (v := W) hu h₁.symm
  have hXr := hXr rfl
  have hXr' := hXr' rfl
  have hcommon : Common w X X' := by
    intro r hr
    have hr' := List.all_eq_true.mp hXr' r hr
    obtain ⟨l, hl, hs⟩ := hX.covers r hr
    refine ⟨hr', l, hl, List.all_eq_true.mp hXr l hl, ?_⟩
    cases hs with
    | done => cases hr'
    | same hs => cases hs with
      | event => exact .event
      | bytes hb => exact .bytes (by simpa only [World.maps, hmap] using hb)
  refine ⟨rfl, hXr, v', X', hsame _ m' hr.held ?_, by simpa only [World.rel, hmap] using hval, hXr', hcommon⟩
  rintro c o ⟨lo, hi, hmem, hro⟩ rfl
  obtain ⟨-, l, hl, -, hs⟩ := hcommon _ hmem
  cases hs with
  | bytes hb =>
    cases w.maps_inj hb T.maps
    exact (clear_avoids T.others T.strings he _).rvalue _ _ _ hv o ⟨lo, hi, hl, hro⟩

/-! ## One value -/

theorem common_effects (h : Common w X X') : effects X' = [] := by
  refine List.filter_eq_nil_iff.mpr fun r hr => ?_
  obtain ⟨b, lo, hi, rfl⟩ := isRead_iff.mp (h r hr).1
  exact fun h => nomatch h

theorem reads_events (h : X.all isRead) : events X = [] := events_reads h

theorem guard_holds {p : Prop} [Decidable p] {u : Unit} (h : (guard p : Option Unit) = some u) : p := by
  unfold guard at h; split at h
  · assumption
  · cases h

theorem to_guard {p : Prop} [Decidable p] (h : p) : (guard p : Option Unit) = some () := if_pos h

/-- A structure is only converted to itself. -/
theorem cast_struct {v v' : Val} {s t : Ctypes.type} (ht : access_mode t = .By_copy)
    (h : Cop.sem_cast v s t m = some v') : v' = v ∧ access_mode s = .By_copy := by
  cases t with
  | Tstruct i _ =>
    cases s <;> simp only [Cop.sem_cast, Cop.classify_cast] at h <;> try contradiction
    refine ⟨?_, rfl⟩
    cases v <;> dsimp only at h <;> try contradiction
    split at h
    · cases h; rfl
    · contradiction
  | Tunion i _ =>
    cases s <;> simp only [Cop.sem_cast, Cop.classify_cast] at h <;> try contradiction
    refine ⟨?_, rfl⟩
    cases v <;> dsimp only at h <;> try contradiction
    split at h
    · cases h; rfl
    · contradiction
  | Tint i sg => cases i <;> cases sg <;> simp [access_mode] at ht
  | Tfloat f => cases f <;> simp [access_mode] at ht
  | _ => simp [access_mode] at ht

/-- Every access of the right side is a read of the left side, too, or an
    assignment to the part of `a`. -/
def Spill (w : World) (a : Block) (d n : Int) (X X' : Log) : Prop := ∀ r ∈ X',
  (isRead r ∧ ∃ l ∈ X, isRead l ∧ AccessRel w l r) ∨
    ∃ lo hi, r = .bytes .pending a lo hi ∧ d ≤ lo ∧ hi ≤ d + n

theorem Spill.nil : Spill w a d n X [] := fun _ h => nomatch h

theorem Common.spill (h : Common w X X') : Spill w a d n X X' := fun r hr => .inl (h r hr)

theorem Spill.append (h : Spill w a d n X X') (k : Spill w a d n Y Y') : Spill w a d n (X ++ Y) (X' ++ Y') := by
  intro r hr
  rcases List.mem_append.mp hr with hr | hr
  · exact (h r hr).imp_left fun ⟨h, l, hl, hs⟩ => ⟨h, l, List.mem_append_left _ hl, hs⟩
  · exact (k r hr).imp_left fun ⟨h, l, hl, hs⟩ => ⟨h, l, List.mem_append_right _ hl, hs⟩

theorem Spill.more (h : Spill w a d n X X') (hX : ∀ l ∈ X, isRead l → l ∈ Y) : Spill w a d n Y X' := fun r hr =>
  (h r hr).imp_left fun ⟨h, l, hl, hs⟩ => ⟨h, l, hX l hl hs.1, hs⟩

theorem Spill.quiet (h : Spill w a d n X X') : events X' = [] := by
  refine List.filterMap_eq_nil_iff.mpr fun r hr => ?_
  rcases h r hr with ⟨h, -⟩ | ⟨_, _, rfl, -⟩
  · obtain ⟨b, lo, hi, rfl⟩ := isRead_iff.mp h; rfl
  · rfl

/-- The same value is assigned to a part of both. -/
theorem assign_twin (T : Target w Γ Γ' x a₀ a) (tw : Twin w a b d n m m') {s : Ctypes.type} {q o : Ptrofs}
    (ho : POfs.unsigned o = POfs.unsigned q + d) (hal : aligned Γ.names s o)
    (hp : ∀ i, d ≤ i → i < d + n → perm w.right a i .Cur .Writable) {v v' : Val} (hv : w.rel v v')
    (hs : access_mode s = .By_copy → ∀ c oc, v = .Vptr c oc → c ≠ a₀)
    (h : assign Γ.names.toComposites s b q v m = some ((), m₁, X)) :
    ∃ m₁' X', assign Γ.names.toComposites s a o v' m' = some ((), m₁', X') ∧ Kept b m m₁ ∧
      Twin w a b d n m₁ m₁' ∧ Spill w a d n X X' ∧ events X = [] ∧
      ∀ i, ¬ (d ≤ i ∧ i < d + n) →
        ZMap.get i (PMap.get a m₁'.mem_contents) = ZMap.get i (PMap.get a m'.mem_contents) := by
  have hq := (I64.unsigned_range_2 q).1
  unfold assign at h ⊢
  split at h
  · rename_i chunk hac
    obtain ⟨_, hvol, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, hst, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    have hst := Mem.storev_store _ _ _ _ _ _ hst
    have hacc := Mem.store_valid_access_3 _ _ _ _ _ _ hst
    have hsize := size_chunk_pos chunk
    have h₁ := tw.room _ _ _ (hacc.1 (POfs.unsigned q) (by omega))
    have h₂ := tw.room _ _ _ (hacc.1 (POfs.unsigned q + size_chunk chunk - 1) (by omega))
    simp only [aligned, hac, Bool.and_eq_true, decide_eq_true_eq] at hal
    obtain ⟨hal, hmod⟩ := hal
    obtain ⟨m₁', hst'⟩ := Mem.valid_access_store m' chunk a (POfs.unsigned o) v'
      ⟨fun i hi => tw.right.perm.mpr (hp i (by omega) (by omega)), hal⟩
    have hl := Mem.store_wrote hst
    have hr := Mem.store_wrote hst'
    have he := hr
    rw [ho] at hr
    refine ⟨m₁', span .pending a o (size_chunk chunk), ?_, hl.beside.kept,
      tw.write hl hr (encode_val_inject _ _ _ _ hv), ?_, rfl, fun i hi => ?_⟩
    · exact Option.bind_eq_some_iff.mpr ⟨(), hvol, Option.bind_eq_some_iff.mpr ⟨m₁', by simpa only [Mem.storev, if_pos hmod] using hst', rfl⟩⟩
    · intro r hr
      cases List.mem_singleton.mp hr
      exact .inr ⟨_, _, rfl, by omega, by omega⟩
    · rw [he.contents, PMap.gss]
      refine Mem.setN_outside _ _ _ _ ?_
      rw [encode_val_length, ← size_chunk_conv]
      omega
  · rename_i hac
    split at h
    · rename_i c oc
      obtain ⟨_, hg, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨bytes, hld, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_, hst, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
      obtain ⟨⟨halc, -⟩, -⟩ := guard_holds hg
      simp only [aligned, hac, Bool.and_eq_true, decide_eq_true_eq] at hal
      obtain ⟨halo, hsize⟩ := hal
      obtain ⟨c', rfl, hc⟩ := w.ptr_rel hv
      have hca : c' ≠ a := fun e => hs hac _ _ rfl (w.maps_inj hc (e ▸ T.maps))
      have hlen := Mem.loadbytes_length _ _ _ _ _ hld
      have hacc := Mem.storebytes_range_perm _ _ _ _ _ hst
      rw [hlen] at hacc
      have h₁ := tw.room _ _ _ (hacc (POfs.unsigned q) (by omega))
      have h₂ := tw.room _ _ _ (hacc (POfs.unsigned q + Γ.names.toComposites.size s - 1) (by omega))
      obtain ⟨bytes', hld', hb⟩ := Mem.loadbytes_inject tw.inj hld hc
      rw [Int.add_zero] at hld'
      have hlen' := Mem.loadbytes_length _ _ _ _ _ hld'
      have hld' : Mem.loadbytes m' c' (POfs.unsigned oc) (Γ.names.toComposites.size s) = some bytes' := by
        rw [← hld']
        have hperm : ∀ lo hi, Mem.range_perm m' c' lo hi .Cur .Readable ↔ Mem.range_perm w.right c' lo hi .Cur .Readable :=
          fun _ _ => forall_congr' fun _ => imp_congr_right fun _ => tw.right.perm
        unfold Mem.loadbytes
        by_cases hh : Mem.range_perm w.right c' (POfs.unsigned oc)
            (POfs.unsigned oc + Γ.names.toComposites.size s) .Cur .Readable
        · rw [if_pos hh, if_pos ((hperm _ _).mpr hh), tw.right.contents c' hca]
        · rw [if_neg hh, if_neg (mt (hperm _ _).mp hh)]
      obtain ⟨m₁', hst'⟩ := Mem.range_perm_storebytes m' a (POfs.unsigned o) bytes' fun i hi =>
        tw.right.perm.mpr (hp i (by omega) (by omega))
      have hl := Mem.storebytes_wrote hst
      have hr := Mem.storebytes_wrote hst'
      have he := hr
      rw [ho] at hr
      refine ⟨m₁', span .read c' oc (Γ.names.toComposites.size s) ++ span .pending a o (Γ.names.toComposites.size s),
        ?_, hl.beside.kept, tw.write hl hr hb, ?_, rfl, fun i hi => ?_⟩
      · refine Option.bind_eq_some_iff.mpr ⟨(), to_guard ?_, Option.bind_eq_some_iff.mpr ⟨_, hld',
          Option.bind_eq_some_iff.mpr ⟨m₁', hst', rfl⟩⟩⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨halc, halo⟩, by simp [separate, hca]⟩
      · intro r hr
        rcases List.mem_append.mp hr with hr | hr <;> cases List.mem_singleton.mp hr
        · exact .inl ⟨rfl, _, List.mem_append_left _ (.head _), rfl, .bytes hc⟩
        · exact .inr ⟨_, _, rfl, by omega, by omega⟩
      · rw [he.contents, PMap.gss]
        exact Mem.setN_outside _ _ _ _ (by omega)
    · contradiction
  · contradiction

/-! ## Assignments -/

/-- The assignments `es` do to `a` what was done to `b`. `X` is the log of the left side. -/
structure Copies (w : World) (Γ' : Ctx) (a b : Block) (d n : Int) (es : List C.exp) (m m' m₁ : Mem) (X : Log) : Prop where
  kept : Kept b m m₁
  quiet : events X = []
  run : ∃ m₁' X', Objects.perform Γ' es m' = some ((), m₁', X') ∧ Twin w a b d n m₁ m₁' ∧ Spill w a d n X X' ∧
    ∀ i, ¬ (d ≤ i ∧ i < d + n) →
      ZMap.get i (PMap.get a m₁'.mem_contents) = ZMap.get i (PMap.get a m'.mem_contents)

variable {es es' : List C.exp}

theorem Copies.nil (tw : Twin w a b d n m m') : Copies w Γ' a b d n [] m m' m [] :=
  ⟨.refl _ _, rfl, m', [], rfl, tw, .nil, fun _ _ => rfl⟩

theorem Copies.then (h : Copies w Γ' a b d n es m m' m₁ X)
    (k : ∀ m₁', Twin w a b d n m₁ m₁' → Copies w Γ' a b d n es' m₁ m₁' m₂ Y) :
    Copies w Γ' a b d n (es ++ es') m m' m₂ (X ++ Y) := by
  obtain ⟨h₁, hX, m₁', X', h₂, h₃, h₄, h₅⟩ := h
  obtain ⟨k₁, hY, m₂', Y', k₂, k₃, k₄, k₅⟩ := k m₁' h₃
  exact ⟨h₁.trans k₁, by rw [events_append, hX, hY]; rfl, m₂', X' ++ Y',
    perform_append.mpr ⟨_, _, _, h₂, k₂, rfl⟩, k₃, h₄.append k₄, fun i hi => (k₅ i hi).trans (h₅ i hi)⟩

/-- An assignment, taken apart. -/
theorem assign_iff {K : Composites} {s t : Ctypes.type} {u : Option Ctypes.type} {q : Ptrofs} {r : Mem → Option (Out Item)}
    {i : Item} :
    evalBinary K .Oassign s t u (some (.place b q, m, [])) r = some (i, m₂, X) ↔
      ∃ v m₁ Y v' Z, rvalue K t (r m) = some (v, m₁, Y) ∧ Cop.sem_cast v t s m₁ = some v' ∧
        assign K s b q v' m₁ = some ((), m₂, Z) ∧ apart (effects Y) Z ∧ i = .value v' ∧ X = Y ++ Z := by
  simp only [evalBinary, Scalars.binary]
  constructor
  · intro h
    obtain ⟨_, he, h⟩ := Option.bind_eq_some_iff.mp h
    cases he
    obtain ⟨⟨v, m₁, Y⟩, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v', h₂, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨_, _, Z⟩, h₃, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, h₄, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    exact ⟨v, m₁, Y, v', Z, h₁, h₂, h₃, guard_holds h₄, rfl, rfl⟩
  · rintro ⟨v, m₁, Y, v', Z, h₁, h₂, h₃, h₄, rfl, rfl⟩
    refine Option.bind_eq_some_iff.mpr ⟨_, rfl, Option.bind_eq_some_iff.mpr ⟨_, h₁, Option.bind_eq_some_iff.mpr ⟨(), to_guard rfl,
      Option.bind_eq_some_iff.mpr ⟨_, h₂, Option.bind_eq_some_iff.mpr ⟨_, h₃, Option.bind_eq_some_iff.mpr ⟨(), to_guard h₄, rfl⟩⟩⟩⟩⟩⟩

/-- A fixed expression is an object. -/
theorem fixed_place : ∀ {e : C.exp}, fixed e → ∀ {i}, Objects.eval Γ m e = some (i, m₁, X) → ∃ c o, i = .place c o
  | .mk (.EVar id) _, _, i, h => by
      simp only [Objects.eval] at h
      obtain ⟨c, _, h⟩ := Option.bind_eq_some_iff.mp h
      cases h; exact ⟨_, _, rfl⟩
  | .mk (.EUnop (.Odot f) e) _, _, i, h => by
      simp only [Objects.eval] at h
      obtain ⟨t, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨j, _, Y⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      cases j with
      | value => cases h
      | place c q =>
        obtain ⟨j, hj, h⟩ := Option.bind_eq_some_iff.mp h
        cases h
        unfold member at hj
        split at hj
        · obtain ⟨_, _, hj⟩ := Option.bind_eq_some_iff.mp hj
          dsimp only at hj; split at hj
          · cases hj; exact ⟨_, _, rfl⟩
          · cases hj
        · obtain ⟨_, _, hj⟩ := Option.bind_eq_some_iff.mp hj
          dsimp only at hj; split at hj
          · cases hj; exact ⟨_, _, rfl⟩
          · cases hj
        · cases hj

theorem isRecord_iff {N : Names} {t : C.typ} {s : Ctypes.type} (hs : N.type t = some s) :
    isRecord N t = true ↔ access_mode s = .By_copy := by
  unfold isRecord; rw [hs]; dsimp only [Option.map_some]; split <;> simp_all

/-- One assignment of a clear value. -/
theorem leaf_copies (T : Target w Γ Γ' x a₀ a) (tw : Twin w a b d n m m') {r p e e' : C.exp} {o₀ : Ptrofs}
    (hr : spot Γ.names x r = some o₀) (hd : POfs.unsigned o₀ = d)
    (hp : ∀ i, d ≤ i → i < d + n → perm w.right a i .Cur .Writable) (hl : leaf Γ.names x r p e = some e')
    {s t : Ctypes.type} {u : Option Ctypes.type} (hs : Γ.names.type p.etyp = some s) (ht : Γ.type e = some t) {i : Item}
    (h : ∃ q, spot Γ.names origin.stamp p = some q ∧ evalBinary Γ.names.toComposites .Oassign s t u
      (some (.place b q, m, [])) (fun m => Objects.eval Γ m e) = some (i, m₁, X)) :
    Copies w Γ' a b d n [e'] m m' m₁ X := by
  unfold leaf at hl
  split at hl
  case isFalse => cases hl
  rename_i hc
  cases hl
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨hplace, hclear⟩, hcopy⟩ := hc
  obtain ⟨q, hq, h⟩ := h
  simp only [placedAt, hs, hq, hr] at hplace
  split at hplace
  case h_2 => cases hplace
  rename_i s' q' d' o h₁ h₂ h₃ ho
  cases h₁; cases h₂; cases h₃
  simp only [Bool.and_eq_true, beq_iff_eq] at hplace
  obtain ⟨⟨hty, hoff⟩, hal⟩ := hplace
  obtain ⟨v, m₂, Y, v₁, Z, hv, hcast, hassign, -, rfl, rfl⟩ := assign_iff.mp h
  obtain ⟨rfl, hY, v', Y', hv', hrel, -, hcommon⟩ := clear_value T tw.inj tw.old tw.right hclear ht hv
  obtain ⟨v₁', hcast', hrel'⟩ := cast_fits (w := ⟨w.map, m₂, w.right, w.ren, tw.inj⟩) hrel t s _ hcast
  have hptr : Mem.valid_pointer m' = Mem.valid_pointer w.right := tw.right.held.pointer
  rw [← cast_same hptr] at hcast'
  have hstruct : access_mode s = .By_copy → ∀ c oc, v₁ = .Vptr c oc → c ≠ a₀ := by
    intro hac c oc hc
    obtain ⟨rfl, hac'⟩ := cast_struct hac hcast
    have hfix : fixed e := by simpa only [(isRecord_iff hs).mpr hac, Bool.not_true, Bool.false_or] using hcopy
    obtain ⟨⟨j, _, V⟩, hj, hv⟩ := Option.bind_eq_some_iff.mp hv
    obtain ⟨c', o', rfl⟩ := fixed_place hfix hj
    have hne := (clear_avoids T.others T.strings hclear _ _ _ _ hj).2
    simp only [fetch, hac', Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hv
    obtain ⟨hv, -⟩ := hv
    rw [hc] at hv; cases hv
    exact fun e => hne oc (by rw [e])
  obtain ⟨m₁', Z', hassign', hkept, htwin, hspill, hquiet, hout⟩ :=
    assign_twin T tw (by omega) hal hp hrel' hstruct hassign
  refine ⟨hkept, by rw [events_append, reads_events hY, hquiet]; rfl, m₁', Y' ++ Z', ?_, htwin, hcommon.spill.append hspill, hout⟩
  have hnames := T.ctx.names
  refine perform_one (t := s) (v := v₁') ?_ ?_
  · simp only [Ctx.type, gets, mk_etyp, ← hnames, hty]
  · have ht' : Γ'.type e = some t := by rw [T.ctx.type]; exact ht
    have hs' : Γ'.type (graft r p) = some s := by simp only [Ctx.type, ← hnames, hty]
    have ho' := spot_eval (Γ := Γ') T.right (by rw [← hnames]; exact ho) m'
    simp only [gets, Objects.eval, ht', hs', ho', Option.bind_eq_bind, Option.bind_some, ← hnames]
    refine assign_iff.mpr ⟨v', m', Y', v₁', Z', hv', hcast', hassign', ?_, rfl, rfl⟩
    rw [common_effects hcommon]; rfl

end LCC.Cparser.CSemantics.Objects.Temp
