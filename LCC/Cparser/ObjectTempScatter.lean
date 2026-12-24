/-
  Literals in the initializer of an object and the assignments of `scatter`.
  On the left the literal is a new block, which is then copied to the object.
  On the right the same values are stored in the object at once. The object is
  a local one or that of an outer literal.
-/
import LCC.Cparser.ObjectTempLiteral
import LCC.Cparser.ObjectTwin

namespace LCC.Cparser.CSemantics.Objects.Temp
open Mem (perm valid_block Beside Kept Wrote)
open Ctypes (access_mode type_is_volatile)
open Scalars (Fits)

variable {w : World} {Γ Γ' : Ctx} {g : C.exp → C.exp} {x : Nat} {a a₀ b c : Block} {d n q : Int} {m m₁ m₂ m' m₁' : Mem} {X Y X' Y' : Log}

/-! ## Values that do not depend on the object -/

/-- The object `x` is `a₀` on the left and `a` on the right, and no other name is
    it. `g` gives the parts of `x` for the right side. -/
structure Named (w : World) (Γ Γ' : Ctx) (x : Nat) (a₀ a : Block) (g : C.exp → C.exp) : Prop where
  ctx : CtxT w Γ Γ'
  maps : w.maps a₀ a
  etyp : ∀ p, (g p).etyp = p.etyp
  place : ∀ p q, spot Γ.names x p = some q → ∀ m, Objects.eval Γ' m (g p) = some (.place a q, m, [])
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
def Common (w : World) (X X' : Log) : Prop := ∀ r ∈ X', isRead r ∧ ∃ l ∈ X, isRead l ∧ AccessSub w l r

theorem isRead_iff {r : Access} : isRead r ↔ ∃ b lo hi, r = .bytes .read b lo hi := by
  cases r with
  | event => simp [isRead]
  | bytes k => cases k <;> simp [isRead]

/-- An expression without calls has the same meaning on both sides. -/
theorem reading_sim : ∀ (e : C.exp) (w : World), CtxT w Γ Γ' → reading e →
    SimT no no w ItemRel (Objects.eval Γ w.left e) (Objects.eval Γ' w.right e)
  | .mk (.EConst c) t, w, h, _ => leaf_simT h _ trivial
  | .mk (.ESizeof _) _, w, h, _ => leaf_simT h _ trivial
  | .mk (.EAlignof _) _, w, h, _ => leaf_simT h _ trivial
  | .mk (.EVar _) _, w, h, _ => leaf_simT h _ trivial
  | .mk (.EUnop op e) _, w, h, hr => by
      simp only [reading, Bool.and_eq_true] at hr
      simp only [Objects.eval, ← h.names, Ctx.type]
      exact Fits.step fun t ht => evalUnary_simT op (reading_sim e w h hr.2)
  | .mk (.ECast u e) _, w, h, hr => by
      simp only [reading] at hr
      simp only [Objects.eval, ← h.names, Ctx.type]
      refine Fits.step fun t ht => Fits.step fun _ _ => (converted_simT (reading_sim e w h hr)).bind ?_
      rintro ⟨v, _, X⟩ ⟨v', _, X'⟩ ⟨u, hu, rfl, rfl, hX, hv⟩
      exact SimT.done hu hX (.value hv)
  | .mk (.EConditional c a b) u, w, h, hr => by
      simp only [reading, Bool.and_eq_true] at hr
      simp only [Objects.eval, ← h.names, Ctx.type]
      refine Fits.step fun s hs => Fits.step fun t ht => Fits.step fun t' ht' => Fits.step fun _ _ => ?_
      exact evalConditional_simT (reading_sim c w h hr.1)
        (fun w' X hw => reading_sim a w' (h.mono hw.toExt) hr.2.1)
        (fun w' X hw => reading_sim b w' (h.mono hw.toExt) hr.2.2) (fun _ h => h) (fun _ h => h) fun _ h => h
  | .mk (.EBinop op a b u) t, w, h, hr => by
      simp only [reading, Bool.and_eq_true] at hr
      simp only [Objects.eval, ← h.names, Ctx.type]
      exact Fits.step fun ta hta => Fits.step fun tb htb => evalBinary_simT op (S := no) (T := no)
        (r := fun m => Objects.eval Γ m b) (r' := fun m => Objects.eval Γ' m b) (reading_sim a w h hr.2.1)
        (fun w' X hw => reading_sim b w' (h.mono hw.toExt) hr.2.2) (fun _ h => h) fun _ h => h
  | .mk (.ECall _ _) _, _, _, hr | .mk (.ECompound _ _) _, _, _, hr => by simp [reading] at hr

/-- The value of a clear expression, in the new left memory and in the changed right one. -/
theorem clear_value (T : Named w Γ Γ' x a₀ a g) (hm : Mem.inject w.map m w.right)
    (ho : ∀ c, valid_block w.left c → valid_block m c) {e : C.exp}
    (he : clear Γ.names x e) {t : Ctypes.type} {v : Val}
    (hv : rvalue Γ.names.toComposites t (Objects.eval Γ m e) = some (v, m₁, X)) :
    m₁ = m ∧ X.all isRead ∧ ∃ v' X', w.rel v v' ∧ Common w X X' ∧
      ∀ m', Beside a w.right m' → rvalue Γ.names.toComposites t (Objects.eval Γ' m' e) = some (v', m', X') := by
  have hread := clear_reading he
  let W : World := ⟨w.map, m, w.right, w.ren, hm⟩
  have hW : Ext w W := ⟨fun h => h, fun h => ho _ h, fun h => h, fun _ h => h⟩
  have sim := rvalue_simT (K := Γ.names.toComposites) (t := t) (reading_sim e W (T.ctx.mono hW) hread)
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
    exact hs.mono fun hb => by simpa only [World.maps, hmap] using hb
  refine ⟨rfl, hXr, v', X', by simpa only [World.rel, hmap] using hval, hcommon, fun m' hr => hsame _ m' hr.held ?_⟩
  rintro c o ho ⟨lo, hi, hmem, hro⟩ rfl
  obtain ⟨-, l, hl, -, hs⟩ := hcommon _ hmem
  cases hs with
  | bytes hb hk h₁ h₂ =>
    cases w.maps_inj hb T.maps
    cases hk
    exact (clear_avoids T.others T.strings he _).rvalue _ _ _ hv o ho ⟨_, _, hl, by omega, by omega⟩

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
  (isRead r ∧ ∃ l ∈ X, isRead l ∧ AccessSub w l r) ∨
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

/-- The object can be written. -/
def Open (w : World) (a : Block) (d n : Int) : Prop := ∀ i, d ≤ i → i < d + n → perm w.right a i .Cur .Writable

/-- The same value is assigned to a part of both. -/
theorem assign_twin (T : Named w Γ Γ' x a₀ a g) (new : New w b n m) {s : Ctypes.type} {q o : Ptrofs}
    (ho : POfs.unsigned o = POfs.unsigned q + d) (hal : aligned Γ.names s o)
    {v v' : Val} (hv : w.rel v v')
    (hs : access_mode s = .By_copy → ∀ c oc, v = .Vptr c oc → c ≠ a₀)
    (h : assign Γ.names.toComposites s b q v m = some ((), m₁, X)) :
    Kept b m m₁ ∧ events X = [] ∧ (Open w a d n → ∀ m', Twin w a b d n m m' →
      ∃ m₁' X', assign Γ.names.toComposites s a o v' m' = some ((), m₁', X') ∧
        Twin w a b d n m₁ m₁' ∧ Spill w a d n X X' ∧ ∀ i, ¬ (d ≤ i ∧ i < d + n) →
          ZMap.get i (PMap.get a m₁'.mem_contents) = ZMap.get i (PMap.get a m'.mem_contents)) := by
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
    have h₁ := new.room _ _ _ (hacc.1 (POfs.unsigned q) (by omega))
    have h₂ := new.room _ _ _ (hacc.1 (POfs.unsigned q + size_chunk chunk - 1) (by omega))
    simp only [aligned, hac, Bool.and_eq_true, decide_eq_true_eq] at hal
    obtain ⟨hal, hmod⟩ := hal
    have hl := Mem.store_wrote hst
    refine ⟨hl.beside.kept, rfl, fun hp m' tw => ?_⟩
    obtain ⟨m₁', hst'⟩ := Mem.valid_access_store m' chunk a (POfs.unsigned o) v'
      ⟨fun i hi => tw.right.perm.mpr (hp i (by omega) (by omega)), hal⟩
    have hr := Mem.store_wrote hst'
    have he := hr
    rw [ho] at hr
    refine ⟨m₁', span .pending a o (size_chunk chunk), ?_,
      tw.write hl hr (encode_val_inject _ _ _ _ hv), ?_, fun i hi => ?_⟩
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
      have h₁ := new.room _ _ _ (hacc (POfs.unsigned q) (by omega))
      have h₂ := new.room _ _ _ (hacc (POfs.unsigned q + Γ.names.toComposites.size s - 1) (by omega))
      have hl := Mem.storebytes_wrote hst
      refine ⟨hl.beside.kept, rfl, fun hp m' tw => ?_⟩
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
      have hr := Mem.storebytes_wrote hst'
      have he := hr
      rw [ho] at hr
      refine ⟨m₁', span .read c' oc (Γ.names.toComposites.size s) ++ span .pending a o (Γ.names.toComposites.size s),
        ?_, tw.write hl hr hb, ?_, fun i hi => ?_⟩
      · refine Option.bind_eq_some_iff.mpr ⟨(), to_guard ?_, Option.bind_eq_some_iff.mpr ⟨_, hld',
          Option.bind_eq_some_iff.mpr ⟨m₁', hst', rfl⟩⟩⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨halc, halo⟩, by simp [separate, hca]⟩
      · intro r hr
        rcases List.mem_append.mp hr with hr | hr <;> cases List.mem_singleton.mp hr
        · exact .inl ⟨rfl, _, List.mem_append_left _ (.head _), rfl, .same (.bytes hc)⟩
        · exact .inr ⟨_, _, rfl, by omega, by omega⟩
      · rw [he.contents, PMap.gss]
        exact Mem.setN_outside _ _ _ _ (by omega)
    · contradiction
  · contradiction

/-! ## Assignments -/

/-- The assignments `es` do to `a` what was done to `b`, if `a` can be written.
    `X` is the log of the left side. -/
structure Copies (w : World) (Γ' : Ctx) (a b : Block) (d n : Int) (es : List C.exp) (m m₁ : Mem) (X : Log) : Prop where
  kept : Kept b m m₁
  quiet : events X = []
  run : Open w a d n → ∀ m', Twin w a b d n m m' → ∃ m₁' X', Objects.perform Γ' es m' = some ((), m₁', X') ∧ Twin w a b d n m₁ m₁' ∧ Spill w a d n X X' ∧
    ∀ i, ¬ (d ≤ i ∧ i < d + n) →
      ZMap.get i (PMap.get a m₁'.mem_contents) = ZMap.get i (PMap.get a m'.mem_contents)

variable {es es' : List C.exp}

theorem Copies.nil : Copies w Γ' a b d n [] m m [] :=
  ⟨.refl _ _, rfl, fun _ m' tw => ⟨m', [], rfl, tw, .nil, fun _ _ => rfl⟩⟩

theorem Copies.then (h : Copies w Γ' a b d n es m m₁ X) (k : Copies w Γ' a b d n es' m₁ m₂ Y) :
    Copies w Γ' a b d n (es ++ es') m m₂ (X ++ Y) where
  kept := h.kept.trans k.kept
  quiet := by rw [events_append, h.quiet, k.quiet]; rfl
  run hp m' tw := by
    obtain ⟨m₁', X', h₂, h₃, h₄, h₅⟩ := h.run hp m' tw
    obtain ⟨m₂', Y', k₂, k₃, k₄, k₅⟩ := k.run hp m₁' h₃
    exact ⟨m₂', X' ++ Y', perform_append.mpr ⟨_, _, _, h₂, k₂, rfl⟩, k₃, h₄.append k₄,
      fun i hi => (k₅ i hi).trans (h₅ i hi)⟩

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
    obtain ⟨⟨_, _, _⟩, h₃, hZ⟩ := Option.bind_eq_some_iff.mp h₃
    cases hZ
    obtain ⟨_, h₄, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    exact ⟨v, m₁, Y, v', Z, h₁, h₂, h₃, guard_holds h₄, rfl, rfl⟩
  · rintro ⟨v, m₁, Y, v', Z, h₁, h₂, h₃, h₄, rfl, rfl⟩
    refine Option.bind_eq_some_iff.mpr ⟨_, rfl, Option.bind_eq_some_iff.mpr ⟨_, h₁, Option.bind_eq_some_iff.mpr ⟨(), to_guard rfl,
      Option.bind_eq_some_iff.mpr ⟨_, h₂, Option.bind_eq_some_iff.mpr ⟨(v', m₂, Z),
        Option.bind_eq_some_iff.mpr ⟨_, h₃, rfl⟩, Option.bind_eq_some_iff.mpr ⟨(), to_guard h₄, rfl⟩⟩⟩⟩⟩⟩

/-- A fixed expression is an object or a bit-field. -/
theorem fixed_place : ∀ {e : C.exp}, fixed e → ∀ {i}, Objects.eval Γ m e = some (i, m₁, X) → i.block.isSome
  | .mk (.EVar id) _, _, i, h => by
      simp only [Objects.eval] at h
      obtain ⟨c, _, h⟩ := Option.bind_eq_some_iff.mp h
      cases h; rfl
  | .mk (.EUnop (.Odot f) e) _, _, i, h => by
      simp only [Objects.eval] at h
      obtain ⟨t, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨j, _, Y⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      cases j with
      | value | bits => cases h
      | place c q =>
        obtain ⟨j, hj, h⟩ := Option.bind_eq_some_iff.mp h
        cases h
        rw [member_item hj]; rfl

theorem isRecord_iff {N : Names} {t : C.typ} {s : Ctypes.type} (hs : N.type t = some s) :
    isRecord N t = true ↔ access_mode s = .By_copy := by
  unfold isRecord; rw [hs]; dsimp only [Option.map_some]; split <;> simp_all

/-- One assignment of a clear value. -/
theorem leaf_copies (T : Named w Γ Γ' x a₀ a g) (new : New w b n m) {r p e e' : C.exp} {o₀ : Ptrofs}
    (hr : spot Γ.names x r = some o₀) (hd : POfs.unsigned o₀ = d)
    (hl : leaf Γ.names x r p e = some e')
    {s t : Ctypes.type} {u : Option Ctypes.type} (hs : Γ.names.type p.etyp = some s) (ht : Γ.type e = some t) {i : Item}
    (h : ∃ q, spot Γ.names origin.stamp p = some q ∧ evalBinary Γ.names.toComposites .Oassign s t u
      (some (.place b q, m, [])) (fun m => Objects.eval Γ m e) = some (i, m₁, X)) :
    Copies w Γ' a b d n [redirect g e'] m m₁ X := by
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
  obtain ⟨rfl, hY, v', Y', hrel, hcommon, hv'⟩ := clear_value T new.inj new.old hclear hv
  obtain ⟨v₁', hcast', hrel'⟩ := cast_fits (w := ⟨w.map, m₂, w.right, w.ren, new.inj⟩) hrel t s _ hcast
  have hstruct : access_mode s = .By_copy → ∀ c oc, v₁ = .Vptr c oc → c ≠ a₀ := by
    intro hac c oc hc
    obtain ⟨rfl, hac'⟩ := cast_struct hac hcast
    have hfix : fixed e := by simpa only [(isRecord_iff hs).mpr hac, Bool.not_true, Bool.false_or] using hcopy
    rw [rvalue_copy hac'] at hv
    obtain ⟨⟨j, _, V⟩, hj, hv⟩ := Option.bind_eq_some_iff.mp hv
    have hplace := fixed_place hfix hj
    have hne := (clear_avoids T.others T.strings hclear _ _ _ _ hj).2
    cases j with
    | value => cases hplace
    | bits =>
      obtain ⟨⟨_, _⟩, hf, hv⟩ := Option.bind_eq_some_iff.mp hv
      cases hv
      obtain ⟨_, _, hf⟩ := Option.bind_eq_some_iff.mp hf
      obtain ⟨_, _, hf⟩ := Option.bind_eq_some_iff.mp hf
      cases hf; cases hc
    | place =>
      simp only [fetch, hac', Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hv
      obtain ⟨hv, -⟩ := hv
      rw [hc] at hv; cases hv
      exact fun e => hne (congrArg some e)
  obtain ⟨hkept, hquiet, hrun⟩ := assign_twin T new (d := d) (by omega) hal hrel' hstruct hassign
  refine ⟨hkept, by rw [events_append, reads_events hY, hquiet]; rfl, fun hp m' tw => ?_⟩
  obtain ⟨m₁', Z', hassign', htwin, hspill, hout⟩ := hrun hp m' tw
  have hptr : Mem.valid_pointer m' = Mem.valid_pointer w.right := tw.right.held.pointer
  rw [← cast_same hptr] at hcast'
  refine ⟨m₁', Y' ++ Z', ?_, htwin, hcommon.spill.append hspill, hout⟩
  have hnames := T.ctx.names
  refine perform_one (t := s) (v := v₁') ?_ ?_
  · simp only [Ctx.type, gets, redirect, mk_etyp, ← hnames, hty]
  · have ht' : Γ'.type e = some t := by rw [T.ctx.type]; exact ht
    have hs' : Γ'.type (g (graft r p)) = some s := by simp only [Ctx.type, ← hnames, T.etyp, hty]
    have ho' := T.place _ _ ho m'
    simp only [gets, redirect, Objects.eval, ht', hs', ho', Option.bind_eq_bind, Option.bind_some, ← hnames]
    refine assign_iff.mpr ⟨v', m', Y', v₁', Z', hv' m' tw.right, hcast', hassign', ?_, rfl, rfl⟩
    rw [common_effects hcommon]; rfl

/-- What `placedAt` says. -/
theorem placedAt_iff {N : Names} {r p : C.exp} {d : Ptrofs} (hr : spot N x r = some d) (h : placedAt N x r p) :
    ∃ s q o, N.type p.etyp = some s ∧ spot N origin.stamp p = some q ∧ spot N x (graft r p) = some o ∧
      N.type (graft r p).etyp = some s ∧ POfs.unsigned o = POfs.unsigned d + POfs.unsigned q ∧ aligned N s o := by
  unfold placedAt at h
  rw [hr] at h
  split at h
  case h_2 => cases h
  rename_i s q d' o h₁ h₂ h₃ h₄
  cases h₃
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨s, q, o, h₁, h₂, h₄, h.1.1, h.1.2, h.2⟩

theorem leaf_placed {N : Names} {r p e e' : C.exp} (h : leaf N x r p e = some e') : placedAt N x r p ∧ clear N x e := by
  unfold leaf at h
  split at h
  case isFalse => cases h
  rename_i hc
  simp only [Bool.and_eq_true] at hc
  exact hc.1

theorem Spill.widen {d' n' : Int} (h : Spill w a d n X X') (h₁ : d' ≤ d) (h₂ : d + n ≤ d' + n') : Spill w a d' n' X X' :=
  fun r hr => (h r hr).imp_right fun ⟨lo, hi, e, h₃, h₄⟩ => ⟨lo, hi, e, by omega, by omega⟩

/-- An assignment of `initial`. -/
theorem single_copies (T : Named w Γ Γ' x a₀ a g) (new : New w b n m) {r p e e' : C.exp} {o₀ : Ptrofs}
    (hr : spot Γ.names x r = some o₀) (hd : POfs.unsigned o₀ = d)
    (hl : leaf Γ.names x r p e = some e')
    (h : initial Γ (Ctx.only Γ b n) m p (.Init_single e) = some ((), m₁, X)) :
    Copies w Γ' a b d n [redirect g e'] m m₁ X := by
  obtain ⟨hplace, hclear⟩ := leaf_placed hl
  obtain ⟨s, q, o, hs, hq, -⟩ := placedAt_iff hr hplace
  simp only [initial, eval_reading (clear_reading hclear)] at h
  obtain ⟨s', hs', h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨i, _, Y⟩, h₁, he⟩ := Option.bind_eq_some_iff.mp h
  cases he
  cases hs.symm.trans hs'
  rw [spot_eval (Γ := Ctx.only Γ b n) (only_find Γ b n) hq m] at h₁
  exact leaf_copies T new hr hd hl hs ht ⟨q, hq, h₁⟩

theorem plain_copies (T : Named w Γ Γ' x a₀ a g) (new : New w b n m) {r p e : C.exp} {es : List C.exp} {o₀ : Ptrofs}
    (hr : spot Γ.names x r = some o₀) (hd : POfs.unsigned o₀ = d)
    (hs : (leaf Γ.names x r p e).map ([·]) = some es)
    (h : initial Γ (Ctx.only Γ b n) m p (.Init_single e) = some ((), m₁, X)) : Copies w Γ' a b d n (es.map (redirect g)) m m₁ X := by
  obtain ⟨e', he, rfl⟩ := Option.map_eq_some_iff.mp hs
  exact single_copies T new hr hd he h

/-- A literal in a literal. The copy of the inner one has no counterpart. -/
theorem nested_copies (T : Named w Γ Γ' x a₀ a g) (new : New w b n m) {r p : C.exp} {t tu : C.typ}
    {i : C.init} {es : List C.exp} {o₀ : Ptrofs} (hr : spot Γ.names x r = some o₀) (hd : POfs.unsigned o₀ = d)
    (hplace : placedAt Γ.names x r p) (hty : Γ.names.type t = Γ.names.type p.etyp) (hrec : isRecord Γ.names t)
    (ih : ∀ {c d' k m₂ m₃ Z o}, New w c k m₂ → spot Γ.names x (graft r p) = some o →
      POfs.unsigned o = d' →
      initial Γ (Ctx.only Γ c k) m₂ (.mk (.EVar origin) t) i = some ((), m₃, Z) →
      Copies w Γ' a c d' k (es.map (redirect g)) m₂ m₃ Z)
    (h : initial Γ (Ctx.only Γ b n) m p (.Init_single (.mk (.ECompound t i) tu)) = some ((), m₁, X)) :
    Copies w Γ' a b d n (es.map (redirect g)) m m₁ X := by
  obtain ⟨s, q, o, hs, hq, ho, -, hoff, hal⟩ := placedAt_iff hr hplace
  rw [hs] at hty
  have hac := (isRecord_iff hty).mp hrec
  simp only [aligned, hac, Bool.and_eq_true, decide_eq_true_eq] at hal
  simp only [initial] at h
  obtain ⟨s', hs', h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨tc, ht, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨j, _, Y⟩, h₁, he⟩ := Option.bind_eq_some_iff.mp h
  cases he
  cases hs.symm.trans hs'
  rw [spot_eval (Γ := Ctx.only Γ b n) (only_find Γ b n) hq m] at h₁
  obtain ⟨v, m₃, Y, v₁, Z, hv, hcast, hassign, -, rfl, rfl⟩ := assign_iff.mp h₁
  obtain ⟨rfl, hac'⟩ := cast_struct hac hcast
  rw [rvalue_copy hac'] at hv
  obtain ⟨⟨j, _, V⟩, hj, hv⟩ := Option.bind_eq_some_iff.mp hv
  simp only [eval, hty, Option.bind_eq_bind, Option.bind_some] at hj
  cases ha : Mem.alloc m 0 (Γ.names.size s) with
  | mk mA c =>
  rw [ha] at hj
  obtain ⟨⟨_, mB, W⟩, hi, hj⟩ := Option.bind_eq_some_iff.mp hj
  cases hj
  simp only [fetch, hac', Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hv
  obtain ⟨rfl, rfl, rfl⟩ := hv
  simp only [assign, hac] at hassign
  obtain ⟨_, -, hassign⟩ := Option.bind_eq_some_iff.mp hassign
  obtain ⟨bytes, hld, hassign⟩ := Option.bind_eq_some_iff.mp hassign
  obtain ⟨m₄, hst, hassign⟩ := Option.bind_eq_some_iff.mp hassign
  cases hassign
  have hq₀ := (I64.unsigned_range_2 q).1
  have hz : POfs.unsigned POfs.zero = 0 := rfl
  -- the room of the copy
  have hlen := Mem.loadbytes_length _ _ _ _ _ hld
  have hacc := Mem.storebytes_range_perm _ _ _ _ _ hst
  rw [hlen] at hacc
  have hvb := new.valid
  have hne : b ≠ c := fun e => Mem.fresh_block_alloc _ _ _ _ _ ha (e ▸ hvb)
  have newc := New.make new.inj new.old ha
  -- the inner literal
  have key := ih newc ho rfl hi
  have hkept := Kept.fresh ha key.kept
  have hacc : ∀ i, POfs.unsigned q ≤ i → i < POfs.unsigned q + Γ.names.size s → 0 ≤ i ∧ i < n := fun i h₁ h₂ =>
    new.room i _ _ (((hkept b).perm hvb).mp (hacc i ⟨h₁, by change i < _ + ((Γ.names.size s).toNat : Int); omega⟩))
  have h₁ := hacc (POfs.unsigned q) (by omega) (by omega)
  have h₂ := hacc (POfs.unsigned q + Γ.names.size s - 1) (by omega) (by omega)
  have hl := Mem.storebytes_wrote hst
  refine ⟨(hkept b).trans hl.beside.kept, ?_, fun hp m' tw => ?_⟩
  · show events ((settle W ++ _) ++ (_ ++ _)) = []
    rw [events_append, events_append, events_settle, key.quiet]; rfl
  · obtain ⟨m₁', W', hrun, htwin, hspill, hout⟩ := key.run (fun i hi₁ hi₂ => hp i (by omega) (by omega)) m'
      (newc.twin ha tw.right _)
    have htwin' : Twin w a c (POfs.unsigned q + d) (Γ.names.size s) mB m₁' := by
      rwa [show POfs.unsigned q + d = POfs.unsigned o by omega]
    have hbytes : bytes = Mem.getN (Γ.names.size s).toNat 0 (PMap.get c mB.mem_contents) := by
      unfold Mem.loadbytes at hld
      split at hld
      · cases hld; rfl
      · contradiction
    rw [hbytes] at hl
    refine ⟨m₁', W', hrun, tw.copy (hkept c) hne htwin' ?_ hl, ?_, fun i hi => hout i (by omega)⟩
    · exact fun i hi => hout i (by omega)
    · refine (hspill.widen (by omega) (by omega)).more fun l hl hr => ?_
      refine .tail _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨l, hl, ?_⟩)))
      obtain ⟨_, _, _, rfl⟩ := isRead_iff.mp hr; rfl

/-! ## Initializers -/

theorem constant_eval {Γ₀ : Ctx} (hN : Γ₀.names = Γ.names) (hl : Γ₀.layout = Γ.layout) : ∀ {e : C.exp}, constant e →
    ∀ m, Objects.eval Γ₀ m e = Objects.eval Γ m e
  | .mk (.EConst c) _, _, m => by cases c <;> simp only [Objects.eval, hl]
  | .mk (.ECast t e) _, h, m => by
      simp only [constant] at h
      simp only [Objects.eval, Ctx.type, hN, constant_eval hN hl h]
  | .mk (.ESizeof _) _, h, _ | .mk (.EAlignof _) _, h, _ | .mk (.EVar _) _, h, _ | .mk (.EUnop _ _) _, h, _
  | .mk (.EBinop _ _ _ _) _, h, _ | .mk (.EConditional _ _ _) _, h, _ | .mk (.ECall _ _) _, h, _
  | .mk (.ECompound _ _) _, h, _ => by simp [constant] at h

/-- The zeros of an array. -/
theorem zeros_copies (T : Named w Γ Γ' x a₀ a g) {r : C.exp} {o₀ : Ptrofs}
    (hr : spot Γ.names x r = some o₀) (hd : POfs.unsigned o₀ = d) : ∀ {zs es : List C.exp} {m m₁ : Mem} {X : Log},
    New w b n m → zs.mapM (zeroLeaf Γ.names x r) = some es →
      Objects.perform (Ctx.only Γ b n) zs m = some ((), m₁, X) → Copies w Γ' a b d n (es.map (redirect g)) m m₁ X
  | [], es, m, m₁, X, _, hz, h => by
      cases hz; cases h; exact .nil
  | z :: zs, es, m, m₁, X, new, hz, h => by
      rw [List.mapM_cons] at hz
      obtain ⟨e, he, hz⟩ := Option.bind_eq_some_iff.mp hz
      obtain ⟨es', hes, hz⟩ := Option.bind_eq_some_iff.mp hz
      cases hz
      obtain ⟨v, m₂, A, B, hv, hs, rfl⟩ := perform_cons.mp h
      unfold zeroLeaf at he
      split at he
      case h_2 => cases he
      rename_i p e₀ u tz
      split at he
      case isFalse => cases he
      rename_i hconst
      obtain ⟨hplace, -⟩ := leaf_placed he
      obtain ⟨s, q, o, hs₁, hq, -⟩ := placedAt_iff hr hplace
      simp only [Objects.value, Objects.eval] at hv
      obtain ⟨t₁, ht₁, hv⟩ := Option.bind_eq_some_iff.mp hv
      obtain ⟨⟨i, _, Y⟩, h₁, hv⟩ := Option.bind_eq_some_iff.mp hv
      obtain ⟨s', hs', h₁⟩ := Option.bind_eq_some_iff.mp h₁
      obtain ⟨t, ht, h₁⟩ := Option.bind_eq_some_iff.mp h₁
      cases hs₁.symm.trans hs'
      rw [spot_eval (Γ := Ctx.only Γ b n) (only_find Γ b n) hq m] at h₁
      simp only [constant_eval (Γ₀ := Ctx.only Γ b n) (Γ := Γ) rfl rfl hconst] at h₁
      have key := leaf_copies T new hr hd he hs₁ ht ⟨q, hq, h₁⟩
      obtain ⟨v', rfl⟩ := assign_value h₁
      rw [show (Ctx.only Γ b n).names = Γ.names from rfl] at hv
      cases hv
      rw [List.append_nil]
      rw [List.map_cons]; exact key.then (zeros_copies T hr hd (new.kept key.kept) hes hs)

mutual
theorem spread_copies (T : Named w Γ Γ' x a₀ a g) : ∀ (i : C.init) {r p : C.exp} {es : List C.exp} {o₀ : Ptrofs}
    {b : Block} {d n : Int} {m m₁ : Mem} {X : Log}, spot Γ.names x r = some o₀ → POfs.unsigned o₀ = d → New w b n m →
      spread Γ.names x r p i = some es → initial Γ (Ctx.only Γ b n) m p i = some ((), m₁, X) →
      Copies w Γ' a b d n (es.map (redirect g)) m m₁ X
  | .Init_single (.mk (.ECompound t i) tu), r, p, es, o₀, b, d, n, m, m₁, X, hr, hd, new, hs, h => by
      simp only [spread] at hs
      split at hs
      case isFalse => cases hs
      rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      exact nested_copies T new hr hd hc.1.1 hc.1.2 hc.2
        (fun new ho hd h => spread_copies T i ho hd new hs h) h
  | .Init_single (.mk (.EConst _) _), _, _, _, _, _, _, _, _, _, _, hr, hd, new, hs, h
  | .Init_single (.mk (.ESizeof _) _), _, _, _, _, _, _, _, _, _, _, hr, hd, new, hs, h
  | .Init_single (.mk (.EAlignof _) _), _, _, _, _, _, _, _, _, _, _, hr, hd, new, hs, h
  | .Init_single (.mk (.EVar _) _), _, _, _, _, _, _, _, _, _, _, hr, hd, new, hs, h
  | .Init_single (.mk (.EUnop _ _) _), _, _, _, _, _, _, _, _, _, _, hr, hd, new, hs, h
  | .Init_single (.mk (.EBinop _ _ _ _) _), _, _, _, _, _, _, _, _, _, _, hr, hd, new, hs, h
  | .Init_single (.mk (.EConditional _ _ _) _), _, _, _, _, _, _, _, _, _, _, hr, hd, new, hs, h
  | .Init_single (.mk (.ECast _ _) _), _, _, _, _, _, _, _, _, _, _, hr, hd, new, hs, h
  | .Init_single (.mk (.ECall _ _) _), _, _, _, _, _, _, _, _, _, _, hr, hd, new, hs, h => by
      simp only [spread] at hs; exact plain_copies T new hr hd hs h
  | .Init_array is, r, p, es, o₀, b, d, n, m, m₁, X, hr, hd, new, hs, h => by
      simp only [spread] at hs
      simp only [initial] at h
      split at hs
      · rename_i t k u hu
        rw [hu] at h
        exact elements_copies T is hr hd new hs h
      · cases hs
  | .Init_struct _ fs, r, p, es, o₀, b, d, n, m, m₁, X, hr, hd, new, hs, h => by
      simp only [spread] at hs
      simp only [initial] at h
      exact fields_copies T fs hr hd new hs h
  | .Init_union _ f i, r, p, es, o₀, b, d, n, m, m₁, X, hr, hd, new, hs, h => by
      simp only [spread] at hs
      simp only [initial] at h
      exact spread_copies T i hr hd new hs h
termination_by structural i => i

theorem elements_copies (T : Named w Γ Γ' x a₀ a g) : ∀ (is : List C.init) {r p : C.exp} {t : C.typ} {l k : Nat}
    {es : List C.exp} {o₀ : Ptrofs} {b : Block} {d n : Int} {m m₁ : Mem} {X : Log},
      spot Γ.names x r = some o₀ → POfs.unsigned o₀ = d → New w b n m →
      spreadElements Γ.names x r p t l k is = some es →
      elements Γ (Ctx.only Γ b n) m p t l k is = some ((), m₁, X) → Copies w Γ' a b d n (es.map (redirect g)) m m₁ X
  | [], r, p, t, l, k, es, o₀, b, d, n, m, m₁, X, hr, hd, new, hs, h => by
      simp only [spreadElements] at hs
      simp only [elements] at h
      obtain ⟨zs, hz, h⟩ := Option.bind_eq_some_iff.mp h
      rw [hz] at hs
      exact zeros_copies T hr hd new hs h
  | i :: is, r, p, t, l, k, es, o₀, b, d, n, m, m₁, X, hr, hd, new, hs, h => by
      simp only [spreadElements] at hs
      split at hs
      · rename_i es₁ es₂ h₁ h₂
        cases hs
        simp only [elements] at h
        obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨⟨_, m₂, A⟩, hi, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨⟨_, _, B⟩, his, h⟩ := Option.bind_eq_some_iff.mp h
        cases h
        have key := spread_copies T i hr hd new h₁ hi
        rw [List.map_append]; exact key.then (elements_copies T is hr hd (new.kept key.kept) h₂ his)
      · cases hs
termination_by structural is => is

theorem fields_copies (T : Named w Γ Γ' x a₀ a g) : ∀ (fs : List (C.field × C.init)) {r p : C.exp}
    {es : List C.exp} {o₀ : Ptrofs} {b : Block} {d n : Int} {m m₁ : Mem} {X : Log},
      spot Γ.names x r = some o₀ → POfs.unsigned o₀ = d → New w b n m →
      spreadFields Γ.names x r p fs = some es →
      fields Γ (Ctx.only Γ b n) m p fs = some ((), m₁, X) → Copies w Γ' a b d n (es.map (redirect g)) m m₁ X
  | [], r, p, es, o₀, b, d, n, m, m₁, X, hr, hd, new, hs, h => by
      simp only [spreadFields] at hs; simp only [fields] at h
      cases hs; cases h; exact .nil
  | (f, i) :: fs, r, p, es, o₀, b, d, n, m, m₁, X, hr, hd, new, hs, h => by
      simp only [spreadFields] at hs
      split at hs
      · rename_i es₁ es₂ h₁ h₂
        cases hs
        simp only [fields] at h
        obtain ⟨⟨_, m₂, A⟩, hi, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨⟨_, _, B⟩, his, h⟩ := Option.bind_eq_some_iff.mp h
        cases h
        have key := spread_copies T i hr hd new h₁ hi
        rw [List.map_append]; exact key.then (fields_copies T fs hr hd (new.kept key.kept) h₂ his)
      · cases hs
termination_by structural fs => fs
end

/-! ## A step of the initializer -/

theorem spot_reading {N : Names} : ∀ {e : C.exp} {q : Ptrofs}, spot N x e = some q → reading e
  | .mk (.EVar _) _, _, _ => by simp only [reading]
  | .mk (.EUnop op e) _, q, h => by
      cases op with
      | Odot f =>
        simp only [spot] at h
        split at h
        · rename_i ho _
          simp only [reading, spot_reading ho, Scalars.unary, Bool.and_self]
        · contradiction
      | _ => simp [spot] at h
  | .mk (.EBinop op e i u) _, q, h => by
      cases op with
      | Oindex =>
        rcases i with ⟨d, ti⟩
        cases d with
        | EConst c => cases c with
          | CInt n k w =>
            simp only [spot] at h
            split at h
            · rename_i ho _ _
              simp only [reading, spot_reading ho, Scalars.binary, Bool.and_self]
            · contradiction
          | _ => simp [spot] at h
        | _ => simp [spot] at h
      | _ => simp [spot] at h
  | .mk (.EConst _) _, _, h | .mk (.ESizeof _) _, _, h | .mk (.EAlignof _) _, _, h
  | .mk (.ECast _ _) _, _, h | .mk (.EConditional _ _ _) _, _, h | .mk (.ECall _ _) _, _, h
  | .mk (.ECompound _ _) _, _, h => by simp [spot] at h

/-- The assignments of `scatter` do what the assignment of the literal does. -/
theorem literal_world (T : Named w Γ Γ' x a₀ a g) {p e : C.exp} {es : List C.exp} {o : Ptrofs}
    (hs : scatter Γ.names x (gets p e) = some es) (ho : spot Γ.names x p = some o) {s tc : Ctypes.type}
    {q : Option Ctypes.type} (hs₁ : Γ.names.type p.etyp = some s) {j : Item}
    (he : evalBinary Γ.names.toComposites .Oassign s tc q (some (.place a₀ o, w.left, [])) (fun m => eval Γ m e) =
      some (j, m₁, X)) :
    ∃ m₁' X', Objects.perform Γ' (es.map (redirect g)) w.right = some ((), m₁', X') ∧ ∃ u : World, w ≤ u ∧
      u.map = w.map ∧ m₁ = u.left ∧ m₁' = u.right ∧ LogSub no u X X' := by
  unfold scatter gets at hs
  split at hs
  case h_2 => cases hs
  rename_i p t i tu u te hgets
  cases hgets
  split at hs
  case isFalse => cases hs
  rename_i hc
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨hty, hrec⟩, hal⟩ := hc
  unfold laid at hal
  rw [ho, hty, hs₁] at hal
  rw [hs₁] at hty
  have hac := (isRecord_iff hty).mp hrec
  simp only [aligned, hac, Bool.and_eq_true, decide_eq_true_eq] at hal
  -- the parts of the left run
  obtain ⟨v₀, m₃, Y₀, v₁, Z, hv₀, hcast, hassign, -, rfl, rfl⟩ := assign_iff.mp he
  obtain ⟨rfl, hac'⟩ := cast_struct hac hcast
  rw [rvalue_copy hac'] at hv₀
  obtain ⟨⟨j, _, V⟩, hj, hv₀⟩ := Option.bind_eq_some_iff.mp hv₀
  simp only [eval, hty, Option.bind_eq_bind, Option.bind_some] at hj
  cases ha : Mem.alloc w.left 0 (Γ.names.size s) with
  | mk mA c =>
  rw [ha] at hj
  obtain ⟨⟨_, mB, W⟩, hi, hj⟩ := Option.bind_eq_some_iff.mp hj
  cases hj
  simp only [fetch, hac', Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hv₀
  obtain ⟨rfl, rfl, rfl⟩ := hv₀
  simp only [assign, hac] at hassign
  obtain ⟨_, -, hassign⟩ := Option.bind_eq_some_iff.mp hassign
  obtain ⟨bytes, hld, hassign⟩ := Option.bind_eq_some_iff.mp hassign
  obtain ⟨m₄, hst, hassign⟩ := Option.bind_eq_some_iff.mp hassign
  cases hassign
  -- the right side
  have hmaps := T.maps
  have new := New.make w.inj (fun _ h => h) ha
  have key := spread_copies T i ho rfl new hs hi
  have hkept := Kept.fresh ha key.kept
  have hvalid := Mem.valid_block_inject_1 hmaps w.inj
  have hlen := Mem.loadbytes_length _ _ _ _ _ hld
  have hacc := Mem.storebytes_range_perm _ _ _ _ _ hst
  rw [hlen] at hacc
  have hopen : Open w a (POfs.unsigned o) (Γ.names.size s) := fun i h₁ h₂ => by
    have := ((hkept a₀).perm hvalid).mp (hacc i ⟨h₁, by change i < _ + ((Γ.names.size s).toNat : Int); omega⟩)
    simpa using Mem.perm_inject hmaps w.inj this
  obtain ⟨m₁', X', hrun, htwin, hspill, hout⟩ := key.run hopen w.right (new.twin ha (.refl a w.right) _)
  have hbytes : bytes = Mem.getN (Γ.names.size s).toNat 0 (PMap.get c mB.mem_contents) := by
    unfold Mem.loadbytes at hld
    split at hld
    · cases hld; rfl
    · contradiction
  rw [hbytes] at hst
  obtain ⟨u, hu, hmap, hl₁, hr₁⟩ := htwin.world (hkept c) hmaps hout (Mem.storebytes_wrote hst)
  refine ⟨m₁', X', hrun, u, hu, hmap, hl₁, hr₁, ⟨fun r hr => .inl ?_, ?_⟩⟩
  · rcases hspill r hr with ⟨hread, l, hl, hlr, hs⟩ | ⟨lo, hi, rfl, h₁, h₂⟩
    · refine ⟨l, List.mem_append_left _ (.tail _ (List.mem_append_left _
        (List.mem_map.mpr ⟨l, hl, ?_⟩))), hs.mono fun hb => by simpa only [World.maps, hmap] using hb⟩
      obtain ⟨_, _, _, rfl⟩ := isRead_iff.mp hlr; rfl
    · refine ⟨.bytes .pending a₀ (POfs.unsigned o) (POfs.unsigned o + Γ.names.size s), ?_,
        .bytes (by simpa only [World.maps, hmap] using hmaps) (.same _) h₁ h₂⟩
      exact List.mem_append_right _ (List.mem_append_right _ (.head _))
  · rw [hspill.quiet]
    symm
    show events ((settle W ++ _) ++ (_ ++ _)) = []
    rw [events_append, events_append, events_settle, key.quiet]
    rfl

/-- If a part of the object is found, so is the object. -/
theorem spot_root {N : Names} : ∀ {e : C.exp} {q : Ptrofs}, spot N x e = some q → ∀ {r}, Objects.eval Γ m e = some r →
    ∃ a₀, Γ.find x = some a₀
  | .mk (.EVar id) _, q, h, r, he => by
      simp only [spot] at h
      split at h
      · rename_i hi
        rw [beq_iff_eq] at hi
        simp only [Objects.eval, hi] at he
        obtain ⟨a, ha, -⟩ := Option.bind_eq_some_iff.mp he
        exact ⟨a, ha⟩
      · contradiction
  | .mk (.EUnop op e) _, q, h, r, he => by
      cases op with
      | Odot f =>
        simp only [spot] at h
        split at h
        · rename_i ho _
          simp only [Objects.eval] at he
          obtain ⟨_, _, he⟩ := Option.bind_eq_some_iff.mp he
          obtain ⟨_, he, -⟩ := Option.bind_eq_some_iff.mp he
          exact spot_root ho he
        · contradiction
      | _ => simp [spot] at h
  | .mk (.EBinop op e i u) _, q, h, r, he => by
      cases op with
      | Oindex =>
        rcases i with ⟨d, ti⟩
        cases d with
        | EConst c => cases c with
          | CInt n k w =>
            simp only [spot] at h
            split at h
            · rename_i ho _ _
              rw [Objects.eval] at he
              obtain ⟨_, _, he⟩ := Option.bind_eq_some_iff.mp he
              obtain ⟨_, _, he⟩ := Option.bind_eq_some_iff.mp he
              obtain ⟨_, he, -⟩ := Option.bind_eq_some_iff.mp he
              obtain ⟨_, he, -⟩ := Option.bind_eq_some_iff.mp he
              exact spot_root ho he
            · contradiction
          | _ => simp [spot] at h
        | _ => simp [spot] at h
      | _ => simp [spot] at h
  | .mk (.EConst _) _, _, h, _, _ | .mk (.ESizeof _) _, _, h, _, _ | .mk (.EAlignof _) _, _, h, _, _
  | .mk (.ECast _ _) _, _, h, _, _ | .mk (.EConditional _ _ _) _, _, h, _, _ | .mk (.ECall _ _) _, _, h, _, _
  | .mk (.ECompound _ _) _, _, h, _, _ => by simp [spot] at h

theorem redirect_id : ∀ e : C.exp, redirect (fun p => p) e = e
  | .mk (.EBinop _ _ _ _) _ | .mk (.EConst _) _ | .mk (.ESizeof _) _ | .mk (.EAlignof _) _ | .mk (.EVar _) _
  | .mk (.EUnop _ _) _ | .mk (.EConditional _ _ _) _ | .mk (.ECast _ _) _ | .mk (.ECompound _ _) _
  | .mk (.ECall _ _) _ => rfl

/-- The same for a step in the initializer of a local object. -/
theorem scatter_world (h : CtxT w Γ Γ') (hv : ∀ i c, i ≠ x → Γ.find i = some c → Γ.find x ≠ some c)
    (hl : ∀ l c, Γ.layout.literal l = some c → Γ.find x ≠ some c) {e : C.exp} {es : List C.exp}
    (hs : scatter Γ.names x e = some es) {v : Val} (he : value Γ w.left e = some (v, m₁, X)) :
    ∃ m₁' X', Objects.perform Γ' es w.right = some ((), m₁', X') ∧ ∃ u : World, w ≤ u ∧ u.map = w.map ∧
      m₁ = u.left ∧ m₁' = u.right ∧ LogSub no u X X' := by
  have hs₀ := hs
  unfold scatter at hs
  split at hs
  case h_2 => cases hs
  rename_i p t i tu u te
  split at hs
  case isFalse => cases hs
  rename_i hc
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨hty, -⟩, hal⟩ := hc
  unfold laid at hal
  split at hal
  case h_2 => cases hal
  rename_i s o hs₁ ho
  rw [hs₁] at hty
  simp only [value, eval] at he
  obtain ⟨t₀, -, he⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨⟨j, _, Y⟩, h₁, he⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨s', hs', h₁⟩ := Option.bind_eq_some_iff.mp h₁
  obtain ⟨tc, htc, h₁⟩ := Option.bind_eq_some_iff.mp h₁
  cases hty.trans hs'
  rw [eval_reading (spot_reading ho)] at h₁
  obtain ⟨a₀, hx⟩ : ∃ a₀, Γ.find x = some a₀ := by
    cases hp : Objects.eval Γ w.left p with
    | none => rw [hp] at h₁; cases h₁
    | some r => exact spot_root ho hp
  rw [spot_eval hx ho] at h₁
  obtain ⟨a, hx', hmaps⟩ := h.find x a₀ hx
  have T : Named w Γ Γ' x a₀ a fun p => p :=
    ⟨h, hmaps, fun _ => rfl, fun _ _ hq => spot_eval hx' (by rw [← h.names]; exact hq),
      fun i c hi hc e => hv i c hi hc (e ▸ hx), fun l c hc e => hl l c hc (e ▸ hx)⟩
  obtain ⟨v', rfl⟩ := assign_value h₁
  cases he
  obtain ⟨m₁', X', hrun, u, hu, hmap, hl₁, hr₁, hX⟩ :=
    literal_world T (p := p) (e := .mk (.ECompound t i) tu) (es := es) (by rw [← hs₀]; rfl) ho hs' h₁
  refine ⟨m₁', X', ?_, u, hu, hmap, hl₁, hr₁, by rwa [List.append_nil]⟩
  rwa [List.map_congr_left fun e _ => redirect_id e, List.map_id'] at hrun

end LCC.Cparser.CSemantics.Objects.Temp
