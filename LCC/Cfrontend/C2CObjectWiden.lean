/-
  More external functions in a unit. A unit may get imports that it never
  calls. The blocks of its literals then have other numbers, but its run
  gives the same result and the same events. The start memories are
  compared by a check, as the ones of the typed semantics and of the
  program are.
-/
import LCC.Cfrontend.C2CObjectUnit

namespace LCC.Cfrontend.C2CProof.Objects
open Cparser
open Cparser.CSemantics.Objects hiding Local World Room join After events_append

/-- The objects and literals of a unit in two placements. -/
def partners (Λ Λ' : Layout) (xs : List (Nat × (Int × Permission)))
    (ys : List (C.constant × (Int × Permission))) : Option (List Placed) := do
  let as ← xs.mapM fun x => do return (← Λ.symbol x.1, ← Λ'.symbol x.1, x.2)
  let bs ← ys.mapM fun y => do return (← Λ.literal y.1, ← Λ'.literal y.1, y.2)
  return as ++ bs

/-- The start `I'` with the objects `os'` has everything of `I`. -/
def widens (os os' : List Object) (I I' : Start) : Bool :=
  match objectExtents I.names os, literalExtents os, objectExtents I'.names os', literalExtents os' with
  | some xs, some ys, some xs', some ys' =>
    match partners I.layout I'.layout xs ys with
    | some rs =>
      let ρ := blocksOf rs
      (ρ.map (·.1)).Nodup && (ρ.map (·.2)).Nodup && xs.all (fun x => xs'.contains x) && ys.all (fun y => decide (y ∈ ys')) &&
        rs.all (fun r => r.2.2.2 = .Nonempty || bytesFit ρ I.mem I'.mem r.1 r.2.1 r.2.2.1)
    | none => false
  | _, _, _, _ => false

/-- An object has the block of its name. -/
theorem place_object {N : Names} {os : List Object} {gs : List Block} {Λ : Layout} {m : Mem}
    (h : place N os = some (gs, Λ, m)) {o : Object} (ho : o ∈ os) :
    ∃ b, Λ.symbol o.stamp = some b ∧ (gs.zip os).lookup b = some o := by
  obtain ⟨_, _, _, _, hl, hd, _⟩ := place_sized h
  simp only [place] at h
  obtain ⟨_, hu, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ts, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ps, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨bs, m₁⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨m₂, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨m₃, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨m₄, _, h⟩ := Option.bind_eq_some_iff.mp h
  have hu : (os.map Object.stamp).Nodup := by simpa [guard] using hu
  cases h
  generalize List.take os.length bs = gs at *
  dsimp only
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ho
  have hi' : i < gs.length := by omega
  refine ⟨gs[i], lookup_of_nodup ?_ ?_, lookup_of_nodup ?_ ?_⟩
  · rw [List.map_fst_zip (by simp; omega)]; exact hu
  · refine List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simp⟩
  · rw [List.map_fst_zip (by omega)]; exact hd
  · exact List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simp⟩

variable {X : Model} {N : Names} {os es : List Object} {gs gs' : List Block} {Λ Λ' : Layout} {m m' : Mem}

/-- The two starts are related. -/
theorem widens_world (h : widens os (os ++ es) ⟨N, Λ, calleeAt (gs.zip os), m⟩
      ⟨N, Λ', calleeAt (gs'.zip (os ++ es)), m'⟩)
    (hp : place N os = some (gs, Λ, m)) (hp' : place N (os ++ es) = some (gs', Λ', m')) :
    ∃ w : World, w.left = m ∧ w.right = m' ∧ LayoutRel w Λ Λ' ∧ ∀ b c,
      calleeAt (gs.zip os) b = some c → ∃ b', w.maps b b' ∧ calleeAt (gs'.zip (os ++ es)) b' = some c := by
  obtain ⟨xs, ys, hxs, hys, _, _, hs, hl, hs', hl', hc⟩ := place_sized hp
  obtain ⟨xs₁, ys₁, hxs₁, hys₁, _, _, hs₁, hl₁, _, _, _⟩ := place_sized hp'
  unfold widens at h
  dsimp only at h
  rw [hxs, hys, hxs₁, hys₁] at h
  dsimp only at h
  split at h <;> try contradiction
  rename_i rs hrs
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.contains_iff_mem,
    Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨hleft, hright⟩, hx⟩, hy⟩, hbytes⟩ := h
  obtain ⟨as, has, hrs⟩ := Option.bind_eq_some_iff.mp hrs
  obtain ⟨bs, hbs, hrs⟩ := Option.bind_eq_some_iff.mp hrs
  cases hrs
  have hsym : ∀ {i e}, (i, e) ∈ xs → ∃ b b', Λ.symbol i = some b ∧ Λ'.symbol i = some b' ∧
      (b, b', e) ∈ as ++ bs := by
    intro i e hi
    obtain ⟨y, hy, h⟩ := mem_mapM has _ hi
    obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', hb', h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    exact ⟨b, b', hb, hb', List.mem_append_left _ hy⟩
  have hlit : ∀ {c e}, (c, e) ∈ ys → ∃ b b', Λ.literal c = some b ∧ Λ'.literal c = some b' ∧
      (b, b', e) ∈ as ++ bs := by
    intro i e hi
    obtain ⟨y, hy, h⟩ := mem_mapM hbs _ hi
    obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', hb', h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    exact ⟨b, b', hb, hb', List.mem_append_right _ hy⟩
  have hfits : ∀ b b', (b, b') ∈ blocksOf (as ++ bs) → Matches (blocksOf (as ++ bs)) m m' b b' := by
    intro b b' hb
    obtain ⟨⟨c, c', e⟩, hr, he⟩ := List.mem_map.mp hb
    cases he
    refine ⟨e.1, e.2, ?_, ?_, hbytes _ hr⟩ <;> rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨x, hi, h⟩ := mapM_some has _ hr
      obtain ⟨b₁, hb₁, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨b₂, hb₂, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      obtain ⟨b₃, hb₃, hz⟩ := hs x.1 x.2 hi
      rw [hb₁] at hb₃; cases hb₃
      exact hz.extent
    · obtain ⟨x, hi, h⟩ := mapM_some hbs _ hr
      obtain ⟨b₁, hb₁, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨b₂, hb₂, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      obtain ⟨b₃, hb₃, hz⟩ := hl x.1 x.2 hi
      rw [hb₁] at hb₃; cases hb₃
      exact hz.extent
    · obtain ⟨x, hi, h⟩ := mapM_some has _ hr
      obtain ⟨b₁, hb₁, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨b₂, hb₂, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      obtain ⟨b₃, hb₃, hz⟩ := hs₁ x.1 x.2 (hx _ hi)
      rw [hb₂] at hb₃; cases hb₃
      exact hz.extent
    · obtain ⟨x, hi, h⟩ := mapM_some hbs _ hr
      obtain ⟨b₁, hb₁, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨b₂, hb₂, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      obtain ⟨b₃, hb₃, hz⟩ := hl₁ x.1 x.2 (hy _ hi)
      rw [hb₂] at hb₃; cases hb₃
      exact hz.extent
  have hmap : ∀ {b b' e}, (b, b', e) ∈ as ++ bs → (blocksOf (as ++ bs)).inj b = some (b', 0) := by
    intro b b' e hr
    unfold Links.inj
    rw [lookup_of_nodup hleft (List.mem_map.mpr ⟨_, hr, rfl⟩)]
    rfl
  refine ⟨opening _ m m' hright hfits, rfl, rfl, ⟨?_, ?_⟩, ?_⟩
  · intro i b hb
    obtain ⟨e, he⟩ := hs' i b hb
    obtain ⟨c, b', hc, hb', hr⟩ := hsym he
    rw [hb] at hc; cases hc
    exact ⟨b', hb', hmap hr⟩
  · intro i b hb
    obtain ⟨e, he⟩ := hl' i b hb
    obtain ⟨c, b', hc, hb', hr⟩ := hlit he
    rw [hb] at hc; cases hc
    exact ⟨b', hb', hmap hr⟩
  · intro b c hb
    obtain ⟨o, ho⟩ : ∃ o, (gs.zip os).lookup b = some o := by
      unfold calleeAt at hb
      cases h : (gs.zip os).lookup b with
      | none => rw [h] at hb; contradiction
      | some o => exact ⟨o, rfl⟩
    have hsy := hc _ _ ho
    obtain ⟨e, he⟩ := hs' _ b hsy
    obtain ⟨c', b', hc', hb', hr⟩ := hsym he
    rw [hsy] at hc'; cases hc'
    obtain ⟨b₂, hb₂, hl₂⟩ := place_object hp'
      (List.mem_append_left es (List.of_mem_zip (mem_of_lookup ho)).2)
    rw [hb'] at hb₂; cases hb₂
    refine ⟨b', hmap hr, ?_⟩
    unfold calleeAt at hb ⊢
    rw [ho] at hb
    rw [hl₂]
    exact hb

/-- **A unit with more imports runs alike.** -/
theorem widens_run (hX : X.Natural) (h : widens os (os ++ es) ⟨N, Λ, calleeAt (gs.zip os), m⟩
      ⟨N, Λ', calleeAt (gs'.zip (os ++ es)), m'⟩)
    (hp : place N os = some (gs, Λ, m)) (hp' : place N (os ++ es) = some (gs', Λ', m'))
    (hflat : Flat N (calleeAt (gs'.zip (os ++ es)))) {f : C.fundef} (hf : nested f.fd_body = [])
    {n : Nat} {r : Int32 × Trace}
    (run : runLinkedMain X n ⟨N, Λ, calleeAt (gs.zip os), m⟩ f = some r) :
    runLinkedMain X n ⟨N, Λ', calleeAt (gs'.zip (os ++ es)), m'⟩ f = some r := by
  obtain ⟨w, rfl, rfl, hΛ, hcode⟩ := widens_world h hp hp'
  unfold runLinkedMain at run ⊢
  dsimp only at run ⊢
  obtain ⟨⟨v, m₁, Z⟩, hrun, run⟩ := Option.bind_eq_some_iff.mp run
  have hφ : OracleRel w (callWith X N Λ (calleeAt (gs.zip os)) n)
      (callWith X N Λ' (calleeAt (gs'.zip (os ++ es))) n) := by
    rw [← call_lower hflat]
    refine callWith_sim hX (fun b c hc => ?_) hΛ (Nat.le_refl n)
    obtain ⟨b', hb, hc'⟩ := hcode b c hc
    exact ⟨b', hb, by simp [hc']⟩
  obtain ⟨⟨v', m₂, Z'⟩, hrun', u, _, _, _, hZ, hv⟩ :=
    runFun_sim (f := f) hφ hΛ (Nat.le_refl n) (ListForall2.nil (P := w.rel)) _ hrun
  rw [runFun_lower hf] at hrun'
  rw [hrun']
  cases v <;> try contradiction
  cases hv
  rw [← run, Option.bind_eq_bind, Option.bind_some]
  exact congrArg (fun t => some (_, t)) hZ.events

end LCC.Cfrontend.C2CProof.Objects
