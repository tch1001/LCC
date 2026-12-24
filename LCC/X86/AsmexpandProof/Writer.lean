/-
  Effects of external functions that read bytes, write bytes or copy pieces of
  memory, and print a line, the same as in the typed source semantics.
-/
import LCC.X86.AsmexpandProof.Write
import LCC.Cparser.ObjectWriter

namespace LCC.AsmexpandProof

open LCC.Cparser.CSemantics.Objects

/-- The bytes that the pieces stand for, with their addresses. A piece can
    copy what an earlier one has written. -/
def patches (vs : List Val) : List (Nat × Int × Piece) → Mem → Option (List Patch)
  | [], _ => some []
  | w :: ws, m => do
    let (ys, _) ← w.2.2.fetch vs m
    match ys with
    | [] => patches vs ws m
    | y :: ys =>
      let (b, q) ← target vs w.1 w.2.1
      let m' ← Mem.storebytes m b q (y :: ys)
      return (b, q, y :: ys) :: (← patches vs ws m')

/-- Result, writes and events of a call. -/
def Open.change (W : Writer) : Open.Change := fun name sg vs m => do
  let as ← vs.mapM Arg.of
  let (e, _) ← (W name sg as).run vs m
  let v ← e.value.get vs sg.sig_res
  return (v, ← patches vs e.writes m, events e.log)

variable {vs : List Val} {m m' : Mem} {ps : List Patch}

/-- The pieces one after the other. -/
theorem patches_cons {w : Nat × Int × Piece} {ws : List (Nat × Int × Piece)} : patches vs (w :: ws) m = some ps ↔
    ∃ ys X, w.2.2.Holds vs m ys X ∧ (ys = [] ∧ patches vs ws m = some ps ∨
      0 < ys.length ∧ ∃ b q m₁ qs, target vs w.1 w.2.1 = some (b, q) ∧ Mem.storebytes m b q ys = some m₁ ∧
        patches vs ws m₁ = some qs ∧ ps = (b, q, ys) :: qs) := by
  simp only [patches, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists, Piece.fetch_iff]
  refine exists_congr fun ys => exists_congr fun X => and_congr_right fun _ => ?_
  cases ys with
  | nil => simp
  | cons y ys =>
    simp only [Option.bind_eq_some_iff, Prod.exists, Option.pure_def, Option.some.injEq, reduceCtorEq, false_and,
      false_or, List.length_cons, Nat.zero_lt_succ, true_and]
    constructor
    · rintro ⟨b, q, ht, m₁, hs, qs, hq, rfl⟩
      exact ⟨b, q, m₁, qs, ht, hs, hq, rfl⟩
    · rintro ⟨b, q, m₁, qs, ht, hs, hq, rfl⟩
      exact ⟨b, q, ht, m₁, hs, qs, hq, rfl⟩

/-- These are the writes of the source semantics. -/
theorem patches_deposits : ∀ {ws : List (Nat × Int × Piece)} {m : Mem} {ps : List Patch}, patches vs ws m = some ps →
    ∃ m' X, deposits vs ws m = some (m', X) ∧ patch ps m = some m'
  | [], m, _, h => by cases h; exact ⟨m, [], rfl, rfl⟩
  | w :: ws, m, _, h₀ => by
    obtain ⟨ys, X, hh, ⟨rfl, h⟩ | ⟨pos, b, q, m₁, qs, ht, hs, h, rfl⟩⟩ := patches_cons.mp h₀
    · obtain ⟨m', Y, hd, hp⟩ := patches_deposits h
      exact ⟨m', _, deposits_cons.mpr ⟨m, X, Y, .none hh, hd, rfl⟩, hp⟩
    · obtain ⟨m', Y, hd, hp⟩ := patches_deposits h
      exact ⟨m', _, deposits_cons.mpr ⟨m₁, _, Y, .some hh pos ht hs, hd, rfl⟩, patch_cons.mpr ⟨m₁, hs, hp⟩⟩

theorem deposits_patches : ∀ {ws : List (Nat × Int × Piece)} {m m' : Mem} {X : Log}, deposits vs ws m = some (m', X) →
    ∃ ps, patches vs ws m = some ps
  | [], _, _, _, _ => ⟨[], rfl⟩
  | w :: ws, _, _, _, h₀ => by
    obtain ⟨m₁, X, Y, hd, h, rfl⟩ := deposits_cons.mp h₀
    obtain ⟨ps, hp⟩ := deposits_patches h
    cases hd with
    | none hh => exact ⟨ps, patches_cons.mpr ⟨_, _, hh, .inl ⟨rfl, hp⟩⟩⟩
    | some hh pos ht hs => exact ⟨_, patches_cons.mpr ⟨_, _, hh, .inr ⟨pos, _, _, m₁, ps, ht, hs, hp, rfl⟩⟩⟩

variable {W : Writer} {name : String} {sg : Signature} {v : Val} {t : Trace}

theorem Open.change_iff : Open.change W name sg vs m = some (v, ps, t) ↔ ∃ as e X, vs.mapM Arg.of = some as ∧
    (W name sg as).run vs m = some (e, X) ∧ e.value.get vs sg.sig_res = some v ∧ patches vs e.writes m = some ps ∧
      t = events e.log := by
  unfold Open.change
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists, Option.pure_def, Option.some.injEq, Prod.mk.injEq]
  constructor
  · rintro ⟨as, has, e, X, hr, v, hv, ps, hp, rfl, rfl, rfl⟩
    exact ⟨as, e, X, has, hr, hv, hp, rfl⟩
  · rintro ⟨as, e, X, has, hr, hv, hp, rfl⟩
    exact ⟨as, has, e, X, hr, v, hv, ps, hp, rfl, rfl, rfl⟩

/-- **This is the relation which stands for external functions in every
    CompCert semantics under `W.calls`.** -/
theorem Open.change_sem {ge : Senv.T} : W.sem name sg ge vs m t v m' ↔
    ∃ ps, Open.change W name sg vs m = some (v, ps, t) ∧ patch ps m = some m' := by
  rw [Writer.sem_iff]
  constructor
  · rintro ⟨as, e, X, Y, has, hr, hv, hd, rfl⟩
    obtain ⟨ps, hp⟩ := deposits_patches hd
    obtain ⟨m₁, Z, hd', run⟩ := patches_deposits hp
    cases hd.symm.trans hd'
    exact ⟨ps, Open.change_iff.mpr ⟨as, e, X, has, hr, hv, hp, rfl⟩, run⟩
  · rintro ⟨ps, h, run⟩
    obtain ⟨as, e, X, has, hr, hv, hp, rfl⟩ := Open.change_iff.mp h
    obtain ⟨m₁, Y, hd, run'⟩ := patches_deposits hp
    cases run.symm.trans run'
    exact ⟨as, e, X, Y, has, hr, hv, hd, rfl⟩

/-- A call has at most one event, an output. -/
theorem Open.change_event (h : Open.change W name sg vs m = some (v, ps, t)) : t = E0 ∨ ∃ a v, t = [.Event_annot a v] := by
  obtain ⟨_, e, _, _, _, _, _, rfl⟩ := Open.change_iff.mp h
  unfold Effect.log
  cases e.output with
  | none => exact .inl rfl
  | some e => exact .inr ⟨_, _, rfl⟩

/-! ## More permissions -/

variable {b : Block} {lost : Int → Bool}

theorem conceal_storebytes {b' : Block} {q : Int} {ys : List Memval} {m₁ : Mem}
    (h : Mem.storebytes (conceal b lost m) b' q ys = some m₁) :
    ∃ m₂, Mem.storebytes m b' q ys = some m₂ ∧ m₁ = conceal b lost m₂ := by
  have range := Mem.storebytes_range_perm _ _ _ _ _ h
  unfold Mem.storebytes at h
  rw [if_pos range] at h
  cases h
  refine ⟨_, by
    unfold Mem.storebytes
    rw [if_pos (show Mem.range_perm m b' q (q + ys.length) .Cur .Writable from fun i hi => (conceal_perm.mp (range i hi)).2)], rfl⟩

theorem conceal_holds {w : Piece} {ys : List Memval} {X : Log} (h : w.Holds vs (conceal b lost m) ys X) : w.Holds vs m ys X := by
  cases h with
  | bytes xs => exact .bytes xs
  | none i o => exact .none i o
  | copy ht hl => exact .copy ht (conceal_loadbytes hl)

theorem conceal_patches : ∀ {ws : List (Nat × Int × Piece)} {m : Mem} {ps : List Patch},
    patches vs ws (conceal b lost m) = some ps → patches vs ws m = some ps
  | [], _, _, h => h
  | w :: ws, m, _, h₀ => by
    obtain ⟨ys, X, hh, ⟨rfl, h⟩ | ⟨pos, b, q, m₁, qs, ht, hs, h, rfl⟩⟩ := patches_cons.mp h₀
    · exact patches_cons.mpr ⟨_, X, conceal_holds hh, .inl ⟨rfl, conceal_patches h⟩⟩
    · obtain ⟨m₂, hs', rfl⟩ := conceal_storebytes hs
      exact patches_cons.mpr ⟨ys, X, conceal_holds hh, .inr ⟨pos, b, q, m₂, qs, ht, hs', conceal_patches h, rfl⟩⟩

/-- A call that needs no permission for some bytes does the same with it. -/
theorem Open.change_grow {r : Val × List Patch × Trace} (h : Open.change W name sg vs (conceal b lost m) = some r) :
    Open.change W name sg vs m = some r := by
  obtain ⟨v, ps, t⟩ := r
  obtain ⟨as, e, X, has, hr, hv, hp, rfl⟩ := Open.change_iff.mp h
  obtain ⟨Z, hz⟩ := Reader.run_of_byte (m' := m) (vs' := vs) (fun hb => by
    obtain ⟨b', q, hv, hl, rfl⟩ := Reader.byte_iff.mp hb
    exact ⟨_, Reader.byte_iff.mpr ⟨b', q, hv, conceal_loadbytes hl, rfl⟩⟩) _ hr
  exact Open.change_iff.mpr ⟨as, e, Z, has, hz, hv, conceal_patches hp, rfl⟩

/-! ## Injected memories -/

variable {j : Val.Meminj} {us : List Val}

theorem patches_inject (hvs : ListForall2 (Val.inject j) vs us) : ∀ {ws : List (Nat × Int × Piece)} {m m' : Mem}
    {ps : List Patch}, Mem.inject j m m' → patches vs ws m = some ps →
    ∃ qs, patches us ws m' = some qs ∧
      ListForall2 (fun x y => ∃ d, j x.1 = some (y.1, d) ∧ y.2.1 = x.2.1 + d ∧ ListForall2 (memval_inject j) x.2.2 y.2.2) ps qs
  | [], _, _, _, _, h => by cases h; exact ⟨[], rfl, .nil⟩
  | w :: ws, m, m', _, hm, h₀ => by
    obtain ⟨ys, X, hh, h⟩ := patches_cons.mp h₀
    obtain ⟨ys', X', hh', hy, _⟩ := hh.inject hm hvs
    rcases h with ⟨rfl, h⟩ | ⟨pos, b, q, m₁, qs, ht, hs, h, rfl⟩
    · cases hy
      obtain ⟨qs, hq, r⟩ := patches_inject hvs hm h
      exact ⟨qs, patches_cons.mpr ⟨_, X', hh', .inl ⟨rfl, hq⟩⟩, r⟩
    · obtain ⟨b', d, hf, ht'⟩ := target_inject hm hvs ht (Mem.perm_implies _ _ _ _ _ _
        (Mem.storebytes_range_perm _ _ _ _ _ hs q ⟨Int.le_refl _, by omega⟩) (.perm_any_N _))
      obtain ⟨m₁', hs', hi⟩ := Mem.storebytes_mapped_inject hm hs hf hy
      obtain ⟨qs', hq, r⟩ := patches_inject hvs hi h
      exact ⟨_, patches_cons.mpr ⟨ys', X', hh', .inr ⟨by rw [forall2_length hy]; exact pos, b', _, m₁', qs', ht', hs', hq, rfl⟩⟩,
        .cons ⟨d, hf, rfl, hy⟩ r⟩

/-- The complete call in an injected memory. -/
theorem Open.change_inject (hm : Mem.inject j m m') (hvs : ListForall2 (Val.inject j) vs us)
    (h : Open.change W name sg vs m = some (v, ps, t)) : ∃ w qs, Open.change W name sg us m' = some (w, qs, t) ∧
      Val.inject j v w ∧
      ListForall2 (fun x y => ∃ d, j x.1 = some (y.1, d) ∧ y.2.1 = x.2.1 + d ∧ ListForall2 (memval_inject j) x.2.2 y.2.2) ps qs := by
  obtain ⟨as, e, X, has, hr, hv, hp, rfl⟩ := Open.change_iff.mp h
  obtain ⟨X', hr', _⟩ := Reader.run_inject hm hvs _ hr
  obtain ⟨w, hw, hi⟩ := Result.get_inject hvs hv
  obtain ⟨qs, hq, r⟩ := patches_inject hvs hm hp
  exact ⟨w, qs, Open.change_iff.mpr ⟨as, e, X', args_inject has hvs, hr', hw, hq, rfl⟩, hi, r⟩

end LCC.AsmexpandProof
