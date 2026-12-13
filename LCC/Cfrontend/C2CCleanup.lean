/-
  The two passes in cleanupGlobals must leave the defining main last.
  We allow arbitrary filtering and duplicate elimination in the prefix.
-/
import LCC.Cfrontend.C2CPrototype
import Std.Data.HashSet.Lemmas

namespace LCC.Cfrontend.C2CProof.Direct
open Cparser Ctypes Csyntax C2C

/-- State required before translating the sole function definition. -/
structure Ready (st : C2C.State) : Prop where
  name : st.flags.main_function_name = "main"
  strings : st.stringTable = {}
  wstrings : st.wstringTable = {}

/-- Destruct the executable test for a single declaration. -/
theorem prototype_cases {g : C.globdecl} (h : prototype g) :
    (∃ id ty loc, g = ⟨.Gtypedef id ty, loc⟩) ∨
    (∃ name ret args va attr loc,
      g = ⟨.Gdecl (.mk .Storage_extern name (.TFun ret (some args) va attr) none), loc⟩ ∧
      simpleType ret ∧ args.all (fun x => simpleType x.2)) := by
  unfold prototype at h
  split at h
  · exact .inl ⟨_, _, _, rfl⟩
  · exact .inr ⟨_, _, _, _, _, _, rfl, Bool.and_eq_true _ _ |>.mp h⟩
  · contradiction

private abbrev Scan := IdentSet × IdentSet × IdentSet
private abbrev Collect := IdentSet × C.program
private abbrev Loop (α : Type) := C.globdecl → α → C2CM (ForInStep α)

private theorem scan_inv (f : Loop Scan) (g : C.globdecl) (d : Diagnostics.DiagState)
    (one : ∀ x ex st, prototype x →
      ∃ ex', f x ({}, {}, ex) st d =
        .ok ((.yield ({}, {}, ex'), { st with currentLocation := x.gloc }), d))
    (last : ∀ ex st, ∃ s, f g ({}, {}, ex) st d =
      .ok ((.yield s, { st with currentLocation := g.gloc }), d))
    (xs : C.program) (hp : xs.all prototype) (ex : IdentSet) (st : C2C.State) :
    ∃ s, forIn (xs ++ [g]) ({}, {}, ex) f st d =
      .ok ((s, { st with currentLocation := g.gloc }), d) := by
  induction xs generalizing ex st with
  | nil =>
    obtain ⟨s, hs⟩ := last ex st
    refine ⟨s, ?_⟩
    simp only [List.nil_append, List.forIn_cons, bind, StateT.bind, Except.bind, hs]
    rfl
  | cons x xs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hp
    obtain ⟨ex', he⟩ := one x ex st hp.1
    obtain ⟨s, hs⟩ := ih hp.2 ex' { st with currentLocation := x.gloc }
    refine ⟨s, ?_⟩
    simp only [List.cons_append, List.forIn_cons, bind, StateT.bind, Except.bind, he]
    exact hs

private def Shape (g : C.globdecl) (p : C.program) : Prop :=
  ∃ ys, ys.all prototype ∧ p = ys ++ [g]

private theorem collect_inv (f : Loop Collect) (g : C.globdecl) (d : Diagnostics.DiagState)
    (one : ∀ x ds p st, prototype x → Shape g p →
      ∃ ds' p', f x (ds, p) st d =
        .ok ((.yield (ds', p'), { st with currentLocation := x.gloc }), d) ∧ Shape g p')
    (xs : C.program) (hp : xs.all prototype) (ds : IdentSet) (p : C.program)
    (hq : Shape g p) (st : C2C.State) (hr : Ready st) :
    ∃ ds' p' st', forIn xs (ds, p) f st d = .ok (((ds', p'), st'), d) ∧
      Shape g p' ∧ Ready st' ∧ st'.atoms = st.atoms := by
  induction xs generalizing ds p st with
  | nil => exact ⟨ds, p, st, rfl, hq, hr, rfl⟩
  | cons x xs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hp
    obtain ⟨ds', p', he, hs⟩ := one x ds p st hp.1 hq
    obtain ⟨ds'', p'', st', hi, tail⟩ := ih hp.2 ds' p' hs
      { st with currentLocation := x.gloc } ⟨hr.name, hr.strings, hr.wstrings⟩
    refine ⟨ds'', p'', st', ?_, tail⟩
    simp only [List.forIn_cons, bind, StateT.bind, Except.bind, he]
    exact hi

private theorem cleanup_inv (g : C.globdecl) (xs : C.program) (hp : xs.all prototype)
    (st : C2C.State) (hr : Ready st) (d : Diagnostics.DiagState)
    (f : Loop Scan) (k : Scan → Loop Collect)
    (one : ∀ x ex st, prototype x →
      ∃ ex', f x ({}, {}, ex) st d =
        .ok ((.yield ({}, {}, ex'), { st with currentLocation := x.gloc }), d))
    (last : ∀ ex st, ∃ s, f g ({}, {}, ex) st d =
      .ok ((.yield s, { st with currentLocation := g.gloc }), d))
    (start : ∀ s st, ∃ ds, k s g ({}, []) st d =
      .ok ((.yield (ds, [g]), { st with currentLocation := g.gloc }), d))
    (each : ∀ s x ds p st, prototype x → Shape g p →
      ∃ ds' p', k s x (ds, p) st d =
        .ok ((.yield (ds', p'), { st with currentLocation := x.gloc }), d) ∧ Shape g p') :
    ∃ ys st', ((do
      let s ← forIn (xs ++ [g]) ({}, {}, {}) f
      let a ← forIn (xs ++ [g]).reverse ({}, []) (k s)
      return a.2) : C2CM _) st d = .ok ((ys ++ [g], st'), d) ∧
      ys.all prototype ∧ Ready st' ∧ st'.atoms = st.atoms := by
  obtain ⟨s, hs⟩ := scan_inv f g d one last xs hp {} st
  let st₁ := { st with currentLocation := g.gloc }
  obtain ⟨ds, hd⟩ := start s st₁
  obtain ⟨ds', p, st', ht, ⟨ys, hy, rfl⟩, hr'⟩ := collect_inv (k s) g d (each s)
    xs.reverse (by simpa using hp) ds [g] ⟨[], rfl, rfl⟩ st₁
      ⟨hr.name, hr.strings, hr.wstrings⟩
  refine ⟨ys, st', ?_, hy, hr'⟩
  simp only [bind, StateT.bind, Except.bind, hs, List.reverse_append, List.reverse_singleton,
    List.singleton_append, List.forIn_cons, st₁, hd, ht]
  rfl

theorem cleanup_function (fd : C.fundef) (loc : C.location)
    (xs : C.program) (hp : xs.all prototype)
    (st : C2C.State) (hr : Ready st) (d : Diagnostics.DiagState) :
    ∃ ys st', cleanupGlobals (xs ++ [⟨.Gfundef fd, loc⟩]) st d =
        .ok ((ys ++ [⟨.Gfundef fd, loc⟩], st'), d) ∧ ys.all prototype ∧ Ready st' ∧ st'.atoms = st.atoms := by
  unfold cleanupGlobals
  refine cleanup_inv _ _ hp st hr d _ _ ?_ ?_ ?_ ?_
  · intro x ex st hx
    rcases prototype_cases hx with ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl, _⟩ <;>
      exact ⟨_, rfl⟩
  · intro ex st
    simp only [Std.HashSet.contains_empty, Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, rfl⟩
  · intro s st
    exact ⟨_, rfl⟩
  · intro s x ds p st hx hq
    have hc : Shape ⟨.Gfundef fd, loc⟩ (x :: p) := by
      obtain ⟨ys, hy, rfl⟩ := hq
      exact ⟨x :: ys, by simp [hx, hy], rfl⟩
    rcases prototype_cases hx with ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl, _⟩
    · exact ⟨_, _, rfl, hc⟩
    · have he : (C.storage.Storage_extern == .Storage_extern) = true := rfl
      simp only [C.decl.sto, he, ↓reduceIte]
      split
      · exact ⟨_, _, rfl, hq⟩
      · exact ⟨_, _, rfl, hc⟩

theorem cleanup_prototypes (stamp : Nat) (loc : C.location) (body : C.stmt)
    (xs : C.program) (hp : xs.all prototype)
    (st : C2C.State) (hr : Ready st) (d : Diagnostics.DiagState) :
    ∃ ys st', cleanupGlobals (xs ++ unit stamp loc body) st d =
        .ok ((ys ++ unit stamp loc body, st'), d) ∧ ys.all prototype ∧ Ready st' :=
  (cleanup_function (main stamp body) loc xs hp st hr d).imp fun _ h => h.imp fun _ hh =>
    ⟨hh.1, hh.2.1, hh.2.2.1⟩

end LCC.Cfrontend.C2CProof.Direct
