/-
  The declaration list of a unit, and the first passes of C2C over it.
  Clean-up drops the prototype of every function that the unit defines, so
  what remains for the name of a function is its definition.
-/
import LCC.Cfrontend.C2CScalarFundef
import LCC.Cfrontend.C2CLocalProgram

namespace LCC.Cfrontend.C2CProof.Scalars
open Cparser Ctypes Csyntax Direct
open Cparser.CSemantics.Scalars hiding Args prototype
open Cparser.CSemantics.Calls (functions)

/-- Functions, prototypes over simple types, and typedefs. -/
def item : C.globdecl → Bool
  | ⟨.Gfundef _, _⟩ | ⟨.Gtypedef .., _⟩ => true
  | ⟨.Gdecl (.mk sto _ (.TFun ret (some args) _ _) none), _⟩ =>
      (sto == .Storage_default || sto == .Storage_extern) && simpleType ret &&
        args.all fun x => simpleType x.2
  | _ => false

theorem item_cases {x : C.globdecl} (h : item x) :
    (∃ f loc, x = ⟨.Gfundef f, loc⟩) ∨ (∃ id ty loc, x = ⟨.Gtypedef id ty, loc⟩) ∨
      ∃ sto id ret args va attr loc,
        x = ⟨.Gdecl (.mk sto id (.TFun ret (some args) va attr) none), loc⟩ ∧
        (sto = .Storage_default ∨ sto = .Storage_extern) ∧ simpleType ret ∧
          args.all (fun x => simpleType x.2) := by
  unfold item at h
  split at h
  · exact .inl ⟨_, _, rfl⟩
  · exact .inr (.inl ⟨_, _, _, rfl⟩)
  · rename_i sto id ret args va attr loc
    simp only [Bool.and_eq_true, Bool.or_eq_true] at h
    refine .inr (.inr ⟨_, _, _, _, _, _, _, rfl, ?_, h.1.2, h.2⟩)
    rcases h.1.1 with h | h <;> cases sto <;> simp_all
  · contradiction

theorem prototype_item {x : C.globdecl} (h : prototype x) : item x := by
  rcases prototype_cases h with ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl, hr, ha⟩
  · rfl
  · simp [item, hr, ha]

/-! ## Names of the functions -/

def names : C.program → List String
  | [] => []
  | ⟨.Gfundef f, _⟩ :: gs => f.fd_name.name :: names gs
  | _ :: gs => names gs

theorem names_append (p q : C.program) : names (p ++ q) = names p ++ names q := by
  induction p with
  | nil => rfl
  | cons g gs ih =>
    obtain ⟨g, l⟩ := g
    cases g <;> simp [names, ih]

theorem mem_names {p : C.program} {f : C.fundef} {l : C.location} (h : ⟨.Gfundef f, l⟩ ∈ p) :
    f.fd_name.name ∈ names p := by
  obtain ⟨a, b, rfl⟩ := List.append_of_mem h
  rw [names_append]
  simp [names]

theorem sigs_names {p : C.program} {Γ : Sigs} (h : sigs p = some Γ) :
    names p = Γ.map (·.1.name) := by
  induction p generalizing Γ with
  | nil => cases h; rfl
  | cons g gs ih =>
    rcases g with ⟨d, l⟩
    cases d with
    | Gfundef f =>
      obtain ⟨s, hs, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨Γ', hg, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      simp [names, ih hg]
    | _ => exact ih h

theorem names_prototypes {p : C.program} (h : p.all prototype) : names p = [] := by
  induction p with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    rcases prototype_cases h.1 with ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl, _⟩ <;>
      exact ih h.2

/-! ## Clean-up -/

/-- q is p without some of its declarations. Those that remain are not in
    the set S. -/
inductive Kept (S : C.ident → Prop) : C.program → C.program → Prop where
  | nil : Kept S [] []
  | keep (g) {p q} : (∀ d l, g = ⟨.Gdecl d, l⟩ → ¬ S d.id) → Kept S p q → Kept S (g :: p) (g :: q)
  | drop {d l p q} : Kept S p q → Kept S (⟨.Gdecl d, l⟩ :: p) q

variable {S : C.ident → Prop} {p q : C.program}

theorem Kept.append {xs ys : C.program} (h : Kept S xs ys) (h' : Kept S p q) :
    Kept S (xs ++ p) (ys ++ q) := by
  induction h with
  | nil => exact h'
  | keep g hg _ ih => exact .keep g hg ih
  | drop _ ih => exact .drop ih

theorem Kept.split {a b : C.program} (h : Kept S (a ++ b) q) :
    ∃ x y, q = x ++ y ∧ Kept S a x ∧ Kept S b y := by
  induction a generalizing q with
  | nil => exact ⟨[], q, rfl, .nil, h⟩
  | cons g a ih =>
    cases h with
    | keep _ hg h =>
      obtain ⟨x, y, rfl, hx, hy⟩ := ih h
      exact ⟨g :: x, y, rfl, .keep g hg hx, hy⟩
    | drop h =>
      obtain ⟨x, y, rfl, hx, hy⟩ := ih h
      exact ⟨x, y, rfl, .drop hx, hy⟩

theorem Kept.mem (h : Kept S p q) : ∀ x ∈ q, x ∈ p ∧ ∀ d l, x = ⟨.Gdecl d, l⟩ → ¬ S d.id := by
  induction h with
  | nil => nofun
  | keep g hg _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨.head _, hg⟩
    · exact ⟨.tail _ (ih x hx).1, (ih x hx).2⟩
  | drop _ ih => exact fun x hx => ⟨.tail _ (ih x hx).1, (ih x hx).2⟩

theorem Kept.function (h : Kept S p q) {f : C.fundef} {l : C.location}
    (hf : ⟨.Gfundef f, l⟩ ∈ p) : ⟨.Gfundef f, l⟩ ∈ q := by
  induction h with
  | nil => exact hf
  | keep g _ _ ih =>
    rcases List.mem_cons.mp hf with rfl | hf
    · exact .head _
    · exact .tail _ (ih hf)
  | drop _ ih =>
    rcases List.mem_cons.mp hf with hf | hf
    · cases hf
    · exact ih hf

theorem Kept.names (h : Kept S p q) : names q = names p := by
  induction h with
  | nil => rfl
  | keep g _ _ ih => obtain ⟨g, l⟩ := g; cases g <;> simp [Scalars.names, ih]
  | drop _ ih => exact ih

private abbrev Scan := C2C.IdentSet × C2C.IdentSet × C2C.IdentSet
private abbrev Collect := C2C.IdentSet × C.program
private abbrev Loop (α : Type) := C.globdecl → α → C2C.C2CM (ForInStep α)

private def atLoc (st : C2C.State) (l : C.location) : C2C.State := { st with currentLocation := l }

private theorem scan_unit (f : Loop Scan) (d : Diagnostics.DiagState)
    (one : ∀ x s st, item x → (∀ fd l, x ≠ ⟨.Gfundef fd, l⟩) → ∃ w e, f x s st d =
      .ok ((.yield (s.1, w, e), atLoc st x.gloc), d))
    (fn : ∀ fd loc s st, s.1.contains fd.fd_name = false →
      f ⟨.Gfundef fd, loc⟩ s st d =
        .ok ((.yield (s.1.insert fd.fd_name, s.2.1, s.2.2), atLoc st loc), d))
    (xs : C.program) (hx : ∀ x ∈ xs, item x) (hn : (names xs).Nodup) (s : Scan) (st : C2C.State)
    (hs : ∀ id, s.1.contains id = true → id.name ∉ names xs) :
    ∃ s' l, forIn xs s f st d = .ok ((s', atLoc st l), d) ∧
      (∀ id, s.1.contains id = true → s'.1.contains id = true) ∧
      ∀ fd l, ⟨.Gfundef fd, l⟩ ∈ xs → s'.1.contains fd.fd_name = true := by
  induction xs generalizing s st with
  | nil => exact ⟨s, st.currentLocation, rfl, fun _ h => h, nofun⟩
  | cons x xs ih =>
    by_cases hf : ∃ fd l, x = ⟨.Gfundef fd, l⟩
    · obtain ⟨fd, loc, rfl⟩ := hf
      simp only [names, List.nodup_cons] at hn
      have hc : s.1.contains fd.fd_name = false := by
        cases hc : s.1.contains fd.fd_name
        · rfl
        · exact absurd (.head _) (hs _ hc)
      obtain ⟨s', l, ht, hk, hm⟩ := ih (fun y hy => hx y (.tail _ hy)) hn.2
        (s.1.insert fd.fd_name, s.2.1, s.2.2) (atLoc st loc) (by
          intro id hid
          rw [Std.HashSet.contains_insert, Bool.or_eq_true] at hid
          rcases hid with hid | hid
          · rw [← eq_of_beq hid]; exact hn.1
          · exact fun h => hs id hid (.tail _ h))
      refine ⟨s', l, ?_, ?_, ?_⟩
      · simp only [List.forIn_cons, bind, StateT.bind, Except.bind, fn fd loc s st hc]
        exact ht
      · exact fun id h => hk id (by rw [Std.HashSet.contains_insert, h, Bool.or_true])
      · intro fd' l' hm'
        rcases List.mem_cons.mp hm' with h | h
        · cases h
          exact hk _ (by rw [Std.HashSet.contains_insert, beq_self_eq_true, Bool.true_or])
        · exact hm fd' l' h
    · have hf : ∀ fd l, x ≠ ⟨.Gfundef fd, l⟩ := fun fd l h => hf ⟨fd, l, h⟩
      have hnames : names (x :: xs) = names xs := by
        obtain ⟨x, l⟩ := x
        cases x <;> first | rfl | exact absurd rfl (hf _ _)
      rw [hnames] at hn hs
      obtain ⟨w, e, he⟩ := one x s st (hx x (.head _)) hf
      obtain ⟨s', l, ht, hk, hm⟩ := ih (fun y hy => hx y (.tail _ hy)) hn (s.1, w, e)
        (atLoc st x.gloc) hs
      refine ⟨s', l, ?_, hk, ?_⟩
      · simp only [List.forIn_cons, bind, StateT.bind, Except.bind, he]
        exact ht
      · intro fd' l' hm'
        rcases List.mem_cons.mp hm' with h | h
        · exact absurd h.symm (hf _ _)
        · exact hm fd' l' h

private theorem collect_unit (f : Loop Collect) (d : Diagnostics.DiagState)
    (one : ∀ x ds p st, item x → (∀ fd l, x ≠ ⟨.Gfundef fd, l⟩) → ∃ ds' p', f x (ds, p) st d =
      .ok ((.yield (ds', p'), atLoc st x.gloc), d) ∧
        (p' = x :: p ∧ (∀ d l, x = ⟨.Gdecl d, l⟩ → ¬ S d.id) ∨
          p' = p ∧ ∃ d l, x = ⟨.Gdecl d, l⟩))
    (fn : ∀ fd loc ds p st, ∃ ds', f ⟨.Gfundef fd, loc⟩ (ds, p) st d =
      .ok ((.yield (ds', ⟨.Gfundef fd, loc⟩ :: p), atLoc st loc), d))
    (xs : C.program) (hx : ∀ x ∈ xs, item x)
    (zs p : C.program) (hc : Kept S zs p) (ds : C2C.IdentSet) (st : C2C.State) :
    ∃ ds' p' l, forIn xs (ds, p) f st d = .ok (((ds', p'), atLoc st l), d) ∧
      Kept S (xs.reverse ++ zs) p' := by
  induction xs generalizing zs p ds st with
  | nil => exact ⟨ds, p, st.currentLocation, rfl, hc⟩
  | cons x xs ih =>
    have step : ∃ ds' p' l, f x (ds, p) st d = .ok ((.yield (ds', p'), atLoc st l), d) ∧
        Kept S (x :: zs) p' := by
      by_cases hf : ∃ fd l, x = ⟨.Gfundef fd, l⟩
      · obtain ⟨fd, loc, rfl⟩ := hf
        obtain ⟨ds', he⟩ := fn fd loc ds p st
        exact ⟨ds', _, _, he, .keep _ (by nofun) hc⟩
      · obtain ⟨ds', p', he, hq⟩ := one x ds p st (hx x (.head _)) fun fd l h => hf ⟨fd, l, h⟩
        refine ⟨ds', p', _, he, ?_⟩
        rcases hq with ⟨rfl, hq⟩ | ⟨rfl, _, _, rfl⟩
        · exact .keep x hq hc
        · exact .drop hc
    obtain ⟨ds', p', l, he, hc'⟩ := step
    obtain ⟨ds'', p'', l', ht, hr⟩ := ih (fun y hy => hx y (.tail _ hy)) (x :: zs) p' hc' ds'
      (atLoc st l)
    refine ⟨ds'', p'', l', ?_, by simpa using hr⟩
    simp only [List.forIn_cons, bind, StateT.bind, Except.bind, he]
    exact ht

/-- The unit defines a function with this identifier. -/
def Defined (p : C.program) (id : C.ident) : Prop := ∃ f l, ⟨.Gfundef f, l⟩ ∈ p ∧ f.fd_name = id

private theorem cleanup_loops (p : C.program) (h : ∀ x ∈ p, item x) (hn : (names p).Nodup)
    (st : C2C.State) (d : Diagnostics.DiagState) (f : Loop Scan) (k : Scan → Loop Collect)
    (one : ∀ x s st, item x → (∀ fd l, x ≠ ⟨.Gfundef fd, l⟩) → ∃ w e, f x s st d =
      .ok ((.yield (s.1, w, e), atLoc st x.gloc), d))
    (fn : ∀ fd loc s st, s.1.contains fd.fd_name = false →
      f ⟨.Gfundef fd, loc⟩ s st d =
        .ok ((.yield (s.1.insert fd.fd_name, s.2.1, s.2.2), atLoc st loc), d))
    (one' : ∀ s x ds p st, item x → (∀ fd l, x ≠ ⟨.Gfundef fd, l⟩) →
      ∃ ds' p', k s x (ds, p) st d =
        .ok ((.yield (ds', p'), atLoc st x.gloc), d) ∧
          (p' = x :: p ∧ (∀ d l, x = ⟨.Gdecl d, l⟩ → s.1.contains d.id = false) ∨
            p' = p ∧ ∃ d l, x = ⟨.Gdecl d, l⟩))
    (fn' : ∀ s fd loc ds p st, ∃ ds', k s ⟨.Gfundef fd, loc⟩ (ds, p) st d =
      .ok ((.yield (ds', ⟨.Gfundef fd, loc⟩ :: p), atLoc st loc), d)) :
    ∃ q l, ((do
      let s ← forIn p ({}, {}, {}) f
      let a ← forIn p.reverse ({}, []) (k s)
      return a.2) : C2C.C2CM _) st d = .ok ((q, atLoc st l), d) ∧ Kept (Defined p) p q := by
  obtain ⟨s, l, hs, _, hm⟩ := scan_unit f d one fn p h hn ({}, {}, {}) st (by simp)
  obtain ⟨ds, q, l', hc, hq⟩ := collect_unit (S := Defined p) (k s) d (by
      intro x ds p' st hx hf
      obtain ⟨ds', q, he, hq⟩ := one' s x ds p' st hx hf
      refine ⟨ds', q, he, hq.imp (fun hq => ⟨hq.1, ?_⟩) id⟩
      rintro d l rfl ⟨f, l', hf, hid⟩
      have := hm f l' hf
      rw [hid, hq.2 d l rfl] at this
      contradiction) (fn' s) p.reverse
    (fun x hx => h x (List.mem_reverse.mp hx)) [] [] .nil {} (atLoc st l)
  refine ⟨q, l', ?_, by simpa using hq⟩
  simp only [bind, StateT.bind, Except.bind, hs, hc]
  rfl

theorem cleanup_unit (h : ∀ x ∈ p, item x) (hn : (names p).Nodup) (st : C2C.State)
    (d : Diagnostics.DiagState) :
    ∃ q l, C2C.cleanupGlobals p st d = .ok ((q, { st with currentLocation := l }), d) ∧
      Kept (Defined p) p q := by
  unfold C2C.cleanupGlobals
  refine cleanup_loops p h hn st d _ _ ?_ ?_ ?_ ?_
  · intro x s st hx hf
    rcases item_cases hx with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ |
      ⟨sto, _, _, _, _, _, _, rfl, rfl | rfl, _⟩
    · exact absurd rfl (hf _ _)
    all_goals exact ⟨_, _, rfl⟩
  · intro fd loc s st hs
    simp only [hs, Bool.false_eq_true, ↓reduceIte]
    rfl
  · intro s x ds p st hx hf
    rcases item_cases hx with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ |
      ⟨sto, _, _, _, _, _, _, rfl, rfl | rfl, _⟩
    · exact absurd rfl (hf _ _)
    · exact ⟨_, _, rfl, .inl ⟨rfl, nofun⟩⟩
    · have he : (C.storage.Storage_default == .Storage_extern) = false := rfl
      simp only [C.decl.sto, C.decl.init, C.decl.id, he, Bool.false_eq_true, Option.isNone_none,
        ↓reduceIte]
      split
      · exact ⟨_, _, rfl, .inr ⟨rfl, _, _, rfl⟩⟩
      · rename_i hc
        simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hc
        refine ⟨_, _, rfl, .inl ⟨rfl, ?_⟩⟩
        intro d l hd
        cases hd
        exact hc.2
    · have he : (C.storage.Storage_extern == .Storage_extern) = true := rfl
      simp only [C.decl.sto, C.decl.id, he, ↓reduceIte]
      split
      · exact ⟨_, _, rfl, .inr ⟨rfl, _, _, rfl⟩⟩
      · rename_i hc
        simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hc
        refine ⟨_, _, rfl, .inl ⟨rfl, ?_⟩⟩
        intro d l hd
        cases hd
        exact hc.2.1
  · intro s fd loc ds p st
    exact ⟨_, rfl⟩

/-- The unit declares no struct or union. -/
theorem composite_unit (env : Env.t) (h : ∀ x ∈ p, item x)
    (st : C2C.State) (d : Diagnostics.DiagState) :
    ∃ l, C2C.convertCompositedefs env [] p st d =
      .ok (([], { st with currentLocation := l }), d) := by
  induction p generalizing st with
  | nil => exact ⟨st.currentLocation, rfl⟩
  | cons g gs ih =>
    have ih := ih fun x hx => h x (.tail _ hx)
    rcases item_cases (h g (.head _)) with ⟨_, loc, rfl⟩ | ⟨_, _, loc, rfl⟩ |
      ⟨_, _, _, _, _, _, loc, rfl, _⟩ <;>
      exact ih { st with currentLocation := loc }

end LCC.Cfrontend.C2CProof.Scalars
