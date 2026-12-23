/-
  The declaration list of a unit of int functions and prototypes, and the
  first passes of C2C over it. Clean-up may drop prototypes. It keeps
  every function definition and their order.
-/
import LCC.Cfrontend.C2CCallRun
import LCC.Cfrontend.C2CLocalProgram

namespace LCC.Cfrontend.C2CProof.Calls
open Cparser Ctypes Csyntax Direct
open Cparser.CSemantics.Calls hiding intTy

/-- Prototypes and functions defined before use. A prototype may not
    reuse the name of a function in S. -/
def unitCheck (S : Sigs) : C.program → Bool
  | [] => true
  | ⟨.Gfundef f, _⟩ :: gs =>
      let S' := (f.fd_name, f.fd_params.length) :: S
      fresh S f.fd_name && functionOk S' f && unitCheck S' gs
  | ⟨.Gdecl d, loc⟩ :: gs => prototype ⟨.Gdecl d, loc⟩ && fresh S d.id && unitCheck S gs
  | g :: gs => prototype g && unitCheck S gs

/-- The cases of a checked declaration. -/
theorem unit_cons {S : Sigs} {g : C.globdecl} {gs : C.program} (h : unitCheck S (g :: gs)) :
    (∃ f loc, g = ⟨.Gfundef f, loc⟩ ∧ fresh S f.fd_name ∧
      functionOk ((f.fd_name, f.fd_params.length) :: S) f ∧
      unitCheck ((f.fd_name, f.fd_params.length) :: S) gs) ∨
    (∃ id ty loc, g = ⟨.Gtypedef id ty, loc⟩ ∧ unitCheck S gs) ∨
    ∃ name ret args va attr loc,
      g = ⟨.Gdecl (.mk .Storage_extern name (.TFun ret (some args) va attr) none), loc⟩ ∧
      simpleType ret ∧ args.all (fun x => simpleType x.2) ∧ fresh S name ∧ unitCheck S gs := by
  obtain ⟨g, loc⟩ := g
  cases g
  case Gfundef f =>
    simp only [unitCheck, Bool.and_eq_true] at h
    exact .inl ⟨f, loc, rfl, h.1.1, h.1.2, h.2⟩
  case Gdecl d =>
    simp only [unitCheck, Bool.and_eq_true] at h
    rcases prototype_cases h.1.1 with ⟨_, _, _, he⟩ | ⟨name, ret, args, va, attr, loc, he, hr, ha⟩
    · cases he
    · cases he
      exact .inr (.inr ⟨_, _, _, _, _, _, rfl, hr, ha, h.1.2, h.2⟩)
  all_goals
    simp only [unitCheck, Bool.and_eq_true] at h
    rcases prototype_cases h.1 with ⟨_, _, _, he⟩ | ⟨_, _, _, _, _, _, he, _⟩ <;> cases he
  exact .inr (.inl ⟨_, _, _, rfl, h.2⟩)

theorem unit_prototypes {xs p : C.program} (h : xs.all prototype) (hp : unitCheck [] p) :
    unitCheck [] (xs ++ p) := by
  induction xs with
  | nil => exact hp
  | cons x xs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    rcases prototype_cases h.1 with ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl, _⟩ <;>
      simp only [List.cons_append, unitCheck, Bool.and_eq_true] <;>
      simp [h.1, ih h.2, fresh]

/-! ## Clean-up -/

/-- q is p without some of its prototypes. -/
inductive Cleaned : C.program → C.program → Prop where
  | nil : Cleaned [] []
  | keep (g) {p q} : Cleaned p q → Cleaned (g :: p) (g :: q)
  | drop {g p q} : prototype g → Cleaned p q → Cleaned (g :: p) q

theorem Cleaned.append {p q xs ys : C.program} (h : Cleaned xs ys) (h' : Cleaned p q) :
    Cleaned (xs ++ p) (ys ++ q) := by
  induction h with
  | nil => exact h'
  | keep g _ ih => exact .keep g ih
  | drop hg _ ih => exact .drop hg ih

theorem Cleaned.functions {p q : C.program} (h : Cleaned p q) : functions q = functions p := by
  induction h with
  | nil => rfl
  | keep g _ ih =>
    obtain ⟨g, loc⟩ := g
    cases g <;> simp [CSemantics.Calls.functions, ih]
  | drop hg _ ih =>
    rcases prototype_cases hg with ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl, _⟩ <;>
      simp [CSemantics.Calls.functions, ih]

theorem Cleaned.check {p q : C.program} (h : Cleaned p q) {S : Sigs} (hp : unitCheck S p) :
    unitCheck S q := by
  induction h generalizing S with
  | nil => exact hp
  | keep g _ ih =>
    rcases unit_cons hp with ⟨f, loc, rfl, h₁, h₂, h₃⟩ | ⟨_, _, _, rfl, h₁⟩ |
      ⟨_, _, _, _, _, _, rfl, _, _, _, h₁⟩
    · simp only [unitCheck, Bool.and_eq_true]
      exact ⟨⟨h₁, h₂⟩, ih h₃⟩
    · simp only [unitCheck, Bool.and_eq_true] at hp ⊢
      exact ⟨hp.1, ih h₁⟩
    · simp only [unitCheck, Bool.and_eq_true] at hp ⊢
      exact ⟨hp.1, ih h₁⟩
  | drop hg _ ih =>
    rcases unit_cons hp with ⟨f, loc, rfl, _⟩ | ⟨_, _, _, rfl, h₁⟩ |
      ⟨_, _, _, _, _, _, rfl, _, _, _, h₁⟩
    · contradiction
    · exact ih h₁
    · exact ih h₁

theorem functions_prototypes {xs : C.program} (h : xs.all prototype) (p : C.program) :
    functions (xs ++ p) = functions p := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    rcases prototype_cases h.1 with ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl, _⟩ <;>
      simp [functions, ih h.2]

/-- The functions of a checked unit have their own stamps, distinct from
    each other and from those in S. -/
theorem unit_functions {S : Sigs} {p : C.program} (h : unitCheck S p) :
    (∀ s f, (s, f) ∈ functions p → s = f.fd_name.stamp ∧ fresh S f.fd_name) ∧
      ((functions p).map fun x => x.2.fd_name).Nodup ∧ ((functions p).map Prod.fst).Nodup := by
  induction p generalizing S with
  | nil => exact ⟨nofun, .nil, .nil⟩
  | cons g gs ih =>
    rcases unit_cons h with ⟨f, loc, rfl, hf, _, h⟩ | ⟨_, _, _, rfl, h⟩ |
      ⟨_, _, _, _, _, _, rfl, _, _, _, h⟩
    · obtain ⟨h₁, h₂, h₃⟩ := ih h
      have tail : ∀ s f', (s, f') ∈ functions gs → s = f'.fd_name.stamp ∧
          fresh S f'.fd_name ∧ f.fd_name.name ≠ f'.fd_name.name ∧
          f.fd_name.stamp ≠ f'.fd_name.stamp := by
        intro s f' hm
        obtain ⟨hs, hf'⟩ := h₁ s f' hm
        simp only [fresh, List.all_cons, Bool.and_eq_true, bne_iff_ne] at hf'
        exact ⟨hs, by simpa only [fresh] using hf'.2, hf'.1⟩
      simp only [functions, List.map_cons, List.nodup_cons, List.mem_cons]
      refine ⟨?_, ⟨?_, h₂⟩, ⟨?_, h₃⟩⟩
      · rintro s f' (he | hm)
        · cases he; exact ⟨rfl, hf⟩
        · exact ⟨(tail s f' hm).1, (tail s f' hm).2.1⟩
      · intro hm
        obtain ⟨⟨s, f'⟩, hm, he⟩ := List.mem_map.mp hm
        exact (tail s f' hm).2.2.1 (congrArg C.ident.name he.symm)
      · intro hm
        obtain ⟨⟨s, f'⟩, hm, he⟩ := List.mem_map.mp hm
        exact (tail s f' hm).2.2.2 (he.symm.trans (tail s f' hm).1)
    · exact ih h
    · exact ih h

theorem lookup_of_mem {α β : Type} [BEq α] [LawfulBEq α] {k : α} {v : β} {l : List (α × β)}
    (hn : (l.map Prod.fst).Nodup) (h : (k, v) ∈ l) : l.lookup k = some v := by
  induction l with
  | nil => contradiction
  | cons p l ih =>
    obtain ⟨k', v'⟩ := p
    simp only [List.map_cons, List.nodup_cons] at hn
    rw [List.lookup_cons]
    rcases List.mem_cons.mp h with he | hm
    · cases he
      simp
    · have : k ≠ k' := by
        rintro rfl
        exact hn.1 (List.mem_map.mpr ⟨_, hm, rfl⟩)
      rw [beq_eq_false_iff_ne.mpr this]
      exact ih hn.2 hm

private abbrev Scan := C2C.IdentSet × C2C.IdentSet × C2C.IdentSet
private abbrev Collect := C2C.IdentSet × C.program
private abbrev Loop (α : Type) := C.globdecl → α → C2C.C2CM (ForInStep α)

private def atLoc (st : C2C.State) (l : C.location) : C2C.State := { st with currentLocation := l }

private theorem scan_unit (f : Loop Scan) (d : Diagnostics.DiagState)
    (one : ∀ x s st, prototype x → ∃ ex', f x s st d =
      .ok ((.yield (s.1, s.2.1, ex'), atLoc st x.gloc), d))
    (fn : ∀ fd loc s st, s.1.contains fd.fd_name = false →
      f ⟨.Gfundef fd, loc⟩ s st d =
        .ok ((.yield (s.1.insert fd.fd_name, s.2.1, s.2.2), atLoc st loc), d))
    (xs : C.program) (S : Sigs) (hx : unitCheck S xs) (s : Scan) (st : C2C.State)
    (hs : ∀ id, s.1.contains id = true → ∃ n, (id, n) ∈ S) :
    ∃ s' l, forIn xs s f st d = .ok ((s', atLoc st l), d) := by
  induction xs generalizing S s st with
  | nil => exact ⟨s, st.currentLocation, rfl⟩
  | cons x xs ih =>
    have proto : prototype x → unitCheck S xs →
        ∃ s' l, forIn (x :: xs) s f st d = .ok ((s', atLoc st l), d) := by
      intro hp hx
      obtain ⟨ex', he⟩ := one x s st hp
      obtain ⟨s', l, ht⟩ := ih S hx (s.1, s.2.1, ex') (atLoc st x.gloc) hs
      refine ⟨s', l, ?_⟩
      simp only [List.forIn_cons, bind, StateT.bind, Except.bind, he]
      exact ht
    rcases unit_cons hx with ⟨fd, loc, rfl, hf, _, hx⟩ | ⟨_, _, _, rfl, hx⟩ |
      ⟨_, _, _, _, _, _, rfl, hr, ha, _, hx⟩
    · have hn : s.1.contains fd.fd_name = false := by
        cases hc : s.1.contains fd.fd_name
        · rfl
        · obtain ⟨n, hm⟩ := hs _ hc
          have := List.all_eq_true.mp hf _ hm
          simp at this
      obtain ⟨s', l, ht⟩ := ih _ hx (s.1.insert fd.fd_name, s.2.1, s.2.2) (atLoc st loc) (by
        intro id hid
        rw [Std.HashSet.contains_insert, Bool.or_eq_true] at hid
        rcases hid with hid | hid
        · rw [← eq_of_beq hid]; exact ⟨_, .head _⟩
        · obtain ⟨n, hm⟩ := hs id hid
          exact ⟨n, .tail _ hm⟩)
      refine ⟨s', l, ?_⟩
      simp only [List.forIn_cons, bind, StateT.bind, Except.bind, fn fd loc s st hn]
      exact ht
    · exact proto rfl hx
    · exact proto (by simp [prototype, hr, ha]) hx

private theorem collect_unit (f : Loop Collect) (d : Diagnostics.DiagState)
    (one : ∀ x ds p st, prototype x → ∃ ds' p', f x (ds, p) st d =
      .ok ((.yield (ds', p'), atLoc st x.gloc), d) ∧ (p' = p ∨ p' = x :: p))
    (fn : ∀ fd loc ds p st, ∃ ds', f ⟨.Gfundef fd, loc⟩ (ds, p) st d =
      .ok ((.yield (ds', ⟨.Gfundef fd, loc⟩ :: p), atLoc st loc), d))
    (xs : C.program) (hx : ∀ x ∈ xs, prototype x ∨ ∃ fd loc, x = ⟨.Gfundef fd, loc⟩)
    (zs p : C.program) (hc : Cleaned zs p) (ds : C2C.IdentSet) (st : C2C.State) :
    ∃ ds' p' l, forIn xs (ds, p) f st d = .ok (((ds', p'), atLoc st l), d) ∧
      Cleaned (xs.reverse ++ zs) p' := by
  induction xs generalizing zs p ds st with
  | nil => exact ⟨ds, p, st.currentLocation, rfl, hc⟩
  | cons x xs ih =>
    have step : ∃ ds' p' l, f x (ds, p) st d = .ok ((.yield (ds', p'), atLoc st l), d) ∧
        Cleaned (x :: zs) p' := by
      rcases hx x (.head _) with hp | ⟨fd, loc, rfl⟩
      · obtain ⟨ds', p', he, hq⟩ := one x ds p st hp
        refine ⟨ds', p', _, he, ?_⟩
        rcases hq with rfl | rfl
        · exact .drop hp hc
        · exact .keep x hc
      · obtain ⟨ds', he⟩ := fn fd loc ds p st
        exact ⟨ds', _, _, he, .keep _ hc⟩
    obtain ⟨ds', p', l, he, hc'⟩ := step
    obtain ⟨ds'', p'', l', ht, hr⟩ := ih (fun y hy => hx y (.tail _ hy)) (x :: zs) p' hc' ds'
      (atLoc st l)
    refine ⟨ds'', p'', l', ?_, by simpa using hr⟩
    simp only [List.forIn_cons, bind, StateT.bind, Except.bind, he]
    exact ht

theorem unit_items {S : Sigs} {p : C.program} (h : unitCheck S p) :
    ∀ x ∈ p, prototype x ∨ ∃ fd loc, x = ⟨.Gfundef fd, loc⟩ := by
  induction p generalizing S with
  | nil => nofun
  | cons g gs ih =>
    intro x hx
    rcases unit_cons h with ⟨f, loc, rfl, _, _, h⟩ | ⟨_, _, _, rfl, h⟩ |
      ⟨_, _, _, _, _, _, rfl, hr, ha, _, h⟩
    all_goals
      rcases List.mem_cons.mp hx with rfl | hx
      rotate_left
      · exact ih h x hx
    · exact .inr ⟨_, _, rfl⟩
    · exact .inl rfl
    · exact .inl (by simp [prototype, hr, ha])

private theorem cleanup_loops (p : C.program) (h : unitCheck [] p) (st : C2C.State)
    (d : Diagnostics.DiagState) (f : Loop Scan) (k : Scan → Loop Collect)
    (one : ∀ x s st, prototype x → ∃ ex', f x s st d =
      .ok ((.yield (s.1, s.2.1, ex'), atLoc st x.gloc), d))
    (fn : ∀ fd loc s st, s.1.contains fd.fd_name = false →
      f ⟨.Gfundef fd, loc⟩ s st d =
        .ok ((.yield (s.1.insert fd.fd_name, s.2.1, s.2.2), atLoc st loc), d))
    (one' : ∀ s x ds p st, prototype x → ∃ ds' p', k s x (ds, p) st d =
      .ok ((.yield (ds', p'), atLoc st x.gloc), d) ∧ (p' = p ∨ p' = x :: p))
    (fn' : ∀ s fd loc ds p st, ∃ ds', k s ⟨.Gfundef fd, loc⟩ (ds, p) st d =
      .ok ((.yield (ds', ⟨.Gfundef fd, loc⟩ :: p), atLoc st loc), d)) :
    ∃ q l, ((do
      let s ← forIn p ({}, {}, {}) f
      let a ← forIn p.reverse ({}, []) (k s)
      return a.2) : C2C.C2CM _) st d = .ok ((q, atLoc st l), d) ∧ Cleaned p q := by
  obtain ⟨s, l, hs⟩ := scan_unit f d one fn p [] h ({}, {}, {}) st (by simp)
  obtain ⟨ds, q, l', hc, hq⟩ := collect_unit (k s) d (one' s) (fn' s) p.reverse
    (fun x hx => unit_items h x (List.mem_reverse.mp hx)) [] [] .nil {} (atLoc st l)
  refine ⟨q, l', ?_, by simpa using hq⟩
  simp only [bind, StateT.bind, Except.bind, hs, hc]
  rfl

theorem cleanup_unit {p : C.program} (h : unitCheck [] p) (st : C2C.State)
    (d : Diagnostics.DiagState) :
    ∃ q l, C2C.cleanupGlobals p st d = .ok ((q, { st with currentLocation := l }), d) ∧
      Cleaned p q := by
  unfold C2C.cleanupGlobals
  refine cleanup_loops p h st d _ _ ?_ ?_ ?_ ?_
  · intro x s st hx
    rcases prototype_cases hx with ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl, _⟩ <;>
      exact ⟨_, rfl⟩
  · intro fd loc s st hs
    simp only [hs, Bool.false_eq_true, ↓reduceIte]
    rfl
  · intro s x ds p st hx
    rcases prototype_cases hx with ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl, _⟩
    · exact ⟨_, _, rfl, .inr rfl⟩
    · have he : (C.storage.Storage_extern == .Storage_extern) = true := rfl
      simp only [C.decl.sto, he, ↓reduceIte]
      split
      · exact ⟨_, _, rfl, .inl rfl⟩
      · exact ⟨_, _, rfl, .inr rfl⟩
  · intro s fd loc ds p st
    exact ⟨_, rfl⟩

/-- The unit declares no struct or union. -/
theorem composite_unit (env : Env.t) {S : Sigs} {p : C.program} (h : unitCheck S p)
    (st : C2C.State) (d : Diagnostics.DiagState) :
    ∃ l, C2C.convertCompositedefs env [] p st d =
      .ok (([], { st with currentLocation := l }), d) := by
  induction p generalizing S st with
  | nil => exact ⟨st.currentLocation, rfl⟩
  | cons g gs ih =>
    rcases unit_cons h with ⟨f, loc, rfl, _, _, h⟩ | ⟨_, _, loc, rfl, h⟩ |
      ⟨_, _, _, _, _, loc, rfl, _, _, _, h⟩ <;>
      exact ih h { st with currentLocation := loc }

end LCC.Cfrontend.C2CProof.Calls
