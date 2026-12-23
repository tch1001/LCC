/-
  Translation validation for units over all integer types. Accepting a
  pair of trees implies that every call and the whole program have the
  same observations in both, at each budget. Undefined operations, wrong
  arities, missing returns and exhaustion give no value on either side.
-/
import LCC.Cparser.ElabScalarStmtProof
import LCC.Cparser.ElabScalarMonotone

namespace LCC.Cparser.ElabProof.Scalars

variable {Δ : Globals} {f : Nat → Nat} {n : Nat} {φ : Call} {ψ : CSemantics.Scalars.Oracle}

/-! ## Entering a function -/

/-- Parameters are the first objects. The typed side binds the last one
    first, which makes no difference for distinct stamps. -/
theorem TypedParams.bind {Θ ps qs Ξ} (h : TypedParams Θ ps qs Ξ) (inj : Injective f n)
    (at_ : At f Θ.next (qs.map (·.1.stamp))) (room : Θ.next + ps.length ≤ n)
    (ρ : Store) (vs : List Val) :
    Both (fun a b => a.1 = Ξ.env ∧ ∀ j < n,
        (Θ.next ≤ j ∧ j < Θ.next + ps.length → a.2 j = b (f j)) ∧
        (¬ (Θ.next ≤ j ∧ j < Θ.next + ps.length) → a.2 j = ρ j ∧ b (f j) = none))
      (bindParams Θ.env ρ ps vs) (CSemantics.Scalars.bindParams qs vs) := by
  induction h generalizing ρ vs with
  | @nil Θ =>
      cases vs with
      | nil => exact .some ⟨rfl, fun j _ => ⟨fun h => by simp at h; omega, fun _ => ⟨rfl, rfl⟩⟩⟩
      | cons => exact .none
  | @cons Θ i k ps qs Ξ _ ih =>
      cases vs with
      | nil => exact .none
      | cons v vs =>
          rw [List.map_cons, At.head] at at_
          rw [List.length_cons] at room
          have rest := ih at_.2 (by simp only [Ctx.declare]; omega) (ρ.set Θ.next v) vs
          rw [bindParams, CSemantics.Scalars.bindParams]
          revert rest
          change Both _ _ _ → Both _ (bindParams (Θ.declare k i).env (ρ.set Θ.next v) ps vs) _
          generalize bindParams (Θ.declare k i).env _ _ _ = a
          generalize CSemantics.Scalars.bindParams _ _ = b
          intro rest
          cases rest with
          | none => exact Both.none
          | @some a b r =>
              obtain ⟨eq, r⟩ := r
              refine Both.some ⟨eq, fun j hj => ?_⟩
              obtain ⟨inside, outside⟩ := r j hj
              simp only [Ctx.declare, List.length_cons, CSemantics.Scalars.Store.set] at *
              by_cases here : j = Θ.next
              · subst here
                obtain ⟨mine, _⟩ := outside (by omega)
                refine ⟨fun _ => ?_, fun no => absurd ⟨Nat.le_refl _, by omega⟩ no⟩
                rw [mine, at_.1]
                simp [Store.set]
              · have other : f j ≠ i.stamp := fun same =>
                  here (inj j hj Θ.next (by omega) (same.trans at_.1.symm))
                rw [if_neg other]
                refine ⟨fun h => inside (by omega), fun h => ?_⟩
                obtain ⟨mine, theirs⟩ := outside (by omega)
                rw [mine, theirs]
                simp [Store.set, here]

theorem TypedParams.static {Θ ps qs Ξ} (h : TypedParams Θ ps qs Ξ) :
    ps.length = qs.length ∧ Ξ.next = Θ.next + ps.length := by
  induction h with
  | nil => simp
  | cons _ ih => simp only [Ctx.declare, List.length_cons] at *; omega

theorem TypedParams.good {Θ ps qs Ξ} (h : TypedParams Θ ps qs Ξ) (g : Good f n Θ)
    (at_ : At f Θ.next (qs.map (·.1.stamp))) (room : Θ.next + ps.length ≤ n) : Good f n Ξ := by
  induction h with
  | nil => exact g
  | cons _ ih =>
      rw [List.map_cons, At.head] at at_
      rw [List.length_cons] at room
      exact ih (g.declare _ _ (by omega) at_.1) at_.2 (by simp only [Ctx.declare]; omega)

/-! ## Results -/

/-- The end of a body against its typed form, where main returns zero. -/
inductive Ends (f : Nat → Nat) (n : Nat) (last : Option Val) :
    Flow → CSemantics.Scalars.Flow → Prop where
  | same {a b} : SameFlow f n a b → (∀ ρ, a ≠ .normal ρ) → Ends f n last a b
  | fall {ρ σ} : last = none → Ends f n last (.normal ρ) (.normal σ)
  | zero {ρ v} : last = some v → Ends f n last (.normal ρ) (.returned v)

theorem finish_eq {enter enter' last}
    (h : ∀ l ρ σ, Agree f n ρ σ → Both (Ends f n last) (enter l ρ) (enter' l σ)) (m : Nat)
    {a b} (ends : Ends f n last a b) :
    finish enter last m a = CSemantics.Scalars.finish enter' m b := by
  induction m generalizing a b with
  | zero =>
      cases ends with
      | fall h => simp [finish, CSemantics.Scalars.finish, h]
      | zero h => simp [finish, CSemantics.Scalars.finish, h]
      | same h ne => cases h <;> first | rfl | exact absurd rfl (ne _)
  | succ m ih =>
      cases ends with
      | fall h => simp [finish, CSemantics.Scalars.finish, h]
      | zero h => simp [finish, CSemantics.Scalars.finish, h]
      | same h ne =>
          cases h with
          | normal => exact absurd rfl (ne _)
          | broken | continued | returned => rfl
          | @jumped l ρ σ agree =>
              rw [finish, CSemantics.Scalars.finish]
              have next := h l ρ σ agree
              revert next
              generalize enter l ρ = a
              generalize enter' l σ = b
              intro next
              cases next with
              | none => rfl
              | some r => exact ih r

theorem finish_bind {enter enter' last}
    (h : ∀ l ρ σ, Agree f n ρ σ → Both (Ends f n last) (enter l ρ) (enter' l σ)) (m : Nat)
    {a b} (ends : Both (Ends f n last) a b) :
    (a.bind fun x => finish enter last m x) =
      b.bind fun x => CSemantics.Scalars.finish enter' m x := by
  cases ends with
  | none => rfl
  | some ends => exact finish_eq h m ends

mutual
theorem resume_absent {ψ R m u} : (t : C.stmt) → CSemantics.Scalars.holds u t = false →
    (σ : CSemantics.Scalars.Store) → CSemantics.Scalars.resume ψ R m u σ t = none
  | .mk t l, h, σ => by
      cases t <;> simp only [CSemantics.Scalars.holds, Bool.or_eq_false_iff,
        Bool.and_eq_false_iff] at h <;> rw [CSemantics.Scalars.resume]
      case Sseq a b | Sif _ a b => rw [if_neg (by simp [h.1]), resume_absent b h.2]
      case Swhile _ b | Sdowhile b _ | Sfor _ _ _ b => rw [resume_absent b h]; rfl
      case Slabeled _ b => rw [if_neg (by simp [h.1]), resume_absent b h.2]
      case Sswitch _ b =>
          rcases h with h | h
          · rw [if_neg (by simp [h])]
          · split
            · rw [resume_absent b h]; rfl
            · rfl
      case Sblock ss => rw [resumeList_absent ss h]; rfl
      all_goals simp
termination_by t => sizeOf t
decreasing_by all_goals (subst_vars; simp_wf; omega)

theorem resumeList_absent {ψ R m u} : (ts : List C.stmt) →
    CSemantics.Scalars.holdsList u ts = false → (σ : CSemantics.Scalars.Store) →
    CSemantics.Scalars.resumeList ψ R m u σ ts = none
  | [], _, _ => by rw [CSemantics.Scalars.resumeList]
  | t :: ts, h, σ => by
      simp only [CSemantics.Scalars.holdsList, Bool.or_eq_false_iff] at h
      rw [CSemantics.Scalars.resumeList, if_neg (by simp [h.1]), resumeList_absent ts h.2]
termination_by ts => sizeOf ts
end

private theorem ends_other {last a b} (h : Both (SameFlow f n) a b) (none_ : last = none) :
    Both (Ends f n last) a b := by
  cases h with
  | none => exact .none
  | some h =>
      cases h with
      | normal => exact .some (.fall none_)
      | broken h => exact .some (.same (.broken h) (by rintro _ ⟨⟩))
      | continued h => exact .some (.same (.continued h) (by rintro _ ⟨⟩))
      | returned => exact .some (.same (.returned _) (by rintro _ ⟨⟩))
      | jumped h => exact .some (.same (.jumped h) (by rintro _ ⟨⟩))

private theorem return_zero {m σ l} :
    CSemantics.Scalars.run ψ (ty .IInt) m σ (.mk (.Sreturn (some (.mk (.EConst (.CInt 0 .IInt "")) (ty .IInt)))) l) =
      some (.returned (.Vint I32.zero)) := by
  rw [CSemantics.Scalars.run, CSemantics.Scalars.evalExp]
  rfl

private theorem ends_main {last a b l m'} (h : Both (SameFlow f n) a b)
    (zero : last = some (.Vint I32.zero)) (ψ : CSemantics.Scalars.Oracle) :
    Both (Ends f n last) a (b.bind fun x => CSemantics.Scalars.andThen x fun σ =>
      CSemantics.Scalars.run ψ (ty .IInt) m' σ (.mk (.Sreturn (some (.mk (.EConst (.CInt 0 .IInt "")) (ty .IInt)))) l)) := by
  cases h with
  | none => exact .none
  | some h =>
      cases h with
      | normal =>
          rw [Option.bind_some, CSemantics.Scalars.andThen, return_zero]
          exact .some (Ends.zero zero)
      | broken h => exact .some (.same (.broken h) (by rintro _ ⟨⟩))
      | continued h => exact .some (.same (.continued h) (by rintro _ ⟨⟩))
      | returned => exact .some (.same (.returned _) (by rintro _ ⟨⟩))
      | jumped h => exact .some (.same (.jumped h) (by rintro _ ⟨⟩))

/-- The body of main ends with a return that the source leaves implicit. -/
theorem TypedBody.run {x k t b last} (h : TypedBody x k t b)
    (hlast : last = if x = "main" then some (.Vint I32.zero) else none) {a m σ}
    (r : Both (SameFlow f n) a (CSemantics.Scalars.run ψ (ty k) m σ t)) :
    Both (Ends f n last) a (CSemantics.Scalars.run ψ (ty k) m σ b) := by
  cases h with
  | other ne => exact ends_other r (by simp [hlast, ne])
  | main => exact ends_main r (by simp [hlast]) ψ

theorem TypedBody.resume {x k t b last} (h : TypedBody x k t b)
    (hlast : last = if x = "main" then some (.Vint I32.zero) else none) {a m u σ}
    (r : Both (SameFlow f n) a (CSemantics.Scalars.resume ψ (ty k) m u σ t)) :
    Both (Ends f n last) a (CSemantics.Scalars.resume ψ (ty k) m u σ b) := by
  cases h with
  | other ne => exact ends_other r (by simp [hlast, ne])
  | main =>
      rw [CSemantics.Scalars.resume]
      by_cases inside : CSemantics.Scalars.holds u t = true
      · rw [if_pos inside]; exact ends_main r (by simp [hlast]) ψ
      · rw [resume_absent _ (by simpa using inside)] at r
        rw [if_neg inside]
        cases r
        exact .none

/-! ## Functions -/

/-- The stamp of each object of a function. -/
def table (xs : List Nat) (i : Nat) : Nat := xs[i]?.getD 0

theorem table_injective {xs : List Nat} (h : xs.Nodup) : Injective (table xs) xs.length := by
  intro i hi j hj same
  simp only [table, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj,
    Option.getD_some] at same
  exact (List.getElem_inj h).mp same

theorem table_at (xs : List Nat) : At (table xs) 0 xs := by
  unfold At
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp [table, List.getElem?_eq_getElem hj]

/-- Equal calls in the body give equal results of the function itself. -/
theorem TypedFunction.run_eq {d f} (h : TypedFunction Δ d f)
    (calls : Calls Δ φ ψ) (n : Nat) (vs : List Val) :
    runFunction Δ.sigs φ n d vs = CSemantics.Scalars.runFun ψ n f vs := by
  obtain @⟨Θ, t, header, _, ret, _, params, body, typed, distinct⟩ := h
  let xs := f.fd_params.map (·.1.stamp) ++ stamps t
  have inj := table_injective distinct
  have placed := At.append.mp (table_at xs)
  have facts := params.static
  have next : Θ.next = d.params.length := by simpa using facts.2
  have size : xs.length = d.params.length + Scalars.size d.body := by
    simp [xs, typed.size, facts.1]
  have start : Good (table xs) xs.length {} :=
    ⟨by simp, by simp, by simp, by simp⟩
  have good := params.good start placed.1 (by simp; omega)
  have entry := params.bind inj placed.1 (by simp; omega) .empty vs
  have here : At (table xs) Θ.next (stamps t) := by
    have := placed.2
    rw [List.length_map, ← facts.1] at this
    rwa [facts.2]
  have room : Θ.next + Scalars.size d.body ≤ xs.length := by omega
  have run := typed.run calls good inj here room d.ret n
  have resume (l : String) := typed.resume (u := .label l) calls good inj here room
    (by rintro _ _ ⟨⟩) d.ret n
  rw [runFunction, CSemantics.Scalars.runFun, header]
  simp only [guard, ↓reduceIte, pure, bind, Option.bind_some]
  refine Eq.trans ?_ (congrArg _ rfl)
  revert entry
  change Both _ (bindParams {} .empty d.params vs) _ → _
  generalize bindParams {} .empty d.params vs = a
  generalize CSemantics.Scalars.bindParams f.fd_params vs = b
  intro entry
  cases entry with
  | none => rfl
  | @some a σ r =>
      obtain ⟨Γ, ρ⟩ := a
      obtain ⟨eq, r⟩ := r
      dsimp only at eq
      subst eq
      have agree : Agree (table xs) xs.length ρ σ := by
        intro j hj
        by_cases mem : 0 ≤ j ∧ j < 0 + d.params.length
        · exact (r j hj).1 mem
        · obtain ⟨a, b⟩ := (r j hj).2 mem
          exact a.trans b.symm
      simp only [Option.bind_some, ret]
      exact finish_bind
        (fun l ρ σ agree => body.resume (last := atEnd d) rfl (resume l _ _ agree))
        n (body.run (last := atEnd d) rfl (run _ _ agree))

/-! ## Units -/

theorem TypedFunction.named {d f} (h : TypedFunction Δ d f) : f.fd_name.name = d.name := by
  obtain ⟨_, named, _⟩ := h; exact named

/-- An identifier in scope stays in scope. -/
def Globals.Sub (Δ Ξ : Globals) : Prop :=
  ∀ x g i, Δ.find x = some g → g.id = some i → ∃ h, Ξ.find x = some h ∧ h.id = some i

theorem Globals.Sub.trans {Δ Δ' Ξ : Globals} (a : Δ.Sub Δ') (b : Δ'.Sub Ξ) : Δ.Sub Ξ :=
  fun x g i h hi => let ⟨g', h', hi'⟩ := a x g i h hi; b x g' i h' hi'

theorem Globals.find_name {Δ : Globals} {x g} (h : Δ.find x = some g) : g ∈ Δ ∧ g.name = x :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

theorem Globals.enter_spec {Δ Δ' : Globals} {x i s} (h : Δ.enter x i s = some Δ') :
    Scalars.enter Δ.sigs x s = some Δ'.sigs ∧ Δ.Sub Δ' ∧
      ∀ j, i = some j → ∃ g, Δ'.find x = some g ∧ g.id = some j := by
  unfold Globals.enter at h
  rw [Scalars.enter, sigs_lookup]
  split at h
  · rename_i free
    cases h
    refine ⟨by simp [free, Globals.sigs], fun y g j h hj => ?_, fun j hj => ⟨⟨x, i, s⟩, ?_, hj⟩⟩
    · have ne : x ≠ y := by rintro rfl; rw [free] at h; contradiction
      exact ⟨g, by simpa [Globals.find, ne] using h, hj⟩
    · simp [Globals.find]
  · rename_i g known
    split at h <;> try contradiction
    rename_i ok
    obtain ⟨rfl, ids⟩ := ok
    cases h
    refine ⟨by simp [known, Globals.sigs], fun y g' j h hj => ?_, ?_⟩
    · by_cases eq : x = y
      · subst eq
        cases known.symm.trans h
        refine ⟨⟨x, i.or g.id, g.sig⟩, by simp [Globals.find], ?_⟩
        rcases ids with no | rfl | same
        · rw [hj] at no; contradiction
        · exact hj
        · rw [← same]; simp [hj]
      · exact ⟨g', by simpa [Globals.find, eq] using h, hj⟩
    · rintro j rfl
      exact ⟨⟨x, some j, g.sig⟩, by simp [Globals.find], rfl⟩

/-- A source function and its elaborated definition. `Ξ` has all functions
    of the unit, and Δ those in scope in this one. -/
def Pair (Ξ : Globals) (d : Function × Sigs) (f : C.fundef) : Prop :=
  ∃ Δ : Globals, d.2 = Δ.sigs ∧ Δ.Sub Ξ ∧
    (∃ g, Ξ.find d.1.name = some g ∧ g.id = some f.fd_name) ∧ TypedFunction Δ d.1 f

theorem Pair.named {Ξ d f} (h : Pair Ξ d f) : f.fd_name.name = d.1.name := by
  obtain ⟨_, _, _, _, typed⟩ := h; exact typed.named

/-- The functions of a unit in order. -/
inductive Pairs (Ξ : Globals) : Code → List C.fundef → Prop where
  | nil : Pairs Ξ [] []
  | cons {d f G fs} : Pair Ξ d f → Pairs Ξ G fs → Pairs Ξ (d :: G) (f :: fs)

theorem TypedUnit.pairs {Δ is p Ξ} (h : TypedUnit Δ is p Ξ) :
    Δ.Sub Ξ ∧ ∃ G fs, scopes Δ.sigs is = some G ∧ Pairs Ξ G fs ∧
      CSemantics.Calls.functions p = fs.map (fun f => (f.fd_name.stamp, f)) ∧
      CSemantics.Scalars.mains p = some (fs.filter (·.fd_name.name == "main")) := by
  induction h with
  | nil => exact ⟨fun _ _ _ h hi => ⟨_, h, hi⟩, [], [], rfl, .nil, rfl, rfl⟩
  | declare _ proto enter _ ih =>
      obtain ⟨rfl, sto, _⟩ := proto
      obtain ⟨entered, sub, _⟩ := Globals.enter_spec enter
      obtain ⟨sub', G, fs, sc, pairs, all, mains⟩ := ih
      refine ⟨sub.trans sub', G, fs, by simp [scopes, entered, sc], pairs, ?_, ?_⟩
      · simpa [CSemantics.Calls.functions] using all
      · rcases sto with rfl | rfl <;>
          simpa [CSemantics.Scalars.mains, CSemantics.Scalars.isFunction] using mains
  | drop _ enter _ ih =>
      obtain ⟨entered, sub, _⟩ := Globals.enter_spec enter
      obtain ⟨sub', G, fs, sc, rest⟩ := ih
      exact ⟨sub.trans sub', G, fs, by simp [scopes, entered, sc], rest⟩
  | define enter typed _ ih =>
      obtain ⟨entered, sub, known⟩ := Globals.enter_spec enter
      obtain ⟨sub', G, fs, sc, pairs, all, mains⟩ := ih
      obtain ⟨g, found, id⟩ := known _ rfl
      refine ⟨sub.trans sub', (_, _) :: G, _ :: fs, ?_,
        .cons ⟨_, rfl, sub', sub' _ _ _ found id, typed⟩ pairs, ?_, ?_⟩
      · simp only [scopes, entered, sc, bind, Option.bind_some, pure]; rfl
      · simpa [CSemantics.Calls.functions] using all
      · rw [CSemantics.Scalars.mains, mains]
        simp only [bind, Option.bind_some, pure, List.filter_cons]

/-- Finding a function by its name and by its stamp gives the same one. -/
theorem Pairs.find {Ξ : Globals} (distinct : Ξ.Distinct) {G : Code} {fs}
    (pairs : Pairs Ξ G fs) {x g i} (known : Ξ.find x = some g) (id : g.id = some i) :
    Both (Pair Ξ) (G.find x) ((fs.map fun f => (f.fd_name.stamp, f)).lookup i.stamp) := by
  induction pairs with
  | nil => exact .none
  | @cons d f G fs h _ ih =>
      obtain ⟨_, _, _, ⟨g', entry, id'⟩, _⟩ := (show Pair Ξ d f from h)
      rw [Code.find, List.find?_cons, List.map_cons, List.lookup_cons]
      by_cases hx : d.1.name = x
      · subst hx
        cases known.symm.trans entry
        cases id.symm.trans id'
        simp only [beq_self_eq_true]
        exact .some h
      · have other : i.stamp ≠ f.fd_name.stamp := fun eq => hx <| by
          have := distinct _ (Globals.find_name known).1 _ (Globals.find_name entry).1
            i id _ id' eq
          rw [← (Globals.find_name known).2, ← (Globals.find_name entry).2, this]
        rw [beq_eq_false_iff_ne.mpr hx, beq_eq_false_iff_ne.mpr other]
        exact ih

theorem Both.bind_eq {α β γ : Type _} {R : α → β → Prop} {a : Option α} {b : Option β}
    {k : α → Option γ} {k' : β → Option γ} (h : Both R a b) (next : ∀ x y, R x y → k x = k' y) :
    a.bind k = b.bind k' := by
  cases h with
  | none => rfl
  | some r => exact next _ _ r

theorem Calls.sub {Δ Ξ : Globals} (h : Calls Ξ φ ψ) (sub : Δ.Sub Ξ) : Calls Δ φ ψ :=
  fun x g i known id vs => let ⟨g', known', id'⟩ := sub x g i known id; h x g' i known' id' vs

/-- Equal calls at every budget follow by induction on the budget alone,
    which also covers recursive functions. -/
theorem calls_eq {Ξ : Globals} (distinct : Ξ.Distinct) {G : Code} {fs}
    (pairs : Pairs Ξ G fs) (n : Nat) :
    Calls Ξ (invoke G n)
      (CSemantics.Scalars.call (fs.map fun f => (f.fd_name.stamp, f)) n) := by
  induction n with
  | zero => intro x g i _ _ vs; rfl
  | succ n ih =>
      intro x g i known id vs
      rw [invoke, CSemantics.Scalars.call]
      refine (pairs.find distinct known id).bind_eq fun d f ⟨Δ, eq, sub, _, typed⟩ => ?_
      rw [← typed.run_eq (ih.sub sub) n vs, ← eq]

private theorem Pairs.no_main {Ξ : Globals} {G : Code} {fs} (pairs : Pairs Ξ G fs)
    (h : ∀ d ∈ G, d.1.name ≠ "main") : fs.filter (·.fd_name.name == "main") = [] := by
  induction pairs with
  | nil => rfl
  | cons p _ ih =>
      have ne := h _ List.mem_cons_self
      rw [List.filter_cons, if_neg (by simp [p.named, ne])]
      exact ih fun d hd => h d (List.mem_cons_of_mem _ hd)

theorem Pairs.main {Ξ : Globals} {G : Code} {fs} (pairs : Pairs Ξ G fs)
    (distinct : (G.map (·.1.name)).Nodup) (inside : ∃ d ∈ G, d.1.name = "main") :
    ∃ d f, G.find "main" = some d ∧ fs.filter (·.fd_name.name == "main") = [f] ∧
      Pair Ξ d f := by
  induction pairs with
  | nil => simp at inside
  | @cons d f G fs p pairs ih =>
      rw [List.map_cons, List.nodup_cons] at distinct
      rw [Code.find, List.find?_cons, List.filter_cons, p.named]
      by_cases here : d.1.name = "main"
      · refine ⟨d, f, by rw [here]; rfl, ?_, p⟩
        have rest := pairs.no_main fun e he eq =>
          distinct.1 (by rw [here, ← eq]; exact List.mem_map_of_mem (f := (·.1.name)) he)
        rw [if_pos (by simp [here]), rest]
      · obtain ⟨e, he, eq⟩ := inside
        rw [if_neg (by simp [here]), show (d.1.name == "main") = false by simp [here]]
        refine ih distinct.2 ⟨e, ?_, eq⟩
        rcases List.mem_cons.mp he with rfl | he
        · exact absurd eq here
        · exact he

theorem sourceUnit_spec {src is G} (items : sourceItems src = some is)
    (unit : sourceUnit src = some G) : scopes [] is = some G ∧ Wellformed G := by
  rw [sourceUnit, items] at unit
  obtain ⟨G', sc, unit⟩ := Option.bind_eq_some_iff.mp unit
  cases sc
  obtain ⟨G', sc, unit⟩ := Option.bind_eq_some_iff.mp unit
  split at unit
  · cases unit; exact ⟨sc, by assumption⟩
  · contradiction

/-- Elaboration keeps every observation of a checked unit, at every
    budget. No property of the elaborator itself is assumed. -/
theorem TypedProgram.eval_eq {src p} (h : TypedProgram src p) (n : Nat) :
    evalProgram n src = CSemantics.Scalars.runProgram n p := by
  obtain ⟨items, unit, typed, distinct⟩ := h
  obtain ⟨sc, wf⟩ := sourceUnit_spec items unit
  obtain ⟨_, G, fs, sc', pairs, functions, mains⟩ := typed.pairs
  cases sc.symm.trans sc'
  obtain ⟨d, f, found, only, _, eq, sub, _, main⟩ := pairs.main wf.1
    (wf.2.1.imp fun _ h => ⟨h.1, h.2.1⟩)
  have same := main.run_eq ((calls_eq distinct pairs n).sub sub) n []
  rw [evalProgram, CSemantics.Scalars.runProgram, unit, mains, only, functions]
  simp only [bind, Option.bind_some, found, eq, same]
  rcases CSemantics.Scalars.runFun _ n f [] with _ | v
  · rfl
  · cases v <;> rfl

/-- An accepted pair of trees has a typing derivation and the same result,
    or the same lack of a result, at each budget. -/
theorem validate_sound {src p} (ok : validate src p = true) :
    TypedProgram src p ∧ ∀ n, evalProgram n src = CSemantics.Scalars.runProgram n p := by
  have h := validate_typed ok
  exact ⟨h, h.eval_eq⟩

theorem validate_returns_iff {src p v} (ok : validate src p = true) :
    Returns src v ↔ CSemantics.Scalars.Returns p v :=
  exists_congr fun n => by rw [(validate_sound ok).2 n]

/-- Two trees of one source text can differ in their locations. If both are
    checked against one typed program, they have the same observations. -/
theorem validate_transport {src₁ src₂ p} (a : validate src₁ p = true)
    (b : validate src₂ p = true) (n : Nat) : evalProgram n src₁ = evalProgram n src₂ :=
  ((validate_sound a).2 n).trans ((validate_sound b).2 n).symm

end LCC.Cparser.ElabProof.Scalars
