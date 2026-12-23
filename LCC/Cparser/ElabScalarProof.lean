/-
  Translation validation for units over all integer types. Accepting a
  pair of trees implies that every call and the whole program have the
  same observations in both, at each budget. Undefined operations, wrong
  arities, missing returns and exhaustion give no value on either side.
-/
import LCC.Cparser.ElabScalarStmtProof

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

/-- Every suffix is the scope in which its first function runs. -/
inductive TypedFuns (E : CSemantics.Calls.Funs) : Globals → Funs → Prop where
  | nil : TypedFuns E [] []
  | cons {Δ G d f} : TypedFuns E Δ G → TypedFunction Δ d f →
      E.lookup f.fd_name.stamp = some f → TypedFuns E (⟨f.fd_name, d.sig⟩ :: Δ) (d :: G)

theorem TypedFunction.named {d f} (h : TypedFunction Δ d f) : f.fd_name.name = d.name := by
  obtain ⟨_, named, _⟩ := h; exact named

theorem TypedFuns.sigs {E Δ G} (h : TypedFuns E Δ G) : sigs G = Δ.sigs := by
  induction h with
  | nil => rfl
  | cons _ typed _ ih =>
      simp only [Scalars.sigs, Globals.sigs, List.map_cons] at *
      rw [ih, typed.named]

theorem TypedFuns.find {E Δ G} (h : TypedFuns E Δ G) {x g} (known : Δ.find x = some g) :
    ∃ Δ' H d f, find G x = some (d, d :: H) ∧ TypedFunction Δ' d f ∧
      TypedFuns E (⟨f.fd_name, d.sig⟩ :: Δ') (d :: H) ∧ E.lookup g.id.stamp = some f := by
  induction h with
  | nil => simp [Globals.find] at known
  | @cons Δ G d f rest typed stored ih =>
      by_cases hx : d.name = x
      · simp [Globals.find, typed.named, hx] at known
        subst known
        exact ⟨Δ, G, d, f, by simp [Scalars.find, hx], typed, .cons rest typed stored, stored⟩
      · have tail : Δ.find x = some g := by
          simpa [Globals.find, typed.named, hx] using known
        obtain ⟨Δ', H, e, f', found, a, b, s⟩ := ih tail
        exact ⟨Δ', H, e, f', by simp [Scalars.find, hx, found], a, b, s⟩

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
    (calls : Calls (⟨f.fd_name, d.sig⟩ :: Δ) φ ψ) {G : Funs}
    (scope : sigs G = Globals.sigs (⟨f.fd_name, d.sig⟩ :: Δ)) (n : Nat) (vs : List Val) :
    runFunction G φ n d vs = CSemantics.Scalars.runFun ψ n f vs := by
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
  rw [runFunction, CSemantics.Scalars.runFun, header, scope]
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

/-- Equal calls at every budget follow by induction on the budget alone,
    which also covers recursive functions. -/
theorem TypedFuns.calls {E Δ G} (h : TypedFuns E Δ G) (n : Nat) :
    Calls Δ (invoke n G) (CSemantics.Scalars.call E n) := by
  induction n generalizing Δ G with
  | zero => intro x g _ vs; rfl
  | succ n ih =>
      intro x g known vs
      obtain ⟨Δ', H, d, f, found, typed, scope, stored⟩ := h.find known
      simp only [invoke, CSemantics.Scalars.call, found, stored]
      exact typed.run_eq (ih scope) scope.sigs n vs

/-! ## Programs -/

private theorem lookup_mem {α β : Type} [BEq α] [LawfulBEq α] {l : List (α × β)} {a b}
    (distinct : (l.map Prod.fst).Nodup) (inside : (a, b) ∈ l) : l.lookup a = some b := by
  induction l with
  | nil => contradiction
  | cons p l ih =>
      obtain ⟨c, d⟩ := p
      simp only [List.map_cons, List.nodup_cons] at distinct
      rcases List.mem_cons.mp inside with eq | mem
      · cases eq; simp
      · have ne : a ≠ c := by
          rintro rfl
          exact distinct.1 (List.mem_map_of_mem (f := Prod.fst) mem)
        rw [List.lookup_cons, beq_eq_false_iff_ne.mpr ne]
        exact ih distinct.2 mem

/-- After all definitions have been read, every function is in scope and
    main is the only function with its name. -/
theorem TypedUnit.entry {fs : List Function} {main : Function} {p : C.program}
    (h : TypedUnit Δ (fs ++ [main]) p) {E : CSemantics.Calls.Funs}
    (distinct : (E.map Prod.fst).Nodup) (inside : ∀ x ∈ CSemantics.Calls.functions p, x ∈ E)
    (names : ∀ d ∈ fs, d.name ≠ "main") (last : main.name = "main") {G}
    (scope : TypedFuns E Δ G) :
    ∃ Δ' f, CSemantics.findMain p = some [f] ∧ TypedFunction Δ' main f ∧
      TypedFuns E (⟨f.fd_name, main.sig⟩ :: Δ') (main :: (fs.reverse ++ G)) := by
  induction fs generalizing Δ p G with
  | nil =>
      obtain _ | @⟨_, _, _, f, _, l, typed, rest⟩ := h
      cases rest
      have stored := lookup_mem distinct
        (inside (f.fd_name.stamp, f) (by simp [CSemantics.Calls.functions]))
      refine ⟨Δ, f, ?_, typed, .cons scope typed stored⟩
      simp [CSemantics.findMain, typed.named, last]
  | cons d fs ih =>
      obtain _ | @⟨_, _, _, f, p, l, typed, rest⟩ := h
      have stored := lookup_mem distinct
        (inside (f.fd_name.stamp, f) (by simp [CSemantics.Calls.functions]))
      obtain ⟨Δ', g, found, main_typed, all⟩ := ih rest
        (fun x hx => inside x (by simp [CSemantics.Calls.functions, hx]))
        (fun e he => names e (List.mem_cons_of_mem _ he)) (.cons scope typed stored)
      refine ⟨Δ', g, ?_, main_typed, by simpa using all⟩
      simp [CSemantics.findMain, found, typed.named, names d List.mem_cons_self]

theorem sourceUnit_wellformed {src fs main} (h : sourceUnit src = some (fs, main)) :
    Wellformed fs main := by
  unfold sourceUnit at h
  obtain ⟨ds, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨m, _, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · cases h; assumption
  · contradiction

theorem Wellformed.others {fs main} (h : Wellformed fs main) : ∀ d ∈ fs, d.name ≠ "main" := by
  intro d hd eq
  have distinct := h.2.2.2.1
  rw [List.map_append, List.nodup_append] at distinct
  exact distinct.2.2 d.name (List.mem_map_of_mem hd) main.name (by simp) (eq.trans h.1.symm)

/-- Elaboration keeps every observation of a checked unit, at every
    budget. No property of the elaborator itself is assumed. -/
theorem TypedProgram.eval_eq {src p} (h : TypedProgram src p) (n : Nat) :
    evalProgram n src = CSemantics.Scalars.runProgram n p := by
  obtain ⟨unit, typed, distinct⟩ := h
  have wf := sourceUnit_wellformed unit
  obtain ⟨Δ, f, entry, main, all⟩ := typed.entry distinct (fun _ h => h) wf.others wf.1 .nil
  rw [List.append_nil] at all
  have same := main.run_eq (all.calls n) all.sigs n []
  rw [evalProgram, CSemantics.Scalars.runProgram, unit, entry]
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.singleton_append, bind, Option.bind_some, same]
  rcases CSemantics.Scalars.runFun _ n f [] with _ | v
  · rfl
  · cases v <;> rfl

/-- An accepted pair of trees has a typing derivation and the same result,
    or the same lack of a result, at each budget. -/
theorem validate_sound {src p} (ok : validate src p = true) :
    TypedProgram src p ∧ ∀ n, evalProgram n src = CSemantics.Scalars.runProgram n p := by
  have h := validate_typed ok
  exact ⟨h, h.eval_eq⟩

end LCC.Cparser.ElabProof.Scalars
