/-
  Typed statements run alike from the start and from every target inside
  them, at every budget. The two stores stay related through normal ends,
  returns, breaks and jumps out of any depth.
-/
import LCC.Cparser.ElabScalarExprProof

namespace LCC.Cparser.ElabProof.Scalars

variable {Δ : Globals} {f : Nat → Nat} {n : Nat} {φ : Call} {ψ : CSemantics.Scalars.Oracle}

/-! ## Objects of declarations -/

/-- The objects from `b` on belong to the declarations with these stamps. -/
def At (f : Nat → Nat) (b : Nat) (xs : List Nat) : Prop := (List.range' b xs.length).map f = xs

theorem At.append {b xs ys} : At f b (xs ++ ys) ↔ At f b xs ∧ At f (b + xs.length) ys := by
  unfold At
  rw [List.length_append, ← List.range'_append_1, List.map_append]
  constructor
  · intro h
    exact List.append_inj h (by simp)
  · rintro ⟨hx, hy⟩
    rw [hx, hy]

theorem At.head {b x xs} : At f b (x :: xs) ↔ f b = x ∧ At f (b + 1) xs := by
  unfold At
  rw [List.length_cons, List.range'_succ, List.map_cons, List.cons.injEq]

theorem stampsList_append (xs ys : List C.stmt) :
    stampsList (xs ++ ys) = stampsList xs ++ stampsList ys := by
  induction xs with
  | nil => simp [stampsList]
  | cons x xs ih => simp [stampsList, ih]

/-- The declarations of a group: one stamp each, nothing to jump to. -/
theorem TypedNames.static {k Θ ns ds Ξ} (h : TypedNames Δ k Θ ns ds Ξ) :
    (stampsList ds).length = ns.length ∧ Ξ.next = Θ.next + ns.length ∧
    (∀ ts, CSemantics.Scalars.locals (ds ++ ts) =
      stampsList ds ++ CSemantics.Scalars.locals ts) ∧
    (∀ u ts, CSemantics.Scalars.holdsList u (ds ++ ts) = CSemantics.Scalars.holdsList u ts) ∧
    ns.foldlM (skipName k) Θ.env = some Ξ.env := by
  induction h with
  | nil => simp [stampsList]
  | cons hn _ ih =>
      obtain ⟨len, next, locals, holds, skip⟩ := ih
      cases hn <;>
      · refine ⟨by simp [stampsList, stamps, len],
          by simp [next, Ctx.declare, Nat.add_comm, Nat.add_left_comm], fun ts => ?_,
          fun u ts => ?_, ?_⟩
        · simp [CSemantics.Scalars.locals, locals, stampsList, stamps]
        · simp [CSemantics.Scalars.holdsList, CSemantics.Scalars.holds, holds]
        · rw [List.foldlM_cons, skipName]
          exact skip

mutual
  theorem TypedStmt.size {sw Θ s t} (h : TypedStmt Δ sw Θ s t) : (stamps t).length = size s := by
    cases h with
    | skip | computation | ret | stop | next | goto => simp [stamps, Scalars.size]
    | label h | case _ h | default h | «while» _ h | doWhile _ h | switch _ h =>
        rw [stamps, Scalars.size]; exact h.size
    | ifThen _ h => simp [stamps, Scalars.size, h.size]
    | ifElse _ ha hb => simp [stamps, Scalars.size, ha.size, hb.size]
    | @«for» _ _ i _ _ _ _ _ _ _ _ _ _ _ _ h =>
        cases i <;> simp [stamps, Scalars.size, h.size]
    | forDecl _ hn _ _ h =>
        simp [stamps, Scalars.size, stampsList_append, stampsList, hn.static.1, h.size, width]
    | block h => rw [stamps, Scalars.size]; exact h.size

  theorem TypedList.size {sw Θ ss ts} (h : TypedList Δ sw Θ ss ts) :
      (stampsList ts).length = sizeList ss := by
    cases h with
    | nil => simp [stampsList, sizeList]
    | decl _ hn hs =>
        simp [stampsList_append, sizeList, Scalars.size, hn.static.1, hs.size, width]
    | cons h hs => simp [stampsList, sizeList, h.size, hs.size]
end

theorem TypedNames.good {k Θ ns ds Ξ} (h : TypedNames Δ k Θ ns ds Ξ) (g : Good f n Θ)
    (at_ : At f Θ.next (stampsList ds)) (room : Θ.next + ns.length ≤ n) : Good f n Ξ := by
  induction h with
  | nil => exact g
  | @cons Θ _ _ t _ i _ hn _ ih =>
      have own : stamps t = [i.stamp] := by cases hn <;> simp [stamps, C.decl.id]
      rw [stampsList, own, List.singleton_append, At.head] at at_
      rw [List.length_cons] at room
      exact ih (g.declare _ i (by omega) at_.1) at_.2 (by simp only [Ctx.declare]; omega)

/-- The objects declared directly in a block have the stamps that the
    typed block clears. -/
theorem TypedList.locals {sw Θ ss ts} (h : TypedList Δ sw Θ ss ts)
    (at_ : At f Θ.next (stampsList ts)) :
    (Scalars.locals Θ.next ss).map f = CSemantics.Scalars.locals ts ∧
      ∀ i ∈ Scalars.locals Θ.next ss, i < Θ.next + sizeList ss := by
  induction ss generalizing Θ ts with
  | nil => cases h; simp [Scalars.locals, CSemantics.Scalars.locals]
  | cons s ss ih =>
      cases h with
      | @decl _ _ Ξ _ k ns _ ds _ ts _ hn hs =>
          obtain ⟨len, next, locals, _, _⟩ := hn.static
          rw [stampsList_append, At.append, len, ← next] at at_
          obtain ⟨here, rest⟩ := at_
          obtain ⟨eq, bound⟩ := ih hs rest
          rw [Scalars.locals, locals, List.map_append, width, ← next, eq]
          refine ⟨by rw [← len, here], fun i hi => ?_⟩
          rw [sizeList, Scalars.size, width]
          rcases List.mem_append.mp hi with hi | hi
          · have := List.mem_range'_1.mp hi
            omega
          · have := bound i hi
            omega
      | @cons _ _ s t _ ts h hs =>
          rw [stampsList, At.append, h.size] at at_
          obtain ⟨eq, bound⟩ := ih hs at_.2
          have left : Scalars.locals Θ.next (s :: ss) = Scalars.locals (Θ.next + Scalars.size s) ss := by
            cases h <;> simp [Scalars.locals]
          have right : CSemantics.Scalars.locals (t :: ts) = CSemantics.Scalars.locals ts := by
            cases h <;> simp [CSemantics.Scalars.locals]
          rw [left, right]
          refine ⟨eq, fun i hi => ?_⟩
          have := bound i hi
          simp only [Ctx.past, sizeList] at *
          omega

/-! ## Targets -/

def Target.view : Target → CSemantics.Scalars.Target
  | .label l => .label l
  | .case w z => .case w z
  | .default => .default

/-- A case target has the width of the enclosing switch. -/
def Fits (sw : Option Bool) (u : Target) : Prop := ∀ w z, u = .case w z → sw = some w

theorem deep_view (u : Target) : u.view.deep = u.deep := by cases u <;> rfl

theorem hits_label (u : Target) (x : String) :
    u.view.hits (.Slabel x) = u.hitsLabel x := by cases u <;> rfl

theorem hits_default (u : Target) : u.view.hits .Sdefault = u.hitsDefault := by cases u <;> rfl

theorem hits_case {u : Target} {w e e' m} (fits : Fits (some w) u)
    (h : caseValue w e = some (CSemantics.Scalars.caseValue w m)) :
    u.view.hits (.Scase e' m) = u.hitsCase e := by
  cases u with
  | label | default => rfl
  | case w' z =>
      cases fits w' z rfl
      simp only [Target.view, CSemantics.Scalars.Target.hits, Target.hitsCase, h]
      rfl

theorem Fits.deep {sw sw' u} (h : u.deep = true) (_ : Fits sw u) : Fits sw' u := by
  rintro w z rfl
  simp [Target.deep] at h

mutual
  theorem TypedStmt.holds {sw Θ s t} (h : TypedStmt Δ sw Θ s t) {u} (fits : Fits sw u) :
      CSemantics.Scalars.holds u.view t = holds u s := by
    cases h with
    | skip | computation | ret | stop | next | goto =>
        simp [Scalars.holds, CSemantics.Scalars.holds]
    | label h => rw [Scalars.holds, CSemantics.Scalars.holds, hits_label, h.holds fits]
    | «case» v h => rw [Scalars.holds, CSemantics.Scalars.holds, hits_case fits v, h.holds fits]
    | default h => rw [Scalars.holds, CSemantics.Scalars.holds, hits_default, h.holds fits]
    | «while» _ h | doWhile _ h | «for» _ _ _ h =>
        rw [Scalars.holds, CSemantics.Scalars.holds, h.holds fits]
    | ifThen _ h => simp [Scalars.holds, CSemantics.Scalars.holds, h.holds fits]
    | ifElse _ ha hb => rw [Scalars.holds, CSemantics.Scalars.holds, ha.holds fits, hb.holds fits]
    | forDecl _ hn _ _ h =>
        rw [Scalars.holds, CSemantics.Scalars.holds, hn.static.2.2.2.1]
        simp [CSemantics.Scalars.holdsList, CSemantics.Scalars.holds, h.holds fits]
    | switch _ h =>
        rw [Scalars.holds, CSemantics.Scalars.holds, deep_view]
        cases d : u.deep
        · rfl
        · rw [h.holds (fits.deep d)]
    | block h => rw [Scalars.holds, CSemantics.Scalars.holds, h.holds fits]

  theorem TypedList.holds {sw Θ ss ts} (h : TypedList Δ sw Θ ss ts) {u} (fits : Fits sw u) :
      CSemantics.Scalars.holdsList u.view ts = holdsList u ss := by
    cases h with
    | nil => rw [holdsList, CSemantics.Scalars.holdsList]
    | decl _ hn hs =>
        rw [hn.static.2.2.2.1, hs.holds fits, holdsList, Scalars.holds, Bool.false_or]
        all_goals (intros; contradiction)
    | cons h hs => rw [holdsList, CSemantics.Scalars.holdsList, h.holds fits, hs.holds fits]
end

/-! ## Flows -/

inductive SameFlow (f : Nat → Nat) (n : Nat) : Flow → CSemantics.Scalars.Flow → Prop where
  | normal {ρ σ} : Agree f n ρ σ → SameFlow f n (.normal ρ) (.normal σ)
  | broken {ρ σ} : Agree f n ρ σ → SameFlow f n (.broken ρ) (.broken σ)
  | continued {ρ σ} : Agree f n ρ σ → SameFlow f n (.continued ρ) (.continued σ)
  | returned (v : Val) : SameFlow f n (.returned v) (.returned v)
  | jumped {l ρ σ} : Agree f n ρ σ → SameFlow f n (.jumped l ρ) (.jumped l σ)

abbrev Runs (f : Nat → Nat) (n : Nat) := Both (SameFlow f n)

/-- Continuations that run alike from related stores. -/
abbrev Alike (f : Nat → Nat) (n : Nat) (k : Store → Option Flow)
    (k' : CSemantics.Scalars.Store → Option CSemantics.Scalars.Flow) : Prop :=
  ∀ ρ σ, Agree f n ρ σ → Runs f n (k ρ) (k' σ)

theorem SameFlow.andThen {a b k k'} (h : SameFlow f n a b) (next : Alike f n k k') :
    Runs f n (andThen a k) (CSemantics.Scalars.andThen b k') := by
  cases h with
  | normal h => exact next _ _ h
  | broken h => exact .some (.broken h)
  | continued h => exact .some (.continued h)
  | returned v => exact .some (.returned v)
  | jumped h => exact .some (.jumped h)

theorem SameFlow.again {a b k k'} (h : SameFlow f n a b) (next : Alike f n k k') :
    Runs f n (again a k) (CSemantics.Scalars.again b k') := by
  cases h with
  | normal h | continued h => exact next _ _ h
  | broken h => exact .some (.normal h)
  | returned v => exact .some (.returned v)
  | jumped h => exact .some (.jumped h)

theorem SameFlow.switched {a b} (h : SameFlow f n a b) :
    SameFlow f n (switched a) (CSemantics.Scalars.switched b) := by
  cases h with
  | normal h | broken h => exact .normal h
  | continued h => exact .continued h
  | returned v => exact .returned v
  | jumped h => exact .jumped h

theorem SameFlow.leave {a b is inside ts} (h : SameFlow f n a b) (inj : Injective f n)
    (within : ∀ i ∈ is, i < n) (same : is.map f = CSemantics.Scalars.locals ts)
    (labels : ∀ l, CSemantics.Scalars.holdsList (.label l) ts = inside l) :
    SameFlow f n (leave is inside a) (CSemantics.Scalars.leave ts b) := by
  cases h with
  | normal h => exact .normal (same ▸ h.clear inj is within)
  | broken h => exact .broken (same ▸ h.clear inj is within)
  | continued h => exact .continued (same ▸ h.clear inj is within)
  | returned v => exact .returned v
  | @jumped l _ _ h =>
      simp only [Scalars.leave, CSemantics.Scalars.leave, labels l]
      cases inside l
      · exact .jumped (same ▸ h.clear inj is within)
      · exact .jumped h

theorem loop_alike {head : Store → Option (Bool × Store)} {head' body body' next next'}
    (hh : ∀ ρ σ, Agree f n ρ σ → Both (fun a b => a.1 = b.1 ∧ Agree f n a.2 b.2) (head ρ) (head' σ))
    (hb : Alike f n body body')
    (hn : ∀ ρ σ, Agree f n ρ σ → Both (Agree f n) (next ρ) (next' σ)) (m : Nat) :
    Alike f n (loop head body next m) (CSemantics.Scalars.loop head' body' next' m) := by
  induction m with
  | zero => intro _ _ _; exact .none
  | succ m ih =>
      intro ρ σ agree
      rw [loop, CSemantics.Scalars.loop]
      refine (hh ρ σ agree).bind fun ⟨b, ρ'⟩ ⟨c, σ'⟩ ⟨eq, agree'⟩ => ?_
      dsimp only at eq agree' ⊢
      subst eq
      cases b
      · exact .some (.normal agree')
      · refine (hb _ _ agree').bind fun a b same => ?_
        exact same.again fun ρ σ agree => (hn ρ σ agree).bind fun _ _ => ih _ _

/-! ## Simulation -/

theorem TypedAction.sim {Θ a t} (h : TypedAction Δ Θ a t) (calls : Calls Δ φ ψ)
    (g : Good f n Θ) (inj : Injective f n) {ρ σ} (agree : Agree f n ρ σ) :
    Both (Agree f n) (action Δ.sigs φ Θ.env a ρ) (CSemantics.Scalars.action ψ σ t) := by
  cases h with
  | skip => exact .some agree
  | expr h => exact (h.sim calls g inj agree).map fun _ _ r => r.2

theorem TypedExpr.test {Θ e t k} (h : TypedExpr Δ Θ e t k) (calls : Calls Δ φ ψ)
    (g : Good f n Θ) (inj : Injective f n) {ρ σ} (agree : Agree f n ρ σ) :
    Both (fun a b => a.1 = b.1 ∧ Agree f n a.2 b.2) (test Δ.sigs φ Θ.env (some e) ρ)
      (CSemantics.Scalars.test ψ t σ) := by
  rw [Scalars.test, CSemantics.Scalars.test]
  refine (h.sim calls g inj agree).bind fun ⟨a, ρ'⟩ ⟨v, σ'⟩ ⟨eq, agree'⟩ => ?_
  dsimp only at eq agree' ⊢
  rw [eq, truth_eq, h.etyp]
  exact (Both.refl _).bind fun _ _ same => .some ⟨same, agree'⟩

theorem TypedTest.sim {Θ a t} (h : TypedTest Δ Θ a t) (calls : Calls Δ φ ψ)
    (g : Good f n Θ) (inj : Injective f n) {ρ σ} (agree : Agree f n ρ σ) :
    Both (fun a b => a.1 = b.1 ∧ Agree f n a.2 b.2) (test Δ.sigs φ Θ.env a ρ)
      (CSemantics.Scalars.test ψ t σ) := by
  cases h with
  | always =>
      rw [test, CSemantics.Scalars.test, CSemantics.Scalars.evalExp]
      exact .some ⟨rfl, agree⟩
  | expr h => exact h.test calls g inj agree

theorem Both.effect {Γ : Env} {k : Kind} {a b} (h : Both (Result f n k) a b) :
    Both (fun (a : Env × Store) b => a.1 = Γ ∧ Agree f n a.2 b) (a >>= fun r => Option.some (Γ, r.2))
      (Prod.snd <$> b) := by
  cases h with
  | none => exact .none
  | some r => exact .some ⟨rfl, r.2⟩

/-- An initializer is the assignment that both semantics make of it. -/
theorem TypedName.sim {Θ k s t i} (h : TypedName Δ Θ k s t i) (calls : Calls Δ φ ψ)
    (g : Good f n (Θ.declare k i)) (inj : Injective f n) {ρ σ} (agree : Agree f n ρ σ) :
    ∃ d l, t = .mk (.Sdecl d) l ∧
      Both (fun a b => a.1 = (Θ.declare k i).env ∧ Agree f n a.2 b)
        (declareName Δ.sigs φ k Θ.env ρ s) (CSemantics.Scalars.declare ψ σ d) := by
  have own := g.stamp _ List.mem_cons_self
  have room := g.bound _ List.mem_cons_self
  cases h with
  | plain =>
      refine ⟨_, _, rfl, .some ⟨rfl, ?_⟩⟩
      have := agree.clear inj [Θ.next] (by simpa using room)
      simpa [own, Ctx.env] using this
  | @init _ _ _ e _ j he =>
      refine ⟨_, _, rfl, ?_⟩
      have found : (Θ.declare k i).find i.name = some ⟨i.name, k, Θ.next, i⟩ := by
        simp [Ctx.find, Ctx.declare]
      have assign := (TypedExpr.binary (op := .ASSIGN) (c := k) (r := k)
        (by simp [binaryKinds, binary, place]) (.var found) he).sim calls g inj agree
      rw [declareName, CSemantics.Scalars.declare]
      exact assign.effect

theorem TypedNames.sim {k Θ ns ds Ξ} (h : TypedNames Δ k Θ ns ds Ξ) (calls : Calls Δ φ ψ)
    (g : Good f n Θ) (inj : Injective f n) (at_ : At f Θ.next (stampsList ds))
    (room : Θ.next + ns.length ≤ n) {R : Kind} {m : Nat} {ts : List C.stmt}
    {K : Env × Store → Option Flow}
    (next : ∀ ρ σ, Agree f n ρ σ →
      Runs f n (K (Ξ.env, ρ)) (CSemantics.Scalars.runList ψ (ty R) m σ ts))
    {ρ σ} (agree : Agree f n ρ σ) :
    Runs f n (declareNames Δ.sigs φ k Θ.env ρ ns >>= K)
      (CSemantics.Scalars.runList ψ (ty R) m σ (ds ++ ts)) := by
  induction h generalizing ρ σ with
  | nil => exact next _ _ agree
  | @cons Θ _ _ t _ i _ hn _ ih =>
      have own : stamps t = [i.stamp] := by cases hn <;> simp [stamps, C.decl.id]
      rw [stampsList, own, List.singleton_append, At.head] at at_
      rw [List.length_cons] at room
      have g' := g.declare k i (by omega) at_.1
      obtain ⟨d, l, rfl, step⟩ := hn.sim calls g' inj agree
      rw [declareNames, List.cons_append, CSemantics.Scalars.runList, CSemantics.Scalars.run]
      revert step
      generalize declareName .. = a
      generalize CSemantics.Scalars.declare .. = b
      intro step
      cases step with
      | none => exact .none
      | @some a _ r =>
          obtain ⟨Γ, ρ'⟩ := a
          obtain ⟨rfl, agree'⟩ := r
          exact ih g' at_.2 (by simp only [Ctx.declare]; omega) next agree'

theorem TypedNames.skip {k Θ ns ds Ξ} (h : TypedNames Δ k Θ ns ds Ξ) (R : Kind) (m : Nat)
    (u : CSemantics.Scalars.Target) (σ : CSemantics.Scalars.Store) (ts : List C.stmt) :
    CSemantics.Scalars.resumeList ψ (ty R) m u σ (ds ++ ts) =
      CSemantics.Scalars.resumeList ψ (ty R) m u σ ts := by
  induction h with
  | nil => rfl
  | cons hn _ ih =>
      cases hn <;> simp [CSemantics.Scalars.resumeList, CSemantics.Scalars.holds, ih]

theorem number_selector (k : Kind) (v : Val) :
    Value.number ⟨k, v⟩ = CSemantics.Scalars.selector v (ty k) := by
  cases k <;> cases v <;> rfl

theorem select_eq {w z Θ b b'} (h : TypedStmt Δ (some w) Θ b b') :
    CSemantics.Scalars.select w z b' = (select w z b).map Target.view := by
  have here := h.holds (u := .case w z) (by rintro _ _ ⟨⟩; rfl)
  have other := h.holds (u := .default) (by rintro _ _ ⟨⟩)
  rw [CSemantics.Scalars.select, select]
  simp only [Target.view] at here other
  rw [here, other]
  split
  · rfl
  · split <;> rfl

theorem select_fits {w z b u} (h : select w z b = some u) : Fits (some w) u := by
  rw [select] at h
  split at h
  · cases h; rintro _ _ ⟨⟩; rfl
  · split at h <;> cases h
    rintro _ _ ⟨⟩

theorem single (r : Option CSemantics.Scalars.Flow) (R : Kind) (m : Nat) :
    (r >>= fun o => CSemantics.Scalars.andThen o
      fun σ => CSemantics.Scalars.runList ψ (ty R) m σ []) = r := by
  rcases r with _ | (_ | _ | _ | _ | _) <;> rfl

mutual
  theorem TypedStmt.run {sw Θ s t} (h : TypedStmt Δ sw Θ s t) (calls : Calls Δ φ ψ)
      (g : Good f n Θ) (inj : Injective f n) (at_ : At f Θ.next (stamps t))
      (room : Θ.next + size s ≤ n) (R : Kind) (m : Nat) :
      Alike f n (fun ρ => run Δ.sigs φ R m Θ.env ρ s)
        (fun σ => CSemantics.Scalars.run ψ (ty R) m σ t) := by
    intro ρ σ agree
    dsimp only
    cases h with
    | skip => rw [Scalars.run, CSemantics.Scalars.run]; exact .some (.normal agree)
    | computation h =>
        rw [Scalars.run, CSemantics.Scalars.run]
        exact (h.sim calls g inj agree).bind fun _ _ r => .some (.normal r.2)
    | ret h =>
        rw [Scalars.run, CSemantics.Scalars.run]
        refine (h.sim calls g inj agree).bind fun ⟨a, ρ'⟩ ⟨v, σ'⟩ ⟨eq, _⟩ => ?_
        dsimp only at eq ⊢
        rw [eq, h.etyp]
        exact Both.convert.bind fun a v eq => by subst eq; exact .some (.returned v)
    | stop => rw [Scalars.run, CSemantics.Scalars.run]; exact .some (.broken agree)
    | next => rw [Scalars.run, CSemantics.Scalars.run]; exact .some (.continued agree)
    | goto => rw [Scalars.run, CSemantics.Scalars.run]; exact .some (.jumped agree)
    | label h | «case» _ h | default h =>
        rw [Scalars.run, CSemantics.Scalars.run]
        rw [stamps] at at_
        rw [size] at room
        exact h.run calls g inj at_ room R m ρ σ agree
    | ifThen hc h =>
        rw [Scalars.run, CSemantics.Scalars.run]
        rw [stamps, At.append] at at_
        rw [size] at room
        refine (hc.test calls g inj agree).bind fun ⟨b, ρ'⟩ ⟨c, σ'⟩ ⟨eq, agree'⟩ => ?_
        dsimp only at eq agree' ⊢
        subst eq
        cases b
        · rw [CSemantics.Scalars.run]; exact .some (.normal agree')
        · exact h.run calls g inj at_.1 room R m _ _ agree'
    | ifElse hc ha hb =>
        rw [Scalars.run, CSemantics.Scalars.run]
        rw [stamps, At.append, ha.size] at at_
        rw [size] at room
        refine (hc.test calls g inj agree).bind fun ⟨b, ρ'⟩ ⟨c, σ'⟩ ⟨eq, agree'⟩ => ?_
        dsimp only at eq agree' ⊢
        subst eq
        cases b
        · exact hb.run calls (g.past _) inj at_.2 (by simp only [Ctx.past]; omega) R m _ _ agree'
        · exact ha.run calls g inj at_.1 (by omega) R m _ _ agree'
    | «while» hc h =>
        rw [Scalars.run, CSemantics.Scalars.run]
        rw [stamps] at at_
        rw [size] at room
        exact loop_alike (fun _ _ => hc.test calls g inj) (h.run calls g inj at_ room R m)
          (fun _ _ => .some) m ρ σ agree
    | doWhile hc h =>
        rw [Scalars.run, CSemantics.Scalars.run]
        rw [stamps] at at_
        rw [size] at room
        have body := h.run calls g inj at_ room R m
        exact (body ρ σ agree).bind fun _ _ same => same.again
          (loop_alike (fun _ _ => hc.test calls g inj) body (fun _ _ => .some) m)
    | @«for» _ _ i _ _ _ _ _ b _ _ _ hi hc hj h =>
        rw [stamps] at at_
        have room : Θ.next + size b ≤ n := by cases i <;> simpa [size] using room
        have rest := loop_alike (fun _ _ => hc.sim calls g inj) (h.run calls g inj at_ room R m)
          (fun _ _ => hj.sim calls g inj) m
        rw [CSemantics.Scalars.run]
        cases i with
        | none =>
            cases hi
            rw [Option.map, Scalars.run]
            exact rest ρ σ agree
        | some e =>
            rw [Option.map, Scalars.run]
            exact (hi.sim calls g inj agree).bind rest
    | @forDecl _ _ Ξ ws k ns l' ds c c' j j' b b' l m₁ m₂ m₃ hk hn hc hj h =>
        obtain ⟨len, next, locals, held, _⟩ := hn.static
        rw [stamps, stampsList_append, At.append, len, ← next] at at_
        obtain ⟨own, after⟩ := at_
        rw [stampsList, stampsList, List.append_nil, stamps] at after
        rw [size, width] at room
        have g' := hn.good g own (by omega)
        have same : (List.range' Θ.env.next ns.length).map f =
            CSemantics.Scalars.locals (ds ++ [.mk (.Sfor (.mk .Sskip m₂) c' j' b') m₃]) := by
          change (List.range' Θ.next ns.length).map f = _
          rw [locals, ← len, own]; simp [CSemantics.Scalars.locals]
        have within : ∀ i ∈ List.range' Θ.env.next ns.length, i < n := fun i hi => by
          have := List.mem_range'_1.mp hi
          simp only [Ctx.env] at this
          omega
        rw [Scalars.run, CSemantics.Scalars.run, declare, hk, width]
        refine Both.map (hn.sim calls g inj own (by omega) (K := fun p => loop _ _ _ m p.2)
          (fun ρ σ agree => ?_) (same ▸ agree.clear inj _ within)) fun _ _ flow =>
            flow.leave inj within same fun l => ?_
        · rw [CSemantics.Scalars.runList, single, CSemantics.Scalars.run]
          · exact loop_alike (fun _ _ => hc.sim calls g' inj)
              (h.run calls g' inj after (by omega) R m) (fun _ _ => hj.sim calls g' inj) m _ _ agree
        · rw [held]
          simp [CSemantics.Scalars.holdsList, CSemantics.Scalars.holds,
            ← h.holds (u := .label l) (by rintro _ _ ⟨⟩), Target.view]
    | @switch _ _ e e' k b b' _ _ he h =>
        rw [Scalars.run, CSemantics.Scalars.run]
        rw [stamps] at at_
        rw [size] at room
        refine (he.sim calls g inj agree).bind fun ⟨a, ρ'⟩ ⟨v, σ'⟩ ⟨eq, agree'⟩ => ?_
        dsimp only at eq agree' ⊢
        rw [eq, number_selector, he.etyp]
        have long : ∀ p, CSemantics.Scalars.selector v (ty k) = some p → p.1 = wide k := by
          intro p hp
          cases k <;> cases v <;> cases hp <;> rfl
        cases hs : CSemantics.Scalars.selector v (ty k) with
        | none => exact .none
        | some p =>
            obtain ⟨w, z⟩ := p
            have : w = wide k := long _ hs
            subst this
            simp only [bind, Option.bind_some]
            rw [select_eq h]
            cases chosen : select (wide k) z b with
            | none => exact .some (.normal agree')
            | some u =>
                exact (h.resume calls g inj at_ room (select_fits chosen) R m _ _ agree').map
                  fun _ _ same => same.switched
    | block h =>
        rw [Scalars.run, CSemantics.Scalars.run]
        rw [stamps] at at_
        rw [size] at room
        obtain ⟨own, bound⟩ := h.locals at_
        have within : ∀ i ∈ locals Θ.next _, i < n := fun i hi =>
          Nat.lt_of_lt_of_le (bound i hi) room
        exact (h.run calls g inj at_ room R m _ _ (own ▸ agree.clear inj _ within)).map
          fun _ _ same => same.leave inj within own fun l =>
            h.holds (u := .label l) (by rintro _ _ ⟨⟩)

  theorem TypedList.run {sw Θ ss ts} (h : TypedList Δ sw Θ ss ts) (calls : Calls Δ φ ψ)
      (g : Good f n Θ) (inj : Injective f n) (at_ : At f Θ.next (stampsList ts))
      (room : Θ.next + sizeList ss ≤ n) (R : Kind) (m : Nat) :
      Alike f n (fun ρ => runList Δ.sigs φ R m Θ.env ρ ss)
        (fun σ => CSemantics.Scalars.runList ψ (ty R) m σ ts) := by
    intro ρ σ agree
    dsimp only
    cases h with
    | nil => rw [runList, CSemantics.Scalars.runList]; exact .some (.normal agree)
    | @decl _ _ Ξ ws k ns l ds ss ts hk hn hs =>
        obtain ⟨len, next, _⟩ := hn.static
        rw [stampsList_append, At.append, len, ← next] at at_
        rw [sizeList, size, width] at room
        rw [runList, declare, hk]
        exact hn.sim calls g inj at_.1 (by omega)
          (hs.run calls (hn.good g at_.1 (by omega)) inj at_.2 (by omega) R m) agree
    | cons h hs =>
        rw [stampsList, At.append, h.size] at at_
        rw [sizeList] at room
        rw [runList, CSemantics.Scalars.runList]
        · exact (h.run calls g inj at_.1 (by omega) R m ρ σ agree).bind fun _ _ same =>
            same.andThen (hs.run calls (g.past _) inj at_.2 (by simp only [Ctx.past]; omega) R m)
        · rintro d rfl
          nomatch h

  /-- The target need not lie in the statement. Then both sides fail. -/
  theorem TypedStmt.resume {sw Θ s t} (h : TypedStmt Δ sw Θ s t) (calls : Calls Δ φ ψ)
      (g : Good f n Θ) (inj : Injective f n) (at_ : At f Θ.next (stamps t))
      (room : Θ.next + size s ≤ n) {u} (fits : Fits sw u) (R : Kind) (m : Nat) :
      Alike f n (fun ρ => resume Δ.sigs φ R m u Θ.env ρ s)
        (fun σ => CSemantics.Scalars.resume ψ (ty R) m u.view σ t) := by
    intro ρ σ agree
    dsimp only
    cases h with
    | skip | computation | ret | stop | next | goto =>
        simp only [Scalars.resume, CSemantics.Scalars.resume]; exact .none
    | label h =>
        rw [Scalars.resume, CSemantics.Scalars.resume, hits_label]
        rw [stamps] at at_
        rw [size] at room
        split
        · exact h.run calls g inj at_ room R m ρ σ agree
        · exact h.resume calls g inj at_ room fits R m ρ σ agree
    | «case» v h =>
        rw [Scalars.resume, CSemantics.Scalars.resume, hits_case fits v]
        rw [stamps] at at_
        rw [size] at room
        split
        · exact h.run calls g inj at_ room R m ρ σ agree
        · exact h.resume calls g inj at_ room fits R m ρ σ agree
    | default h =>
        rw [Scalars.resume, CSemantics.Scalars.resume, hits_default]
        rw [stamps] at at_
        rw [size] at room
        split
        · exact h.run calls g inj at_ room R m ρ σ agree
        · exact h.resume calls g inj at_ room fits R m ρ σ agree
    | ifThen hc h =>
        rw [Scalars.resume, CSemantics.Scalars.resume, h.holds fits]
        rw [stamps, At.append] at at_
        rw [size] at room
        split
        · exact h.resume calls g inj at_.1 room fits R m ρ σ agree
        · simp only [CSemantics.Scalars.resume]; exact .none
    | ifElse hc ha hb =>
        rw [Scalars.resume, CSemantics.Scalars.resume, ha.holds fits]
        rw [stamps, At.append, ha.size] at at_
        rw [size] at room
        split
        · exact ha.resume calls g inj at_.1 (by omega) fits R m ρ σ agree
        · exact hb.resume calls (g.past _) inj at_.2 (by simp only [Ctx.past]; omega) fits R m
            ρ σ agree
    | «while» hc h | doWhile hc h =>
        rw [Scalars.resume, CSemantics.Scalars.resume]
        rw [stamps] at at_
        rw [size] at room
        exact (h.resume calls g inj at_ room fits R m ρ σ agree).bind fun _ _ same => same.again
          (loop_alike (fun _ _ => hc.test calls g inj) (h.run calls g inj at_ room R m)
            (fun _ _ => .some) m)
    | @«for» _ _ i _ _ _ _ _ b _ _ _ hi hc hj h =>
        rw [stamps] at at_
        have room : Θ.next + size b ≤ n := by cases i <;> simpa [size] using room
        rw [CSemantics.Scalars.resume]
        have rest := (h.resume calls g inj at_ room fits R m ρ σ agree).bind fun _ _ same =>
          same.again fun ρ σ agree => (hj.sim calls g inj agree).bind
            (loop_alike (fun _ _ => hc.sim calls g inj) (h.run calls g inj at_ room R m)
              (fun _ _ => hj.sim calls g inj) m)
        cases i <;> rw [Option.map, Scalars.resume] <;> first | exact rest | (rintro _ ⟨⟩)
    | @forDecl _ _ Ξ ws k ns l' ds c c' j j' b b' l m₁ m₂ m₃ hk hn hc hj h =>
        obtain ⟨len, next, locals, held, skip⟩ := hn.static
        rw [stamps, stampsList_append, At.append, len, ← next] at at_
        obtain ⟨own, after⟩ := at_
        rw [stampsList, stampsList, List.append_nil, stamps] at after
        rw [size, width] at room
        have g' := hn.good g own (by omega)
        have same : (List.range' Θ.env.next ns.length).map f =
            CSemantics.Scalars.locals (ds ++ [.mk (.Sfor (.mk .Sskip m₂) c' j' b') m₃]) := by
          change (List.range' Θ.next ns.length).map f = _
          rw [locals, ← len, own]; simp [CSemantics.Scalars.locals]
        have within : ∀ i ∈ List.range' Θ.env.next ns.length, i < n := fun i hi => by
          have := List.mem_range'_1.mp hi
          simp only [Ctx.env] at this
          omega
        rw [Scalars.resume, CSemantics.Scalars.resume, skipDecl, hk, width, hn.skip]
        refine Both.map (R := SameFlow f n) ?_ fun _ _ flow =>
          flow.leave inj within same fun l => ?_
        · rw [CSemantics.Scalars.resumeList, single]
          simp only [CSemantics.Scalars.holds, h.holds fits]
          cases holds u b
          · exact .none
          · simp only [guard, ↓reduceIte, bind, Option.bind_some, pure, skip]
            rw [CSemantics.Scalars.resume]
            exact (h.resume calls g' inj after (by omega) fits R m ρ σ agree).bind
              fun _ _ same => same.again fun ρ σ agree => (hj.sim calls g' inj agree).bind
                (loop_alike (fun _ _ => hc.sim calls g' inj)
                  (h.run calls g' inj after (by omega) R m) (fun _ _ => hj.sim calls g' inj) m)
        · rw [held]
          simp [CSemantics.Scalars.holdsList, CSemantics.Scalars.holds,
            ← h.holds (u := .label l) (by rintro _ _ ⟨⟩), Target.view]
    | @switch _ _ e e' k b b' _ _ he h =>
        rw [Scalars.resume, CSemantics.Scalars.resume, deep_view]
        rw [stamps] at at_
        rw [size] at room
        cases d : u.deep
        · exact .none
        · exact (h.resume calls g inj at_ room (fits.deep d) R m ρ σ agree).map
            fun _ _ same => same.switched
    | block h =>
        rw [Scalars.resume, CSemantics.Scalars.resume]
        rw [stamps] at at_
        rw [size] at room
        obtain ⟨own, bound⟩ := h.locals at_
        have within : ∀ i ∈ locals Θ.next _, i < n := fun i hi =>
          Nat.lt_of_lt_of_le (bound i hi) room
        exact (h.resume calls g inj at_ room fits R m _ _ agree).map
          fun _ _ same => same.leave inj within own fun l =>
            h.holds (u := .label l) (by rintro _ _ ⟨⟩)

  theorem TypedList.resume {sw Θ ss ts} (h : TypedList Δ sw Θ ss ts) (calls : Calls Δ φ ψ)
      (g : Good f n Θ) (inj : Injective f n) (at_ : At f Θ.next (stampsList ts))
      (room : Θ.next + sizeList ss ≤ n) {u} (fits : Fits sw u) (R : Kind) (m : Nat) :
      Alike f n (fun ρ => resumeList Δ.sigs φ R m u Θ.env ρ ss)
        (fun σ => CSemantics.Scalars.resumeList ψ (ty R) m u.view σ ts) := by
    intro ρ σ agree
    dsimp only
    cases h with
    | nil => rw [resumeList, CSemantics.Scalars.resumeList]; exact .none
    | @decl _ _ Ξ ws k ns l ds ss ts hk hn hs =>
        obtain ⟨len, next, _, _, skip⟩ := hn.static
        rw [stampsList_append, At.append, len, ← next] at at_
        rw [sizeList, size, width] at room
        rw [resumeList, skipDecl, hk, hn.skip]
        simp only [bind, Option.bind_some, skip]
        exact hs.resume calls (hn.good g at_.1 (by omega)) inj at_.2 (by omega) fits R m _ _ agree
    | cons h hs =>
        rw [stampsList, At.append, h.size] at at_
        rw [sizeList] at room
        have g' := g.past (n := n) (size ‹statement›)
        rw [resumeList, CSemantics.Scalars.resumeList, h.holds fits]
        · split
          · exact (h.resume calls g inj at_.1 (by omega) fits R m ρ σ agree).bind fun _ _ same =>
              same.andThen (hs.run calls (g.past _) inj at_.2 (by simp only [Ctx.past]; omega) R m)
          · exact hs.resume calls (g.past _) inj at_.2 (by simp only [Ctx.past]; omega) fits R m
              ρ σ agree
        · rintro d rfl
          nomatch h
end

end LCC.Cparser.ElabProof.Scalars
