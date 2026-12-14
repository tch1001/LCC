/-
  Forward simulation of structured loops with lexical block lifetimes.
  The symbolic code can keep stale values. Successful source evaluations
  never rely on them, since all defined source reads are preserved.
-/
import LCC.Cparser.LoopScopeModel
import LCC.Cparser.TransformLoopDriverProof

namespace LCC.Cparser.LoopProof
open CSemantics CSemantics.Loops

private def Evolves (m : Nat) (f : Nat → Option Exit) (o : Flow) : Prop :=
  ∃ z, Matches o z ∧ ∀ n ≥ m, f n = some z

def Sim (m : Nat) (σ : State) (c : Code) (o : Flow) : Prop :=
  ∃ z, Matches o z ∧ From m σ c z

namespace Sim
variable {m : Nat} {σ : State} {x y : Code} {o p : Flow}

theorem weaken {n : Nat} (h : Sim m σ x o) (hm : m ≤ n) : Sim n σ x o := by
  obtain ⟨z, hz, hs⟩ := h
  exact ⟨z, hz, hs.weaken hm⟩

theorem leave (h : Sim m σ x o) (before : Store) : Sim m σ x (ScopedLoops.leave before o) := by
  obtain ⟨z, hz, hs⟩ := h
  exact ⟨z, hz.leave _, hs⟩

private theorem chain {k : Store → Option Flow} {join : Code → Code → Code}
    (hj : ∀ {u v : Exit}, From m σ x u →
      (∀ τ, u = .normal τ → From m τ y v) →
      ((∀ τ, u ≠ .normal τ) → v = u) → From (m+1) σ (join x y) v)
    (h : Sim m σ x o) (hp : sequence o k = some p)
    (hk : ∀ τ β, Includes (read τ) β → k τ = some p → Sim m β y p) :
    Sim (m+1) σ (join x y) p := by
  obtain ⟨z, hz, hs⟩ := h
  cases hz with
  | @normal ρ α ha =>
    obtain ⟨r, hr, hf⟩ := hk _ _ ha hp
    refine ⟨r, hr, hj hs ?_ ?_⟩
    · rintro _ he
      cases he
      exact hf
    · exact fun hn => False.elim (hn α rfl)
  | broken h =>
    cases hp
    exact ⟨_, .broken h, hj hs (by intros; contradiction) (fun _ => rfl)⟩
  | continued h =>
    cases hp
    exact ⟨_, .continued h, hj hs (by intros; contradiction) (fun _ => rfl)⟩
  | returned v =>
    cases hp
    exact ⟨_, .returned v, hj hs (by intros; contradiction) (fun _ => rfl)⟩

private theorem again {k : Store → Option Flow} (K : Nat → State → Option Exit)
    (h : Sim m σ x o) (hp : repeatFrom o k = some p)
    (hk : ∀ τ β, Includes (read τ) β → k τ = some p →
      Evolves m (fun n => K n β) p) :
    Evolves m (fun n => run n σ x >>= fun z => z.again (K n)) p := by
  obtain ⟨z, hz, hs⟩ := h
  cases hz with
  | normal ha | continued ha =>
    obtain ⟨r, hr, hf⟩ := hk _ _ ha hp
    refine ⟨r, hr, fun n hn => ?_⟩
    simp only [hs n hn]
    exact hf n hn
  | broken ha =>
    cases hp
    refine ⟨_, .normal ha, fun n hn => ?_⟩
    simp only [hs n hn]
    rfl
  | returned v =>
    cases hp
    refine ⟨_, .returned v, fun n hn => ?_⟩
    simp only [hs n hn]
    rfl

private theorem block {n : Nat}
    (ih : ∀ {ρ : Store} {s : C.stmt} {o : Flow} {σ : State}, source s →
      Includes (read ρ) σ → ScopedLoops.run n ρ s = some o →
        Sim (extra s + n) σ (lower s) o)
    {ss : List C.stmt} {ρ : Store} (hs : sourceBlock ss)
    (hi : Includes (read ρ) σ)
    (h : TypedLoops.blockWith (ScopedLoops.run n) ρ ss = some o) :
    Sim (extraBlock ss + (n+1)) σ (lowerBlock ss) o := by
  induction ss generalizing ρ σ o with
  | nil =>
    cases h
    exact ⟨_, .normal hi, From.step (fun _ _ => rfl)⟩
  | cons s ss it =>
    rw [TypedLoops.blockWith] at h
    obtain ⟨p, hp, ho⟩ := Option.bind_eq_some_iff.mp h
    have hx := Bool.and_eq_true _ _ |>.mp hs
    rw [extraBlock, Nat.succ_add]
    exact chain (join := cons) From.join ((ih hx.1 hi hp).weaken (by omega)) ho
      (fun _ _ ht hk => (it hx.2 ht hk).weaken (by omega))

private theorem atom {a : Act} {ρ τ : Store} (hi : Includes (read ρ) σ)
    (ha : a.exec (read ρ) = some (read τ)) :
    Sim (m+1) σ (.atom a) (.normal τ) := by
  obtain ⟨β, hb, hi'⟩ := hi.action ha
  refine ⟨_, .normal hi', From.step ?_⟩
  intro n _
  rw [run, hb]
  rfl

end Sim
/-- Defined lexical executions survive hoisting at the same additive fuel
    bound. The code need not erase a previous iteration's dead locals. -/
theorem scoped_bound {n : Nat} {ρ : Store} {s : C.stmt} {o : Flow} {σ : State}
    (hs : source s) (hi : Includes (read ρ) σ) (h : ScopedLoops.run n ρ s = some o) :
    Sim (extra s + n) σ (lower s) o := by
  induction n generalizing ρ s o σ with
  | zero => contradiction
  | succ n ih =>
    rcases s with ⟨d, l⟩
    cases d <;> try contradiction
    case Sskip =>
      simp [ScopedLoops.run, evalStmt] at h
      subst o
      exact ⟨_, .normal hi, From.step (fun _ _ => rfl)⟩
    case Sbreak =>
      cases h
      exact ⟨_, .broken hi, From.step (fun _ _ => rfl)⟩
    case Scontinue =>
      cases h
      exact ⟨_, .continued hi, From.step (fun _ _ => rfl)⟩
    case Sdecl d =>
      simp only [ScopedLoops.run, evalStmt, Functor.map, Option.map_map, Option.map_eq_some_iff] at h
      obtain ⟨τ, he, rfl⟩ := h
      exact Sim.atom hi (declare_source he)
    case Sdo a =>
      simp only [ScopedLoops.run, evalStmt, Functor.map, Option.map_map, Option.map_eq_some_iff] at h
      obtain ⟨τ, he, rfl⟩ := h
      exact Sim.atom hi (effect_source he)
    case Sreturn a =>
      cases a with
      | none => contradiction
      | some a =>
        simp only [ScopedLoops.run, evalStmt, Functor.map, Option.map_map, Option.map_eq_some_iff] at h
        obtain ⟨v, he, rfl⟩ := h
        rw [← term_eval] at he
        refine ⟨_, .returned v, From.step ?_⟩
        intro m _
        rw [lower, run, hi.term (term a) he]
        rfl
    case Sblock ss =>
      rw [ScopedLoops.run] at h
      obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h
      exact (Sim.block (fun hs hi h => ih hs hi h) hs hi hp).leave ρ
    case Sseq s t =>
      rw [ScopedLoops.run] at h
      obtain ⟨p, hp, ho⟩ := Option.bind_eq_some_iff.mp h
      have hx := Bool.and_eq_true _ _ |>.mp hs
      rw [extra, Nat.add_succ]
      exact Sim.chain (join := Code.seq) From.seq ((ih hx.1 hi hp).weaken (by omega)) ho
        (fun _ _ hu hk => (ih hx.2 hu hk).weaken (by omega))
    case Sif a t f =>
      rw [ScopedLoops.run] at h
      have hx := Bool.and_eq_true _ _ |>.mp hs
      cases he : test ρ a <;> simp [he] at h
      rename_i b
      rw [extra, Nat.add_succ]
      cases b
      · obtain ⟨z, hz, hf⟩ := ih hx.2 hi h
        refine ⟨z, hz, From.step ?_⟩
        intro m hm
        rw [lower, run, hi.test he]
        exact hf m (by omega)
      · obtain ⟨z, hz, ht⟩ := ih hx.1 hi h
        refine ⟨z, hz, From.step ?_⟩
        intro m hm
        rw [lower, run, hi.test he]
        exact ht m (by omega)
    case Swhile a b =>
      rw [ScopedLoops.run] at h
      cases he : test ρ a with
      | none => simp [he] at h
      | some val =>
        cases val with
        | false =>
          simp [he] at h
          subst o
          refine ⟨_, .normal hi, From.step ?_⟩
          intro m _
          rw [lower, run, hi.test he]
          rfl
        | true =>
          simp only [he, bind, Option.bind_some, if_true] at h
          obtain ⟨p, hp, ho⟩ := Option.bind_eq_some_iff.mp h
          let c := Code.wh (term a) (lower b)
          obtain ⟨z, hz, hf⟩ := Sim.again (fun n σ => run n σ c) (ih (s := b) hs hi hp) ho
            (fun _ _ ht hk => ih (s := ⟨.Swhile a b, l⟩) hs ht hk)
          refine ⟨z, hz, From.step ?_⟩
          intro m hm
          rw [lower, run, hi.test he]
          exact hf m hm
    case Sdowhile b a =>
      rw [ScopedLoops.run] at h
      obtain ⟨p, hp, ho⟩ := Option.bind_eq_some_iff.mp h
      let c := Code.post (lower b) (term a)
      let K := fun n σ => do
        if ← (term a).truth σ then run n σ c else some (.normal σ)
      have hk (τ : Store) (β : State) (hu : Includes (read τ) β)
          (ht : (do if ← test τ a then ScopedLoops.run n τ ⟨.Sdowhile b a, l⟩ else some (.normal τ)) = some o) :
          Evolves (extra b + n) (fun m => K m β) o := by
        cases he : test τ a with
        | none => simp [he] at ht
        | some v =>
          cases v with
          | false =>
            simp [he] at ht
            subst o
            exact ⟨_, .normal hu, fun _ _ => by simp [K, hu.test he]⟩
          | true =>
            simp [he] at ht
            obtain ⟨z, hz, hj⟩ := ih (s := ⟨.Sdowhile b a, l⟩) hs hu ht
            exact ⟨z, hz, fun m hm => by simp [K, hu.test he]; exact hj m hm⟩
      obtain ⟨z, hz, hj⟩ := Sim.again K (ih (s := b) hs hi hp) ho hk
      exact ⟨z, hz, From.step hj⟩
    case Sfor i a j b =>
      simp only [source, Bool.and_eq_true] at hs
      rw [ScopedLoops.run] at h
      obtain ⟨τ, hτ, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨α, he₁, hu⟩ := hi.action (clause_source hs.1.1 hτ)
      cases he : test τ a with
      | none => simp [he] at h
      | some v =>
        cases v with
        | false =>
          simp [he] at h
          subst o
          refine ⟨_, .normal hu, From.step ?_⟩
          intro m _
          simp [lower, run, he₁, hu.test he]
        | true =>
          simp only [he, bind, Option.bind_some, if_true] at h
          obtain ⟨p, hp, ho⟩ := Option.bind_eq_some_iff.mp h
          let next : C.stmt := ⟨.Sfor ⟨.Sskip, l⟩ a j b, l⟩
          let K := fun m σ => do run m (← (clause j).exec σ) (lower next)
          have hk (μ : Store) (β : State) (hy : Includes (read μ) β)
              (ht : (do ScopedLoops.run n (← action μ j) next) = some o) :
              Evolves (extra b + n) (fun m => K m β) o := by
            obtain ⟨ν, hν, hr⟩ := Option.bind_eq_some_iff.mp ht
            obtain ⟨γ, hj, hw⟩ := hy.action (clause_source hs.1.2 hν)
            have hn : source next := by simp [next, source, hs.1.2, hs.2]; rfl
            obtain ⟨z, hz, hf⟩ := ih hn hw hr
            exact ⟨z, hz, fun m hm => by simp [K, hj, hf m hm]⟩
          obtain ⟨z, hz, hk⟩ := Sim.again K (ih hs.2 hu hp) ho hk
          refine ⟨z, hz, From.step ?_⟩
          intro m hm
          rw [lower, run, he₁]
          simp only [bind, Option.bind_some, hu.test he, if_true]
          exact hk m hm

/-- Lexically scoped source programs use the very same syntactic
    validation as the original TypedLoops theorem. -/
theorem validate_scoped {p q : C.program} {f : Nat} {v : Int32}
    (hc : validate p q) (h : ScopedLoops.runProgram f p = some v) :
    ∀ n ≥ targetFuel p f, Loops.runProgram n q = some v := by
  unfold validate at hc
  split at hc
  · rename_i ρ s τ t hp hq
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    rw [ScopedLoops.runProgram, observe_iff hp] at h
    have hi : Includes (read ρ) (read τ) := by
      rw [entry_read hp, entry_read hq]
      exact .refl _
    obtain ⟨z, hz, he⟩ := scoped_bound hc.1.1.2 hi h
    cases hz
    rw [hc.2] at he
    rw [targetFuel, hp]
    intro n hn
    rw [target_observe, observe_iff hq]
    obtain ⟨o, hr, ho, _⟩ := target_realizes hc.1.2 (live_slots τ) (he n hn)
    cases o <;> try contradiction
    cases ho
    exact hr
  · contradiction

end LCC.Cparser.LoopProof

namespace LCC.Driver.FrontendHook
open Cparser Cparser.Diagnostics Cparser.CSemantics

theorem TransformTrace.checkLoops_scoped {t : TransformTrace} {p : C.program}
    {f : Nat} {v : Int32} (hc : t.checkLoops p) (hv : ScopedLoops.runProgram f p = some v) :
    ∀ q ∈ [t.unblocked, t.switched, t.packed, t.passed, t.result.program],
      ∀ n ≥ LoopProof.targetFuel p f, Loops.runProgram n q = some v := by
  simp only [TransformTrace.checkLoops, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨hu, hs⟩, hp⟩, ha⟩, hr⟩ := hc
  intro q hq
  apply LoopProof.validate_scoped _ hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> assumption

theorem transformWithDebug_loop_scoped {flags : Clflags} {initial : Cparser.Env.Initial}
    {es : Elab.ElabState} {p : C.program} {ds ds' : DiagState} {out : TransformResult}
    {f : Nat} {v : Int32}
    (hr : transformWithDebug flags initial es p ds = .ok (out, ds'))
    (hc : checkLoopTransforms flags initial es p ds)
    (hv : ScopedLoops.runProgram f p = some v) :
    ∀ n ≥ LoopProof.targetFuel p f, Loops.runProgram n out.program = some v := by
  rw [← traceTransforms_erase] at hr
  unfold checkLoopTransforms at hc
  split at hc
  · rename_i t ds₁ ht
    change Except.map (fun r => (TransformTrace.result r.1, r.2))
      (traceTransforms flags initial es p ds) = .ok (out, ds') at hr
    rw [ht] at hr
    have ho : t.result = out := congrArg Prod.fst (Except.ok.inj hr)
    rw [← ho]
    exact TransformTrace.checkLoops_scoped hc hv _ (by simp)
  · contradiction

end LCC.Driver.FrontendHook
