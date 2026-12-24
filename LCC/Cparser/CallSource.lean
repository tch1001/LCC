/-
  A defined run of a function body is reproduced by its symbolic tree.
  The tree may keep slots that a block has already dropped, and it may use
  a call function with more results than the one of the source.
-/
import LCC.Cparser.CallCode

namespace LCC.Cparser.CSemantics.Calls.Proof
open Loops (Flow sequence repeatFrom liftOutcome)
open LoopProof (State Exit put Includes Matches)

variable {φ ψ : Oracle}

section
variable (hφ : φ.Le ψ)
include hφ

theorem term_refine {ρ : Store} {β : State} (hi : Includes (read ρ) β) {a : C.exp} {v : Int32}
    (h : evalExp φ (read ρ) a = some v) : (term a).eval ψ β = some v := by
  rw [term_eval]
  exact (evalExp_args_mono hφ hi).1 _ _ h

theorem test_refine {ρ : Store} {β : State} (hi : Includes (read ρ) β) {a : C.exp} {b : Bool}
    (h : test φ ρ a = some b) : (term a).truth ψ β = some b := by
  obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [Term.truth, term_refine hφ hi hv]
  rfl

theorem effect_refine {ρ τ : Store} {β : State} (hi : Includes (read ρ) β) {e : C.exp}
    (h : execExp φ ρ e = some τ) :
    ∃ β', (effect e).exec ψ β = some β' ∧ Includes (read τ) β' := by
  unfold execExp at h
  unfold effect
  generalize lowerEffect e = a at *
  revert h
  unfold execCore
  split <;> intro h
  · obtain ⟨v, hv, hw⟩ := Option.bind_eq_some_iff.mp h
    unfold write at hw
    split at hw
    · cases hw
      refine ⟨_, by rw [core, Act.exec, term_refine hφ hi hv]; rfl, ?_⟩
      rw [LoopProof.read_write]
      exact hi.put _ _
    · contradiction
  · obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    refine ⟨β, ?_, hi⟩
    rw [core]
    · rw [Act.exec, term_refine hφ hi hv]
      rfl
    · assumption

theorem declare_refine {ρ τ : Store} {β : State} (hi : Includes (read ρ) β) {d : C.decl}
    (h : declare φ ρ d = some τ) :
    ∃ β', (initializer d).exec ψ β = some β' ∧ Includes (read τ) β' := by
  unfold declare guard at h
  split at h
  · rename_i id init
    split at h
    · rename_i hf
      have hn := Option.isNone_iff_eq_none.mp hf
      rcases init with _ | (e | _ | _ | _)
      · cases h
        exact ⟨β, rfl, by rwa [LoopProof.read_empty hn]⟩
      · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨w, hw, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp hw
        cases h
        refine ⟨_, by rw [initializer, Act.exec, term_refine hφ hi hv]; rfl, ?_⟩
        rw [LoopProof.read_write]
        exact hi.put _ _
      all_goals simp at h
    · contradiction
  · contradiction

theorem action_refine {ρ τ : Store} {β : State} (hi : Includes (read ρ) β) {s : C.stmt}
    (h : action φ ρ s = some τ) :
    ∃ β', (clause s).exec ψ β = some β' ∧ Includes (read τ) β' := by
  unfold action at h
  split at h
  · cases h; exact ⟨β, rfl, hi⟩
  · exact effect_refine hφ hi h
  · contradiction

theorem arm_refine {ops : List SwitchOp} {ρ : Store} {β : State} {o : Outcome}
    (hi : Includes (read ρ) β) (h : runArm φ ρ ops = some o) :
    ∃ z, runOps ψ β (ops.map lowerOp) = some z ∧ Matches (liftOutcome o) z := by
  induction ops generalizing ρ β with
  | nil => cases h; exact ⟨_, rfl, .normal hi⟩
  | cons op ops ih =>
    cases op with
    | stop => cases h; exact ⟨_, rfl, .normal hi⟩
    | caseOf | fallback => exact ih hi h
    | ret e =>
      obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨_, by rw [List.map_cons, lowerOp, runOps, term_refine hφ hi hv]; rfl, .returned _⟩
    | effect e =>
      obtain ⟨τ, ht, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨β', hb, hi'⟩ := effect_refine hφ hi ht
      obtain ⟨z, hz, hm⟩ := ih hi' h
      exact ⟨z, by rw [List.map_cons, lowerOp, runOps, hb]; exact hz, hm⟩

end

/-- The symbolic tree has a given exit at every budget from `k` on. -/
def From (ψ : Oracle) (k : Nat) (σ : State) (c : Code) (o : Exit) : Prop :=
  ∀ n ≥ k, run ψ n σ c = some o

namespace From
variable {k : Nat} {σ : State} {o p : Exit} {x y : Code}

theorem weaken {j : Nat} (h : From ψ k σ x o) (hk : k ≤ j) : From ψ j σ x o :=
  fun n hn => h n (Nat.le_trans hk hn)

theorem step (h : ∀ n ≥ k, run ψ (n+1) σ x = some o) : From ψ (k+1) σ x o := by
  rintro (_ | n) hn
  · omega
  exact h n (by omega)

theorem seq (h : From ψ k σ x o)
    (hy : ∀ τ, o = .normal τ → From ψ k τ y p)
    (hx : (∀ τ, o ≠ .normal τ) → p = o) : From ψ (k+1) σ (.seq x y) p := by
  apply step
  intro n hn
  rw [run, h n hn]
  cases o with
  | normal τ => exact hy τ rfl n hn
  | _ => rw [hx (by simp)]; rfl

theorem skip (h : From ψ k σ (.atom .skip) o) : o = .normal σ :=
  (Option.some.inj (h (k+1) (by omega))).symm

theorem join (h : From ψ k σ x o)
    (hy : ∀ τ, o = .normal τ → From ψ k τ y p)
    (hx : (∀ τ, o ≠ .normal τ) → p = o) : From ψ (k+1) σ (cons x y) p := by
  unfold cons
  split
  · exact (hy _ h.skip).weaken (Nat.le_succ _)
  · suffices p = o by rw [this]; exact h.weaken (Nat.le_succ _)
    cases o with
    | normal τ => exact (hy τ rfl).skip
    | _ => exact hx (by simp)
  · exact h.seq hy hx

end From

private def Evolves (m : Nat) (f : Nat → Option Exit) (o : Flow) : Prop :=
  ∃ z, Matches o z ∧ ∀ n ≥ m, f n = some z

def Sim (ψ : Oracle) (m : Nat) (σ : State) (c : Code) (o : Flow) : Prop :=
  ∃ z, Matches o z ∧ From ψ m σ c z

namespace Sim
variable {m : Nat} {σ : State} {x y : Code} {o p : Flow}

theorem weaken {n : Nat} (h : Sim ψ m σ x o) (hm : m ≤ n) : Sim ψ n σ x o := by
  obtain ⟨z, hz, hs⟩ := h
  exact ⟨z, hz, hs.weaken hm⟩

theorem leave (h : Sim ψ m σ x o) (before : Store) :
    Sim ψ m σ x (ScopedLoops.leave before o) := by
  obtain ⟨z, hz, hs⟩ := h
  exact ⟨z, hz.leave _, hs⟩

private theorem chain {k : Store → Option Flow} {join : Code → Code → Code}
    (hj : ∀ {u v : Exit}, From ψ m σ x u →
      (∀ τ, u = .normal τ → From ψ m τ y v) →
      ((∀ τ, u ≠ .normal τ) → v = u) → From ψ (m+1) σ (join x y) v)
    (h : Sim ψ m σ x o) (hp : sequence o k = some p)
    (hk : ∀ τ β, Includes (read τ) β → k τ = some p → Sim ψ m β y p) :
    Sim ψ (m+1) σ (join x y) p := by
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
    (h : Sim ψ m σ x o) (hp : repeatFrom o k = some p)
    (hk : ∀ τ β, Includes (read τ) β → k τ = some p →
      Evolves m (fun n => K n β) p) :
    Evolves m (fun n => run ψ n σ x >>= fun z => z.again (K n)) p := by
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
    (ih : ∀ {ρ : Store} {s : C.stmt} {o : Flow} {σ : State},
      Includes (read ρ) σ → Calls.run φ n ρ s = some o → Sim ψ (extra s + n) σ (lower s) o)
    {ss : List C.stmt} {ρ : Store} (hi : Includes (read ρ) σ)
    (h : TypedLoops.blockWith (Calls.run φ n) ρ ss = some o) :
    Sim ψ (extraBlock ss + (n+1)) σ (lowerBlock ss) o := by
  induction ss generalizing ρ σ o with
  | nil =>
    cases h
    exact ⟨_, .normal hi, From.step (fun _ _ => rfl)⟩
  | cons s ss it =>
    obtain ⟨p, hp, ho⟩ := Option.bind_eq_some_iff.mp h
    rw [extraBlock, Nat.succ_add]
    exact chain (join := cons) From.join ((ih hi hp).weaken (by omega)) ho
      (fun _ _ ht hk => (it ht hk).weaken (by omega))

private theorem atom {a : Act} {β : State} {τ : Store} (ha : a.exec ψ σ = some β)
    (hi : Includes (read τ) β) : Sim ψ (m+1) σ (.atom a) (.normal τ) :=
  ⟨_, .normal hi, From.step (fun _ _ => by rw [run, ha]; rfl)⟩

end Sim

/-- Every defined run of a statement converges in the symbolic tree at an
    additive budget. The source needs no separate grammar premise, since
    statements outside the fragment have no run. -/
theorem source_sim (hφ : φ.Le ψ) {n : Nat} {ρ : Store} {s : C.stmt} {o : Flow} {σ : State}
    (hi : Includes (read ρ) σ) (h : Calls.run φ n ρ s = some o) :
    Sim ψ (extra s + n) σ (lower s) o := by
  induction n generalizing ρ s o σ with
  | zero => contradiction
  | succ n ih =>
    rcases s with ⟨d, l⟩
    cases d
    case Sreturn a =>
      cases a with
      | none => simp [Calls.run] at h
      | some a =>
        rw [Calls.run] at h
        obtain ⟨v, he, rfl⟩ := Option.map_eq_some_iff.mp h
        refine ⟨_, .returned v, From.step (k := n) ?_ |>.weaken (by omega)⟩
        intro m _
        rw [lower, run, term_refine hφ hi he]
        rfl
    all_goals simp only [Calls.run] at h <;> try contradiction
    case Sskip =>
      cases h
      exact ⟨_, .normal hi, From.step (fun _ _ => rfl)⟩
    case Sbreak =>
      cases h
      exact ⟨_, .broken hi, From.step (fun _ _ => rfl)⟩
    case Scontinue =>
      cases h
      exact ⟨_, .continued hi, From.step (fun _ _ => rfl)⟩
    case Sdecl d =>
      obtain ⟨τ, he, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨β, hb, hi'⟩ := declare_refine hφ hi he
      exact Sim.atom hb hi'
    case Sdo a =>
      obtain ⟨τ, he, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨β, hb, hi'⟩ := effect_refine hφ hi he
      exact Sim.atom hb hi'
    case Sswitch a body =>
      obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.mp hw
      obtain ⟨ops, ho, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨z, hz, hm⟩ := arm_refine hφ hi h
      refine ⟨z, hm, From.step (k := n) ?_ |>.weaken (by omega)⟩
      intro m _
      rw [lower, ho]
      simp only
      rw [run, term_refine hφ hi hv]
      simp only [bind, Option.bind_some, defaultOps_map, selectOps_map]
      exact hz
    case Sblock ss =>
      obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h
      exact (Sim.block ih hi hp).leave ρ
    case Sseq s t =>
      obtain ⟨p, hp, ho⟩ := Option.bind_eq_some_iff.mp h
      rw [extra, Nat.add_succ]
      exact Sim.chain (join := Code.seq) From.seq ((ih hi hp).weaken (by omega)) ho
        (fun _ _ hu hk => (ih hu hk).weaken (by omega))
    case Sif a t f =>
      obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
      rw [extra, Nat.add_succ]
      cases b
      · obtain ⟨z, hz, hf⟩ := ih hi h
        refine ⟨z, hz, From.step ?_⟩
        intro m hm
        rw [lower, run, test_refine hφ hi hb]
        exact hf m (by omega)
      · obtain ⟨z, hz, ht⟩ := ih hi h
        refine ⟨z, hz, From.step ?_⟩
        intro m hm
        rw [lower, run, test_refine hφ hi hb]
        exact ht m (by omega)
    case Swhile a b =>
      obtain ⟨val, he, h⟩ := Option.bind_eq_some_iff.mp h
      cases val with
      | false =>
        cases h
        refine ⟨_, .normal hi, From.step ?_⟩
        intro m _
        rw [lower, run, test_refine hφ hi he]
        rfl
      | true =>
        obtain ⟨p, hp, ho⟩ := Option.bind_eq_some_iff.mp h
        let c := Code.wh (term a) (lower b)
        obtain ⟨z, hz, hf⟩ := Sim.again (fun n σ => run ψ n σ c) (ih (s := b) hi hp) ho
          (fun _ _ ht hk => ih (s := ⟨.Swhile a b, l⟩) ht hk)
        refine ⟨z, hz, From.step ?_⟩
        intro m hm
        rw [lower, run, test_refine hφ hi he]
        exact hf m hm
    case Sdowhile b a =>
      obtain ⟨p, hp, ho⟩ := Option.bind_eq_some_iff.mp h
      let c := Code.post (lower b) (term a)
      let K := fun n σ => do
        if ← (term a).truth ψ σ then run ψ n σ c else some (.normal σ)
      have hk (τ : Store) (β : State) (hu : Includes (read τ) β)
          (ht : (do if ← test φ τ a then Calls.run φ n τ ⟨.Sdowhile b a, l⟩ else some (.normal τ)) = some o) :
          Evolves (extra b + n) (fun m => K m β) o := by
        obtain ⟨v, he, ht⟩ := Option.bind_eq_some_iff.mp ht
        cases v with
        | false =>
          cases ht
          exact ⟨_, .normal hu, fun _ _ => by simp [K, test_refine hφ hu he]⟩
        | true =>
          obtain ⟨z, hz, hj⟩ := ih (s := ⟨.Sdowhile b a, l⟩) hu ht
          exact ⟨z, hz, fun m hm => by simp [K, test_refine hφ hu he]; exact hj m hm⟩
      obtain ⟨z, hz, hj⟩ := Sim.again K (ih (s := b) hi hp) ho hk
      exact ⟨z, hz, From.step hj⟩
    case Sfor i a j b =>
      obtain ⟨τ, hτ, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨α, he₁, hu⟩ := action_refine hφ hi hτ
      obtain ⟨v, he, h⟩ := Option.bind_eq_some_iff.mp h
      cases v with
      | false =>
        cases h
        refine ⟨_, .normal hu, From.step ?_⟩
        intro m _
        simp [lower, run, he₁, test_refine hφ hu he]
      | true =>
        obtain ⟨p, hp, ho⟩ := Option.bind_eq_some_iff.mp h
        let next : C.stmt := ⟨.Sfor ⟨.Sskip, l⟩ a j b, l⟩
        let K := fun m σ => do run ψ m (← (clause j).exec ψ σ) (lower next)
        have hk (μ : Store) (β : State) (hy : Includes (read μ) β)
            (ht : (do Calls.run φ n (← action φ μ j) next) = some o) :
            Evolves (extra b + n) (fun m => K m β) o := by
          obtain ⟨ν, hν, hr⟩ := Option.bind_eq_some_iff.mp ht
          obtain ⟨γ, hj, hw⟩ := action_refine hφ hy hν
          obtain ⟨z, hz, hf⟩ := ih (s := next) hw hr
          exact ⟨z, hz, fun m hm => by simp [K, hj]; exact hf m hm⟩
        obtain ⟨z, hz, hk⟩ := Sim.again K (ih hu hp) ho hk
        refine ⟨z, hz, From.step ?_⟩
        intro m hm
        rw [lower, run, he₁]
        simp only [bind, Option.bind_some, test_refine hφ hu he, if_true]
        exact hk m hm

end LCC.Cparser.CSemantics.Calls.Proof
