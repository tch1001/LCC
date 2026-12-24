/-
  Expressions inside a running activation. This joins the typed
  evaluation, the order-free rules and the memory of the activation, and
  gives the interface that the statement proofs use.
-/
import LCC.Cfrontend.C2CScalarFrame

namespace LCC.Cfrontend.C2CProof.Scalars
open Cparser Csem Ctypes Csyntax Cop
open Cparser.CSemantics.Scalars hiding Args

/-- No cells are shared between functions. -/
def noCells : Typing := fun _ => none

/-- Calls come back with a result, in every memory and context, and leave
    the memory of the caller alone. -/
def Returns [ExternalCalls] (ge : genv) (Q : fundef → List Val → Val → Prop) : Prop :=
  ∀ fd vs v, Q fd vs v → ∀ r k m, call_cont k = k →
    (∀ m', Grows noCells m m' → Exits ge r (.Returnstate v k m')) →
      Exits ge r (.Callstate fd vs k m)

theorem Realizes.none (σ : Cells) (m : Mem) : Realizes noCells σ m := ⟨nofun, nofun, nofun⟩

theorem arena [ExternalCalls] {ge : genv} {Q : fundef → List Val → Val → Prop} (h : Returns ge Q)
    (e : env) (m₀ : Mem) (r : Int32) :
    Arena ge (cells noCells e) (quiet Q) r (Active noCells e m₀) := by
  refine ⟨quiet_local Q, fun hI hL hv => hI.read hL hv, fun hI hL hw => hI.write hL hw, ?_⟩
  rintro σ m fd vs v σ' X W hI ⟨rfl, rfl, rfl, hq⟩ k hk next
  exact h fd vs v hq r k m hk fun m' hg =>
    next m' (hI.grow hg (Realizes.none _ _) fun _ _ => rfl)

/-- Everything that stays fixed during an activation. -/
structure Ctx where
  F : Names
  Γ : Sigs
  ids : Vars
  loc : Nat → Block
  φ : Oracle
  ge : genv
  e : env
  Q : fundef → List Val → Val → Prop
  m₀ : Mem
  f : function
  R : C.typ
  r : Int32

structure Ctx.Ok [ExternalCalls] (A : Ctx) : Prop where
  setting : Setting A.F A.Γ A.ids A.loc A.φ A.ge A.e (cells noCells A.e) A.Q
  returns : Returns A.ge A.Q
  result : A.f.fn_return = cty A.R
  injective : Function.Injective A.F

variable {A : Ctx} {ρ ρ' : Store} {m m' : Mem} {a : C.exp} {v : Val} {k : cont}

/-- The memory agrees with the typed store. -/
def Ready (A : Ctx) (ρ : Store) (m : Mem) : Prop :=
  ∃ σ, Active noCells A.e A.m₀ σ m ∧ Holds A.ids A.loc ρ σ ∧ Typed A.ids ρ

variable [ExternalCalls]

/-- Every execution from this state of the activation returns A.r. -/
abbrev Goes (A : Ctx) (s : statement) (k : cont) (m : Mem) : Prop :=
  Exits A.ge A.r (.State A.f s k A.e m)

abbrev Computes (A : Ctx) (a : expr) (k : cont) (m : Mem) : Prop :=
  Exits A.ge A.r (.ExprState A.f a k A.e m)

/-- All evaluation orders of an expression lead to its typed value and
    store. -/
theorem exp_exits (ok : A.Ok) (h : expOk A.Γ A.ids a) (hr : Ready A ρ m)
    (he : evalExp A.φ ρ a = some (v, ρ'))
    (next : ∀ m', Has v a.etyp → Ready A ρ' m' → Computes A (.Eval v (cty a.etyp)) k m') :
    Computes A (trE A.F a) k m := by
  obtain ⟨σ, hA, hh, ht⟩ := hr
  obtain ⟨σ', X, W, hd, hh', _, _⟩ := runs_exp ok.setting a h ρ σ v ρ' ht hh he
  have hty := ok.setting.typed h ht he
  refine hd.exits (arena ok.returns A.e A.m₀ A.r) hA fun m' hA' => ?_
  rw [(ok.setting.expr h).ty A.F]
  exact next m' hty.1 ⟨σ', hA', hh', hty.2⟩

theorem test_exits (ok : A.Ok) (h : expOk A.Γ A.ids a) (hr : Ready A ρ m) {b : Bool}
    (he : test A.φ a ρ = some (b, ρ'))
    (next : ∀ m' v ty, bool_val v ty m' = some b → Ready A ρ' m' → Computes A (.Eval v ty) k m') :
    Computes A (trE A.F a) k m := by
  simp only [test, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at he
  obtain ⟨⟨w, ρ₁⟩, hw, c, hc, rfl, rfl⟩ := he
  exact exp_exits ok h hr hw fun m' ht hr' => next m' _ _ (truth_any ht hc m') hr'

omit [ExternalCalls] in
/-- Leaving the activation. -/
theorem Ready.release (h : Ready A ρ m) :
    ∃ m', Mem.free_list m (blocks_of_env A.ge A.e) = some m' ∧ Grows noCells A.m₀ m' := by
  obtain ⟨σ, hA, _⟩ := h
  obtain ⟨m', hf, hg, _⟩ := hA.release A.ge
  exact ⟨m', hf, hg⟩

/-- How execution goes on after a statement, by the way it ended. A jump
    only depends on the enclosing call. -/
def After (A : Ctx) (k : cont) : Flow → Prop
  | .normal ρ => ∀ m, Ready A ρ m → Goes A .Sskip k m
  | .broken ρ => ∀ m, Ready A ρ m → Goes A .Sbreak k m
  | .continued ρ => ∀ m, Ready A ρ m → Goes A .Scontinue k m
  | .returned v => ∀ m, Grows noCells A.m₀ m →
      Exits A.ge A.r (.Returnstate v (call_cont k) m)
  | .jumped l ρ => ∀ m k', call_cont k' = call_cont k → Ready A ρ m → Goes A (.Sgoto (A.F l)) k' m

/-- One deterministic step of a statement. -/
macro "only" : tactic => `(tactic| (intro t z hz; cases hz <;> simp_all [is_call_cont]))

theorem do_exits (ok : A.Ok) (h : expOk A.Γ A.ids a) (hr : Ready A ρ m)
    (he : evalExp A.φ ρ a = some (v, ρ')) (next : ∀ m', Ready A ρ' m' → Goes A .Sskip k m') :
    Goes A (.Sdo (trE A.F a)) k m := by
  refine Exits.of_statement (.step_do_1 ..) (by only) ?_
  exact exp_exits ok h hr he fun m' _ hr' =>
    Exits.value (.step_do_2 ..) (by only) (next m' hr')

theorem return_exits (ok : A.Ok) (h : expOk A.Γ A.ids a) (hr : Ready A ρ m)
    (he : evalExp A.φ ρ a = some (v, ρ')) {w : Val} (hc : convert v a.etyp A.R = some w)
    (next : ∀ m, Grows noCells A.m₀ m → Exits A.ge A.r (.Returnstate w (call_cont k) m)) :
    Goes A (.Sreturn (some (trE A.F a))) k m := by
  refine Exits.of_statement (.step_return_1 ..) (by only) ?_
  refine exp_exits ok h hr he fun m' ht hr' => ?_
  obtain ⟨m'', hf, hg⟩ := hr'.release
  have hcast : sem_cast v (cty a.etyp) A.f.fn_return m' = some w := by
    rw [ok.result]; exact convert_any ht hc m'
  exact Exits.value (.step_return_2 _ _ _ _ _ _ _ _ hcast hf) (by only) (next m'' hg)

end LCC.Cfrontend.C2CProof.Scalars
