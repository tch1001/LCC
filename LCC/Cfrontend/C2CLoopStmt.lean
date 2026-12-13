/-
  Continuation semantics for direct C2C proofs with abrupt control flow.
  No target fuel bound is required. The source supplies a finite run.
-/
import LCC.Cfrontend.C2CLoopSemantics
import LCC.Cfrontend.C2CLocalStmt

namespace LCC.Cfrontend.C2CProof.Direct.Loops
open Cparser CSemantics.Loops Csem Ctypes Csyntax Cop

/-- The enclosing control construct supplies the semantics of each exit.
    Return has already released the frame by the time it reaches k. -/
def Next [ExternalCalls] (Γ : Scope) (ge : genv) (f : function) (k : cont)
    (e : env) (r : Int32) : Flow → Prop
  | .normal ρ => ∀ m, Live Γ ρ ge e m → Exits ge r (.State f .Sskip k e m)
  | .broken ρ => ∀ m, Live Γ ρ ge e m → Exits ge r (.State f .Sbreak k e m)
  | .continued ρ => ∀ m, Live Γ ρ ge e m → Exits ge r (.State f .Scontinue k e m)
  | .returned v => ∀ m, Exits ge r (.Returnstate (.Vint v) (call_cont k) m)

structure Compiled (Γ : Scope) (s : C.stmt) (u : statement) (last : C.location) : Prop where
  convert : ∀ env st d, Named Γ st →
    C2C.convertStmt env s st d = .ok ((u, { st with currentLocation := last }), d)
  exits : ∀ [ExternalCalls] {n ρ ge e m o}, Live Γ ρ ge e m → run n ρ s = some o →
    ∀ f, f.fn_return = type_int32s → ∀ k r, Next Γ ge f k e r o →
      Exits ge r (.State f u k e m)

variable {Γ : Scope} {a : C.exp} {x : expr} {s t : C.stmt} {u v : statement}
  {l l' : C.location} {ρ : CSemantics.Store} {ge : genv} {e : env} {m : Mem}

theorem test_target {b : Bool} (ha : LocalExpr Γ a x) (hm : Live Γ ρ ge e m)
    (h : test ρ a = some b) :
    ∃ v, evalPure ge e m x = some v ∧ bool_val v (typeof x) m = some b := by
  obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨_, ha.eval hm.reads hv ge, by rw [ha.ty]; exact bool_int v m⟩

theorem Compiled.ofLocal (hs : LocalStmt Γ s u l)
    (h : ∀ n ρ, run (n+1) ρ s = (CSemantics.evalStmt ρ s).map liftOutcome) :
    Compiled Γ s u l := by
  refine ⟨hs.convert, ?_⟩
  intro _ n ρ ge e m o hm he f hf k r next
  cases n with
  | zero => contradiction
  | succ n =>
    rw [h] at he
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp he
    obtain ⟨w', hw', hrel⟩ := hs.eval hm hw f hf
    refine evalStmt_exits hw' ?_
    cases hrel with
    | normal hm' => exact next _ hm'
    | returned => exact next _

theorem Compiled.stop (loc : C.location) : Compiled Γ (.mk .Sbreak loc) .Sbreak loc := by
  constructor
  · intro env st d hn
    rw [C2C.convertStmt]
    rfl
  · intro _ n ρ ge e m o hm he f hf k r next
    cases n
    · contradiction
    rw [run] at he
    cases he
    exact next _ hm

theorem Compiled.cont (loc : C.location) :
    Compiled Γ (.mk .Scontinue loc) .Scontinue loc := by
  constructor
  · intro env st d hn
    rw [C2C.convertStmt]
    rfl
  · intro _ n ρ ge e m o hm he f hf k r next
    cases n
    · contradiction
    rw [run] at he
    cases he
    exact next _ hm

theorem Compiled.seq (loc : C.location) (hs : Compiled Γ s u l) (ht : Compiled Γ t v l') :
    Compiled Γ (.mk (.Sseq s t) loc) (.Ssequence u v) l' := by
  constructor
  · intro env st d hn
    rw [C2C.convertStmt]
    change (do
      let u ← C2C.convertStmt env s
      let v ← C2C.convertStmt env t
      pure (statement.Ssequence u v)) { st with currentLocation := loc } d = _
    rw [bind_ok (hs.convert env _ d (hn.atLoc loc)),
      bind_ok (ht.convert env _ d ((hn.atLoc loc).atLoc l))]
    rfl
  · intro _ n ρ ge e m o hm he f hf k r next
    cases n
    · contradiction
    rw [run] at he
    simp only [bind, Option.bind_eq_some_iff] at he
    obtain ⟨w, hw, he⟩ := he
    refine Exits.of_statement (.step_seq ..) ?_ (hs.exits hm hw f hf (.Kseq v k) r ?_)
    · intro t z hz
      cases hz <;> simp_all
    cases w with
    | normal σ =>
      intro m' hm'
      refine Exits.of_statement (.step_skip_seq ..) ?_ (ht.exits hm' he f hf k r next)
      intro t z hz
      cases hz <;> simp_all [is_call_cont]
    | broken σ =>
      cases he
      intro m' hm'
      refine Exits.of_statement (.step_break_seq ..) ?_ (next _ hm')
      intro t z hz
      cases hz <;> simp_all
    | continued σ =>
      cases he
      intro m' hm'
      refine Exits.of_statement (.step_continue_seq ..) ?_ (next _ hm')
      intro t z hz
      cases hz <;> simp_all
    | returned w => cases he; exact next

theorem Compiled.branch (loc : C.location) (ha : LocalExpr Γ a x)
    (hs : Compiled Γ s u l) (ht : Compiled Γ t v l') :
    Compiled Γ (.mk (.Sif a s t) loc) (.Sifthenelse x u v) l := by
  constructor
  · intro env st d hn
    rw [C2C.convertStmt]
    change (do
      let x ← C2C.convertExpr env a
      let v ← C2C.convertStmt env t
      let u ← C2C.convertStmt env s
      C2C.swrap (Ctyping.sifthenelse x u v)) { st with currentLocation := loc } d = _
    rw [bind_ok (ha.convert env _ d (hn.atLoc loc)),
      bind_ok (ht.convert env _ d (hn.atLoc loc)),
      bind_ok (hs.convert env _ d ((hn.atLoc loc).atLoc l'))]
    unfold Ctyping.sifthenelse
    rw [ha.rval, ha.ty]
    rfl
  · intro _ n ρ ge e m o hm he f hf k r next
    cases n
    · contradiction
    rw [run] at he
    simp only [bind, Option.bind_eq_some_iff] at he
    obtain ⟨b, hb, he⟩ := he
    obtain ⟨w, hw, hbool⟩ := test_target ha hm hb
    refine Exits.of_statement (.step_ifthenelse_1 ..) ?_ (evalPure_exits hw ?_)
    · intro t z hz
      cases hz <;> simp_all
    refine Exits.value (.step_ifthenelse_2 _ _ _ _ _ _ _ _ _ hbool) ?_ ?_
    · intro t z hz
      cases hz <;> simp_all
    cases b
    · exact ht.exits hm he f hf k r next
    · exact hs.exits hm he f hf k r next

end LCC.Cfrontend.C2CProof.Direct.Loops
