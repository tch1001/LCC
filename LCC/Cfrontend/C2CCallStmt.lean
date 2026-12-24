/-
  Statements of an activation. The continuation of each statement gets a
  frame which still belongs to this activation. A return releases the
  frame and leaves every block of the caller as it was.
-/
import LCC.Cfrontend.C2CCallAction
import LCC.Cfrontend.C2CLocalSwitch

namespace LCC.Cfrontend.C2CProof.Calls
open Cparser Cparser.CSemantics Ctypes Csyntax Cop Csem Direct C2C.Proof
open Cparser.CSemantics.Loops (Flow liftOutcome)
open Cparser.CSemantics.Calls hiding intTy

/-- What the surrounding constructs do with each exit of a statement. -/
def Next [ExternalCalls] (Γ : Scope) (ge : genv) (f : function) (k : cont) (e : env) (m₀ : Mem)
    (r : Int32) : Flow → Prop
  | .normal ρ => ∀ m, Active Γ ρ e m₀ m → Exits ge r (.State f .Sskip k e m)
  | .broken ρ => ∀ m, Active Γ ρ e m₀ m → Exits ge r (.State f .Sbreak k e m)
  | .continued ρ => ∀ m, Active Γ ρ e m₀ m → Exits ge r (.State f .Scontinue k e m)
  | .returned v => ∀ m, Grows m₀ m → Exits ge r (.Returnstate (.Vint v) (call_cont k) m)

structure CallStmt (Γ Φ : Scope) (S : Sigs) (s : C.stmt) (u : statement) : Prop where
  convert : ∀ env, Conv Γ Φ (C2C.convertStmt env s) u
  exits : ∀ [ExternalCalls] {φ n ρ ge e R m₀ m o}, World S Φ φ ge e R → Active Γ ρ e m₀ m →
    Calls.run φ n ρ s = some o → ∀ f, f.fn_return = type_int32s → ∀ k r,
      Next Γ ge f k e m₀ r o → Exits ge r (.State f u k e m)

variable {Γ Φ : Scope} {S : Sigs} {a : C.exp} {x : expr} {s t : C.stmt} {u v : statement}

/-- `convertStmt` first records the location of the statement. -/
theorem Conv.stmt {α : Type} {c c' : C2C.C2CM α} {y : α} (loc : C.location)
    (he : ∀ st d, c' st d = c { st with currentLocation := loc } d) (h : Conv Γ Φ c y) :
    Conv Γ Φ c' y := fun st d hr => by
  rw [he]
  exact Conv.at loc h st d hr

section
variable [ExternalCalls] {φ : Oracle} {ρ σ : Store} {ge : genv} {e : env} {R : Results}
  {m₀ m : Mem} {f : function} {k : cont} {r w : Int32}

theorem effect_exits (ha : CallEffect Γ Φ S a x) (hw : World S Φ φ ge e R)
    (h : Active Γ ρ e m₀ m) (he : Calls.execExp φ ρ a = some σ)
    (next : ∀ m', Active Γ σ e m₀ m' → Exits ge r (.State f .Sskip k e m')) :
    Exits ge r (.State f (.Sdo x) k e m) := by
  refine Exits.of_statement (.step_do_1 ..) ?_ (ha.run hw h he f (.Kdo k) r fun m' w h' => ?_)
  · intro t z hz
    cases hz <;> simp_all
  refine Exits.value (.step_do_2 ..) ?_ (next m' h')
  intro t z hz
  cases hz <;> simp_all

theorem return_exits (ha : CallExpr Γ Φ S a x) (hw : World S Φ φ ge e R)
    (h : Active Γ ρ e m₀ m) (hv : Calls.evalExp φ (read ρ) a = some w)
    (hf : f.fn_return = type_int32s)
    (next : ∀ m', Grows m₀ m' → Exits ge r (.Returnstate (.Vint w) (call_cont k) m')) :
    Exits ge r (.State f (.Sreturn (some x)) k e m) := by
  refine Exits.of_statement (.step_return_1 ..) ?_ (ha.exits hw h hv fun m' h' => ?_)
  · intro t z hz
    cases hz <;> simp_all
  obtain ⟨m'', hfree, hg⟩ := h'.owned.release ge
  have hc : sem_cast (.Vint w) type_int32s f.fn_return m' = some (.Vint w) := by rw [hf]; rfl
  refine Exits.value (.step_return_2 _ _ _ _ _ _ _ _ hc hfree) ?_ (next m'' hg)
  intro t z hz
  cases hz <;> simp_all

theorem test_exits (ha : CallExpr Γ Φ S a x) (hw : World S Φ φ ge e R)
    (h : Active Γ ρ e m₀ m) {b : Bool} (hb : Calls.test φ ρ a = some b)
    (next : ∀ v ty m', bool_val v ty m' = some b → Active Γ ρ e m₀ m' →
      Exits ge r (.ExprState f (.Eval v ty) k e m')) :
    Exits ge r (.ExprState f x k e m) := by
  obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp hb
  exact ha.exits hw h hv fun m' h' => next _ _ m' (bool_int v m') h'

end

theorem CallStmt.skip (loc : C.location) : CallStmt Γ Φ S (.mk .Sskip loc) .Sskip := by
  refine ⟨fun env => .stmt loc (fun st d => by rw [C2C.convertStmt]; rfl) (.pure _), ?_⟩
  intro _ φ n ρ ge e R m₀ m o hw h he f hf k r next
  cases n
  · contradiction
  rw [Calls.run] at he
  cases he
  exact next m h

theorem CallStmt.stop (loc : C.location) : CallStmt Γ Φ S (.mk .Sbreak loc) .Sbreak := by
  refine ⟨fun env => .stmt loc (fun st d => by rw [C2C.convertStmt]; rfl) (.pure _), ?_⟩
  intro _ φ n ρ ge e R m₀ m o hw h he f hf k r next
  cases n
  · contradiction
  rw [Calls.run] at he
  cases he
  exact next m h

theorem CallStmt.cont (loc : C.location) : CallStmt Γ Φ S (.mk .Scontinue loc) .Scontinue := by
  refine ⟨fun env => .stmt loc (fun st d => by rw [C2C.convertStmt]; rfl) (.pure _), ?_⟩
  intro _ φ n ρ ge e R m₀ m o hw h he f hf k r next
  cases n
  · contradiction
  rw [Calls.run] at he
  cases he
  exact next m h

theorem effect_convert (loc : C.location) (ha : CallEffect Γ Φ S a x) (env : Env.t) :
    Conv Γ Φ (C2C.convertStmt env (.mk (.Sdo a) loc)) (.Sdo x) := by
  refine .stmt loc (c := C2C.convertExpr env a >>= fun y => C2C.swrap (Ctyping.sdo y))
    (fun st d => by rw [C2C.convertStmt]; rfl)
    (.bind (ha.convert env) (.neutral fun st d _ => ?_))
  unfold Ctyping.sdo
  rw [ha.rval]
  rfl

theorem return_convert (loc : C.location) (ha : CallExpr Γ Φ S a x) (env : Env.t) :
    Conv Γ Φ (C2C.convertStmt env (.mk (.Sreturn (some a)) loc)) (.Sreturn (some x)) :=
  .stmt loc (c := C2C.convertExpr env a >>= fun y => pure (statement.Sreturn (some y)))
    (fun st d => by rw [C2C.convertStmt]; rfl) (.bind (ha.convert env) (.pure _))

theorem seq_convert (loc : C.location) {env : Env.t} (hs : Conv Γ Φ (C2C.convertStmt env s) u)
    (ht : Conv Γ Φ (C2C.convertStmt env t) v) :
    Conv Γ Φ (C2C.convertStmt env (.mk (.Sseq s t) loc)) (.Ssequence u v) :=
  .stmt loc (c := do
      let u ← C2C.convertStmt env s
      let v ← C2C.convertStmt env t
      pure (statement.Ssequence u v))
    (fun st d => by rw [C2C.convertStmt]; rfl) (.bind hs (.bind ht (.pure _)))

theorem CallStmt.effect (loc : C.location) (ha : CallEffect Γ Φ S a x) :
    CallStmt Γ Φ S (.mk (.Sdo a) loc) (.Sdo x) := by
  refine ⟨effect_convert loc ha, ?_⟩
  intro _ φ n ρ ge e R m₀ m o hw h he f hf k r next
  cases n
  · contradiction
  rw [Calls.run] at he
  obtain ⟨σ, hs, rfl⟩ := Option.map_eq_some_iff.mp he
  exact effect_exits ha hw h hs next

theorem CallStmt.ret (loc : C.location) (ha : CallExpr Γ Φ S a x) :
    CallStmt Γ Φ S (.mk (.Sreturn (some a)) loc) (.Sreturn (some x)) := by
  refine ⟨return_convert loc ha, ?_⟩
  intro _ φ n ρ ge e R m₀ m o hw h he f hf k r next
  cases n
  · contradiction
  rw [Calls.run] at he
  obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp he
  exact return_exits ha hw h hv hf next

theorem CallStmt.seq (loc : C.location) (hs : CallStmt Γ Φ S s u) (ht : CallStmt Γ Φ S t v) :
    CallStmt Γ Φ S (.mk (.Sseq s t) loc) (.Ssequence u v) := by
  refine ⟨fun env => seq_convert loc (hs.convert env) (ht.convert env), ?_⟩
  intro _ φ n ρ ge e R m₀ m o hw h he f hf k r next
  cases n
  · contradiction
  rw [Calls.run] at he
  simp only [bind, Option.bind_eq_some_iff] at he
  obtain ⟨w, hv, he⟩ := he
  refine Exits.of_statement (.step_seq ..) ?_ (hs.exits hw h hv f hf (.Kseq v k) r ?_)
  · intro t z hz
    cases hz <;> simp_all
  cases w with
  | normal σ =>
    intro m' h'
    refine Exits.of_statement (.step_skip_seq ..) ?_ (ht.exits hw h' he f hf k r next)
    intro t z hz
    cases hz <;> simp_all [is_call_cont]
  | broken σ =>
    cases he
    intro m' h'
    refine Exits.of_statement (.step_break_seq ..) ?_ (next _ h')
    intro t z hz
    cases hz <;> simp_all
  | continued σ =>
    cases he
    intro m' h'
    refine Exits.of_statement (.step_continue_seq ..) ?_ (next _ h')
    intro t z hz
    cases hz <;> simp_all
  | returned w => cases he; exact next

theorem CallStmt.branch (loc : C.location) (ha : CallExpr Γ Φ S a x)
    (hs : CallStmt Γ Φ S s u) (ht : CallStmt Γ Φ S t v) :
    CallStmt Γ Φ S (.mk (.Sif a s t) loc) (.Sifthenelse x u v) := by
  refine ⟨fun env => .stmt loc (c := do
      let x ← C2C.convertExpr env a
      let v ← C2C.convertStmt env t
      let u ← C2C.convertStmt env s
      C2C.swrap (Ctyping.sifthenelse x u v)) (fun st d => by rw [C2C.convertStmt]; rfl)
    (.bind (ha.convert env) (.bind (ht.convert env) (.bind (hs.convert env)
      (.neutral fun st d _ => ?_)))), ?_⟩
  · unfold Ctyping.sifthenelse
    rw [ha.rval, ha.ty]
    rfl
  · intro _ φ n ρ ge e R m₀ m o hw h he f hf k r next
    cases n
    · contradiction
    rw [Calls.run] at he
    simp only [bind, Option.bind_eq_some_iff] at he
    obtain ⟨b, hb, he⟩ := he
    refine Exits.of_statement (.step_ifthenelse_1 ..) ?_
      (test_exits ha hw h hb fun w ty m' hbool h' => ?_)
    · intro t z hz
      cases hz <;> simp_all
    refine Exits.value (.step_ifthenelse_2 _ _ _ _ _ _ _ _ _ hbool) ?_ ?_
    · intro t z hz
      cases hz <;> simp_all
    cases b
    · exact ht.exits hw h' he f hf k r next
    · exact hs.exits hw h' he f hf k r next

end LCC.Cfrontend.C2CProof.Calls
