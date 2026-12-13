/-
  Correctness of converting unlabeled arm bodies. Sequential composition
  within an arm is compatible with arbitrary subsequent labels. A break
  terminates the switch, but a return leaves the containing function.
-/
import LCC.Cfrontend.C2CLocalCore

namespace LCC.Cfrontend.C2CProof.Direct
open Cparser Ctypes Csyntax
open CSemantics (SwitchOp runArm selectTarget defaultTarget)

inductive ScopedEffect (Γ : Scope) : C.exp → Prop where
  | discard {a} : ScopedInt Γ a → ScopedEffect Γ a
  | assign {id i a} : (id, i) ∈ Γ → ScopedInt Γ a → ScopedEffect Γ (assignmentNode id a)
  | compound {id i op op' a} : (id, i) ∈ Γ → C2C.convertBinaryAssignOp op = some op' →
      ScopedInt Γ a → ScopedEffect Γ (updateNode id op a)
  | step {id i op} : (id, i) ∈ Γ → (CSemantics.stepOp op).isSome → ScopedEffect Γ (stepNode id op)

inductive ScopedArm (Γ : Scope) : C.stmt → Prop where
  | skip (loc) : ScopedArm Γ (.mk .Sskip loc)
  | stop (loc) : ScopedArm Γ (.mk .Sbreak loc)
  | effect (loc) {a} : ScopedEffect Γ a → ScopedArm Γ (.mk (.Sdo a) loc)
  | ret (loc) {a} : ScopedInt Γ a → ScopedArm Γ (.mk (.Sreturn (some a)) loc)
  | seq (loc) {s t} : ScopedArm Γ s → ScopedArm Γ t → ScopedArm Γ (.mk (.Sseq s t) loc)

/-- Fallthrough and break are both observed as normal completion by the
    surrounding switch. The source distinguishes them by the continuation. -/
def Runs (Γ : Scope) (ops : List SwitchOp) (u : statement) : Prop :=
  ∀ {ρ ge e m out}, Live Γ ρ ge e m → runArm ρ ops = some out →
    ∀ f, f.fn_return = type_int32s →
      ∃ out', evalStmt ge f e m u = some out' ∧ Results Γ ge e out (finishSwitch out')

structure Arm (Γ : Scope) (s : C.stmt) (u : statement)
    (ops : List SwitchOp) (last : C.location) : Prop where
  convert : ∀ env st d, Named Γ st →
    C2C.convertStmt env s st d = .ok ((u, { st with currentLocation := last }), d)
  code : CSemantics.switchOps s = some ops
  default_skip : ∀ rest, defaultTarget (ops ++ rest) = defaultTarget rest
  case_skip : ∀ n alt rest, selectTarget n alt (ops ++ rest) = selectTarget n alt rest
  fall : ∀ {rest v}, Runs Γ rest v → Runs Γ (ops ++ rest) (.Ssequence u v)

variable {Γ : Scope} {a : C.exp} {x : expr} {s t : C.stmt} {u v : statement}
  {ops ops' : List SwitchOp} {l l' : C.location}

theorem ScopedEffect.correct (h : ScopedEffect Γ a) : ∃ x, Effect Γ a x := by
  cases h with
  | discard ha =>
    obtain ⟨_, hx⟩ := ha.correct
    exact ⟨_, .discard ha hx⟩
  | assign hi ha =>
    obtain ⟨_, hx⟩ := ha.correct
    exact ⟨_, .assign hi ha hx⟩
  | compound hi hop ha =>
    obtain ⟨_, hx⟩ := ha.correct
    exact ⟨_, .compound hi hx hop⟩
  | step hi hop => exact ⟨_, .step hi hop⟩

theorem Runs.empty : Runs Γ [] .Sskip := by
  intro ρ ge e m out hm he f hf
  cases he
  exact ⟨_, evalStmt.eq_1 .., .normal hm⟩

theorem Arm.skip (loc : C.location) : Arm Γ (.mk .Sskip loc) .Sskip [] loc := by
  refine ⟨(LocalStmt.skip loc).convert, ?_, fun _ => rfl, fun _ _ _ => rfl, ?_⟩
  · rw [CSemantics.switchOps]
  · intro rest v hv ρ ge e m out hm he f hf
    rw [evalStmt, evalStmt]
    exact hv hm he f hf

theorem Arm.stop (loc : C.location) : Arm Γ (.mk .Sbreak loc) .Sbreak [.stop] loc := by
  refine ⟨?_, ?_, fun _ => rfl, fun _ _ _ => rfl, ?_⟩
  · intro env st d hn
    rw [C2C.convertStmt]
    rfl
  · rw [CSemantics.switchOps]
  · intro rest v hv ρ ge e m out hm he f hf
    cases he
    rw [evalStmt, evalStmt]
    exact ⟨.broken m, rfl, .normal hm⟩

theorem Arm.effect (loc : C.location) (ha : Effect Γ a x) :
    Arm Γ (.mk (.Sdo a) loc) (.Sdo x) [.effect a] loc := by
  refine ⟨(LocalStmt.effect loc ha).convert, ?_, fun _ => rfl, fun _ _ _ => rfl, ?_⟩
  · rw [CSemantics.switchOps]
  · intro rest v hv ρ ge e m out hm he f hf
    simp only [List.singleton_append, runArm, bind, Option.bind_eq_some_iff] at he
    obtain ⟨σ, hs, he⟩ := he
    obtain ⟨m', hx, hm'⟩ := ha.eval hm hs
    rw [evalStmt, evalStmt, hx]
    exact hv hm' he f hf

theorem Arm.ret (loc : C.location) (ha : LocalExpr Γ a x) :
    Arm Γ (.mk (.Sreturn (some a)) loc) (.Sreturn (some x)) [.ret a] loc := by
  refine ⟨(LocalStmt.ret loc ha).convert, ?_, fun _ => rfl, fun _ _ _ => rfl, ?_⟩
  · rw [CSemantics.switchOps]
  · intro rest v hv ρ ge e m out hm he f hf
    change CSemantics.Outcome.returned <$> CSemantics.evalExp (CSemantics.read ρ) a = some out at he
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp he
    obtain ⟨m', hfree⟩ := hm.release
    rw [evalStmt, evalStmt, ha.eval hm.reads hw ge, ha.ty, hf, hfree]
    exact ⟨.returned (.Vint w) m', rfl, .returned w m'⟩

private theorem seq_assoc (ge : Csem.genv) (f : function) (e : Csem.env) (m : Mem)
    (u v w : statement) :
    evalStmt ge f e m (.Ssequence (.Ssequence u v) w) =
      evalStmt ge f e m (.Ssequence u (.Ssequence v w)) := by
  rw [evalStmt, evalStmt, evalStmt]
  cases evalStmt ge f e m u with
  | none => rfl
  | some out =>
    cases out <;> try rfl
    simp only [bind, Option.bind_some, evalStmt]

theorem Arm.seq (loc : C.location) (hs : Arm Γ s u ops l) (ht : Arm Γ t v ops' l') :
    Arm Γ (.mk (.Sseq s t) loc) (.Ssequence u v) (ops ++ ops') l' := by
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
  · rw [CSemantics.switchOps, hs.code, ht.code]
    rfl
  · intro rest
    rw [List.append_assoc, hs.default_skip, ht.default_skip]
  · intro n alt rest
    rw [List.append_assoc, hs.case_skip, ht.case_skip]
  · intro rest w hw ρ ge e m out hm he f hf
    rw [List.append_assoc] at he
    rw [seq_assoc]
    exact hs.fall (ht.fall hw) hm he f hf

theorem ScopedArm.correct (h : ScopedArm Γ s) : ∃ u ops last, Arm Γ s u ops last := by
  induction h with
  | skip l => exact ⟨_, _, _, Arm.skip l⟩
  | stop l => exact ⟨_, _, _, Arm.stop l⟩
  | ret l h =>
    obtain ⟨_, hx⟩ := h.correct
    exact ⟨_, _, _, Arm.ret l hx⟩
  | effect l h =>
    obtain ⟨_, hx⟩ := h.correct
    exact ⟨_, _, _, Arm.effect l hx⟩
  | seq l _ _ ih₁ ih₂ =>
    obtain ⟨_, _, _, hs⟩ := ih₁
    obtain ⟨_, _, _, ht⟩ := ih₂
    exact ⟨_, _, _, Arm.seq l hs ht⟩

end LCC.Cfrontend.C2CProof.Direct
