/-
  Direct statement conversion with local integer effects.
  Normal completion preserves the local relation. Returning deallocates
  the local blocks and exposes the same integer.
-/
import LCC.Cfrontend.C2CLocalSwitch

namespace LCC.Cfrontend.C2CProof.Direct
open Cparser Ctypes Csyntax

inductive ScopedStmt (Γ : Scope) : C.stmt → Prop where
  | skip (loc) : ScopedStmt Γ (.mk .Sskip loc)
  | discard (loc) {a} : ScopedInt Γ a → ScopedStmt Γ (.mk (.Sdo a) loc)
  | assign (loc) {id i a} : (id, i) ∈ Γ → ScopedInt Γ a →
      ScopedStmt Γ (.mk (.Sdo (assignmentNode id a)) loc)
  | compound (loc) {id i op op' a} : (id, i) ∈ Γ → C2C.convertBinaryAssignOp op = some op' →
      ScopedInt Γ a → ScopedStmt Γ (.mk (.Sdo (updateNode id op a)) loc)
  | step (loc) {id i op} : (id, i) ∈ Γ → (CSemantics.stepOp op).isSome →
      ScopedStmt Γ (.mk (.Sdo (stepNode id op)) loc)
  | ret (loc) {a} : ScopedInt Γ a → ScopedStmt Γ (.mk (.Sreturn (some a)) loc)
  | seq (loc) {s t} : ScopedStmt Γ s → ScopedStmt Γ t → ScopedStmt Γ (.mk (.Sseq s t) loc)
  | branch (loc) {a s t} : ScopedInt Γ a → ScopedStmt Γ s → ScopedStmt Γ t →
      ScopedStmt Γ (.mk (.Sif a s t) loc)

  | switch (loc) {a body} : ScopedInt Γ a → ScopedSwitch Γ body →
      ScopedStmt Γ (.mk (.Sswitch a body) loc)

variable {Γ : Scope} {s : C.stmt} {st : C2C.State}

theorem ScopedStmt.correct (h : ScopedStmt Γ s) : ∃ u last, LocalStmt Γ s u last := by
  induction h with
  | skip loc => exact ⟨_, _, LocalStmt.skip loc⟩
  | discard loc ha =>
    obtain ⟨_, hx⟩ := ha.correct
    exact ⟨_, _, LocalStmt.effect loc (.discard ha hx)⟩
  | assign loc hi ha =>
    obtain ⟨_, hx⟩ := ha.correct
    exact ⟨_, _, LocalStmt.effect loc (.assign hi ha hx)⟩
  | compound loc hi hop ha =>
    obtain ⟨_, hx⟩ := ha.correct
    exact ⟨_, _, LocalStmt.effect loc (.compound hi hx hop)⟩
  | step loc hi hop => exact ⟨_, _, LocalStmt.effect loc (.step hi hop)⟩
  | ret loc ha =>
    obtain ⟨_, hx⟩ := ha.correct
    exact ⟨_, _, LocalStmt.ret loc hx⟩
  | switch loc ha hbody =>
    obtain ⟨_, hx⟩ := ha.correct
    obtain ⟨_, _, _, hb⟩ := hbody.correct
    exact ⟨_, _, LocalStmt.switch loc ha hx hb⟩
  | seq loc _ _ ihs iht =>
    obtain ⟨_, _, hs⟩ := ihs
    obtain ⟨_, _, ht⟩ := iht
    exact ⟨_, _, LocalStmt.seq loc hs ht⟩
  | branch loc ha _ _ ihs iht =>
    obtain ⟨_, hx⟩ := ha.correct
    obtain ⟨_, _, hs⟩ := ihs
    obtain ⟨_, _, ht⟩ := iht
    exact ⟨_, _, LocalStmt.branch loc hx hs ht⟩

/-- A source return determines every Csem behavior of the converted
    body, assuming its caller provided the related live local frame. -/
theorem ScopedStmt.convert_exits [ExternalCalls]
    {ρ : CSemantics.Store} {ge : Csem.genv} {e : Csem.env} {m : Mem} {r : Int32}
    (h : ScopedStmt Γ s) (hm : Live Γ ρ ge e m)
    (he : CSemantics.evalStmt ρ s = some (.returned r))
    (env : Env.t) (d : Diagnostics.DiagState) (hn : Named Γ st) :
    ∃ u last, C2C.convertStmt env s st d = .ok ((u, { st with currentLocation := last }), d) ∧
      ∀ f : function, f.fn_return = type_int32s →
        Exits ge r (.State f u .Kstop e m) := by
  obtain ⟨u, last, hu⟩ := h.correct
  refine ⟨_, _, hu.convert env st d hn, ?_⟩
  intro f hf
  obtain ⟨out, hv, hr⟩ := hu.eval hm he f hf
  cases hr
  exact evalStmt_exits hv (.done _)

end LCC.Cfrontend.C2CProof.Direct
