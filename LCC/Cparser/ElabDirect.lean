/-
  Executable source-only criterion for direct file preservation. This
  pass does not invoke Elab and has no parameter for the typed tree.
-/
import LCC.Cparser.ElabDriverProof

namespace LCC.Cparser.ElabProof

def checkBudget (Γ : Scope) (e : expression) : Checked (Budgeted Γ e) :=
  match he : arithmetic Γ e with
  | none => none
  | some n =>
      verify (P := n ≤ 64 * ((reprStr e).length + 2)) >>= fun bound =>
      some ⟨n, he, bound.down⟩

mutual
  def checkDirectStmt (Γ : Scope) : (s : statement) → Option {n // DirectStmt Γ s n}
    | .NOP _ => some ⟨0, .skip⟩
    | .RETURN (some e) _ =>
        checkBudget Γ e >>= fun he => some ⟨0, .ret he.down⟩
    | .COMPUTATION e _ =>
        checkBudget Γ e >>= fun he => some ⟨0, .computation he.down⟩
    | .If e a (some b) _ =>
        checkBudget Γ e >>= fun he =>
        checkDirectStmt Γ a >>= fun ha =>
        checkDirectStmt Γ b >>= fun hb =>
        some ⟨max ha.val hb.val + 2, .ite he.down ha.property hb.property⟩
    | .If e a none _ =>
        checkBudget Γ e >>= fun he =>
        checkDirectStmt Γ a >>= fun ha =>
        some ⟨ha.val + 2, .ifOnly he.down ha.property⟩
    | .BLOCK ss _ =>
        checkDirectBody Γ ss >>= fun h => some ⟨h.val + 2, .block h.property⟩
    | _ => none
  termination_by s => sizeOf s
  decreasing_by all_goals simp_wf; omega

  def checkDirectBody (Γ : Scope) : (ss : List statement) → Option {n // DirectBody Γ ss n}
    | [] => some ⟨0, .nil⟩
    | s :: ss =>
        checkDirectStmt Γ s >>= fun h =>
        checkDirectBody Γ ss >>= fun hs =>
        some ⟨max h.val hs.val + 1, .cons h.property hs.property⟩
  termination_by ss => sizeOf ss
  decreasing_by all_goals simp_wf; omega
end

def checkDirect : (src : List definition) → Checked (DirectProgram src)
  | [.FUNDEF [.SpecType .Tint] (.Name "main"
      (.PROTO .JUSTBASE ([.PARAM [.SpecType .Tvoid] none .JUSTBASE [] param], false)) [] nm)
      [] (.BLOCK ss block) l] =>
      checkDirectBody [] ss >>= fun h =>
      verify (P := h.val+3 ≤ 64 * ((reprStr (Main.source nm param block l ss)).length + 2)) >>=
        fun bound => some ⟨.main h.property bound.down⟩
  | _ => none

def direct (src : List definition) : Bool := (checkDirect src).isSome

theorem Budgeted.checked {Γ e} (h : Budgeted Γ e) : checkBudget Γ e = some ⟨h⟩ := by
  obtain ⟨n, he, bound⟩ := h
  unfold checkBudget
  split
  · rename_i hm
    rw [he] at hm
    contradiction
  · rename_i m hm
    rw [he] at hm
    cases hm
    simp [verify, bound]

mutual
  theorem DirectStmt.checked {Γ s n} (h : DirectStmt Γ s n) :
      checkDirectStmt Γ s = some ⟨n, h⟩ := by
    cases h with
    | skip => rw [checkDirectStmt]
    | ret he | computation he => simp [checkDirectStmt, he.checked]
    | ite he yes no => simp [checkDirectStmt, he.checked, yes.checked, no.checked]
    | ifOnly he yes => simp [checkDirectStmt, he.checked, yes.checked]
    | block body => simp [checkDirectStmt, body.checked]

  theorem DirectBody.checked {Γ ss n} (h : DirectBody Γ ss n) :
      checkDirectBody Γ ss = some ⟨n, h⟩ := by
    cases h with
    | nil => rw [checkDirectBody]
    | cons first rest => simp [checkDirectBody, first.checked, rest.checked]
end

theorem direct_iff {src} : direct src = true ↔ DirectProgram src := by
  refine ⟨checked_sound (c := checkDirect src), ?_⟩
  intro source
  cases source with
  | main body bound =>
      unfold Main.source Main.proto at bound ⊢
      simp [direct, checkDirect, body.checked, verify, bound, Main.source, Main.proto]

/-- For an accepted Cabs file with the driver's builtin bindings, the
    actual successful file result is guaranteed to pass validation. -/
theorem direct_elab_file_sound {src} (h : direct src = true)
    {st : Elab.ElabState} (initial : st.initial = Driver.FrontendHook.initialEnvironment.1)
    {ds ds' p final}
    (ok : Diagnostics.Diag.run (StateT.run (Elab.elab_file src) st) ds = .ok ((p, final), ds')) :
    TypedProgram src p ∧ validate src p = true ∧ evalProgram src = CSemantics.evalProgram p :=
  (direct_iff.mp h).elab_file_sound initial ok

/-- The executable source check suffices for successful file elaboration
    and automatic validation. No successful-run premise is required. -/
theorem direct_run {src} (h : direct src = true)
    {st : Elab.ElabState} (initial : st.initial = Driver.FrontendHook.initialEnvironment.1)
    (ds : Diagnostics.DiagState) :
    ∃ p final, Diagnostics.Diag.run (StateT.run (Elab.elab_file src) st) ds =
        .ok ((p, final), ds) ∧
      TypedProgram src p ∧ validate src p = true ∧ evalProgram src = CSemantics.evalProgram p := by
  obtain ⟨p, final, result, _, _, typed, value⟩ := (direct_iff.mp h).elab_file initial
  refine ⟨p, final, ?_, typed, validate_complete typed, value⟩
  rw [result]
  rfl

end LCC.Cparser.ElabProof
