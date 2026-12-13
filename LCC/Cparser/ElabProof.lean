/-
  A checked boundary for Elab.elab_file. The grammar of supported programs
  is intentionally closed. No assumptions on the implementation of Elab
  are needed for the translation validator to preserve the observation.
-/
import LCC.Cparser.Elab
import LCC.Cparser.ElabStmtProof

namespace LCC.Cparser.ElabProof

/-- An int main(void) or its old-style empty-parameter definition. -/
def sourceBody : List definition → Option (List statement)
  | [.FUNDEF [.SpecType .Tint] (.Name "main" d [] _) [] (.BLOCK ss _) _] =>
      match d with
      | .PROTO .JUSTBASE ([.PARAM [.SpecType .Tvoid] none .JUSTBASE [] _], false)
      | .PROTO_OLD .JUSTBASE [] => some ss
      | _ => none
  | _ => none

/-- At the typed C boundary, Elab has inserted a final return of zero.
    Check the complete function signature, the block and this continuation. -/
def targetBody : C.program → Option (List C.stmt)
  | [⟨.Gfundef ⟨.Storage_default, false, ⟨"main", _⟩, [], .TInt .IInt [], [], false, [],
        .mk (.Sseq (.mk (.Sblock ts) _)
          (.mk (.Sreturn (some (.mk (.EConst (.CInt 0 .IInt "")) (.TInt .IInt [])))) _)) _⟩,
          _⟩] => some ts
  | _ => none

def finish : Option Outcome → Option Int32
  | none => none
  | some (.normal _) => some I32.zero
  | some (.returned v) => some v

/-- Source execution starts with no variables. C's implicit return of zero
    from main is a semantic rule here, not an inserted source statement. -/
def evalProgram (src : List definition) : Option Int32 := do
  let ss ← sourceBody src
  finish (evalBlock [] ss)

inductive TypedProgram (src : List definition) (p : C.program) : Prop where
  | main {ss ts Γ} : sourceBody src = some ss → targetBody p = some ts →
      TypedBlock .empty (expandDecls ss) ts Γ → BlockScope .empty Γ → TypedProgram src p

def checkProgram (src : List definition) (p : C.program) : Checked (TypedProgram src p) :=
  match hs : sourceBody src, ht : targetBody p with
  | some ss, some ts =>
      checkBlock .empty (expandDecls ss) ts >>= fun h =>
      verify (P := BlockScope .empty h.val) >>= fun valid =>
      some ⟨.main hs ht h.property valid.down⟩
  | _, _ => none

def validate (src : List definition) (p : C.program) : Bool :=
  (checkProgram src p).isSome

private def targetFinish : Option CSemantics.Outcome → Option Int32
  | none => none
  | some (.normal _) => some I32.zero
  | some (.returned v) => some v

private theorem runTarget {p ts} (h : targetBody p = some ts) :
    CSemantics.evalProgram p = targetFinish (CSemantics.evalBlock [] ts) := by
  unfold targetBody at h
  split at h
  · cases h
    simp [CSemantics.evalProgram, CSemantics.findMain, CSemantics.evalMain,
      CSemantics.evalStmt, CSemantics.evalExp]
    cases CSemantics.evalBlock [] ts with
    | none => rfl
    | some out => cases out <;> rfl
  · contradiction

private theorem finish_eq {Γ s t} (h : MatchOutcome Γ s t) :
    finish s = targetFinish t := by
  cases h <;> rfl

theorem TypedProgram.eval_eq {src p} (h : TypedProgram src p) :
    evalProgram src = CSemantics.evalProgram p := by
  cases h with
  | main hs ht hb _ =>
      rw [runTarget ht]
      rw [evalProgram, hs]
      have eq := finish_eq (hb.preserve MatchStore.empty)
      rw [evalBlock_expand] at eq
      exact eq

/-- Type and observation preservation, including failure agreement.
    Only a further successful observation gives a return value. -/
theorem validate_sound {src p} (ok : validate src p = true) :
    TypedProgram src p ∧ evalProgram src = CSemantics.evalProgram p := by
  have h : TypedProgram src p := checked_sound (c := checkProgram src p) ok
  exact ⟨h, h.eval_eq⟩

/-- Run the actual elaborator with the caller's initial state and diagnostics.
    The driver's diagnostic checkpoint is retained. A rejected translation
    or missing execution result yields no certified value. -/
def checkedElab (src : List definition) (initial : Elab.ElabState)
    (ds : Diagnostics.DiagState) : Option (C.program × Int32) := do
  let .ok ((p, _), ds') := Diagnostics.Diag.run (StateT.run (Elab.elab_file src) initial) ds
    | none
  let .ok _ := Diagnostics.Diag.run Diagnostics.check_errors ds' | none
  guard (validate src p)
  let v ← CSemantics.evalProgram p
  return (p, v)

theorem checkedElab_sound {src initial ds p v}
    (ok : checkedElab src initial ds = some (p, v)) :
    (∃ final ds' ds'',
      Diagnostics.Diag.run (StateT.run (Elab.elab_file src) initial) ds = .ok ((p, final), ds') ∧
      Diagnostics.Diag.run Diagnostics.check_errors ds' = .ok ((), ds'')) ∧
    TypedProgram src p ∧ evalProgram src = some v ∧ CSemantics.evalProgram p = some v := by
  unfold checkedElab at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  simp [guard, Option.bind_eq_some_iff] at ok
  rcases ok with ⟨valid, val, rfl⟩
  rcases validate_sound valid with ⟨typed, he⟩
  exact ⟨⟨_, _, _, by assumption, by assumption⟩, typed, he.trans val, val⟩

end LCC.Cparser.ElabProof
