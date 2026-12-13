/-
  Translation validation for C2C, the typed-C to Csyntax pass.
  The source and target checks are independent. In particular the former
  observes stamped local names and signed int operations, and the latter
  uses real CompCert memory, the program's global environment, casts and
  operation semantics. Acceptance certifies every target execution order.
  No acceptance or completeness claim is made for arbitrary C.
-/
import LCC.Cfrontend.C2C
import LCC.Cfrontend.C2CStmt
import LCC.Cparser.CSemantics

namespace LCC.Cfrontend.C2CProof
open Cparser

/-- Refuse unsupported paths and mismatched return values. -/
def validate (p : C.program) (tp : Csyntax.program) : Option Int32 := do
  let r ← CSemantics.evalProgram p
  let x ← evalTarget tp
  if x = r then some r else none

theorem validate_iff {p : C.program} {tp : Csyntax.program} {r : Int32} :
    validate p tp = some r ↔
      CSemantics.evalProgram p = some r ∧ evalTarget tp = some r := by
  simp only [validate, bind, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨y, hy, x, hx, h⟩
    split at h <;> try contradiction
    cases h
    subst x
    exact ⟨hy, hx⟩
  · rintro ⟨hy, hx⟩
    exact ⟨r, hy, r, hx, if_pos rfl⟩

theorem validate_sound [ExternalCalls] {p : C.program} {tp : Csyntax.program} {r : Int32}
    (h : validate p tp = some r) :
    CSemantics.evalProgram p = some r ∧
      ∀ beh, ProgramBehaves (Csem.semantics tp) beh ↔ beh = .Terminates E0 r :=
  ⟨(validate_iff.mp h).1, evalTarget_sound (validate_iff.mp h).2⟩

/-- The same entry point, pragma processor, and debug-event replay as
    FrontendHook.translate. Preserve the original result with both states
    on success. Failure includes an abort or a failed semantic check. -/
def checkedConvert (init : Env.Initial) (events : List Unblock.DebugEvent)
    (p : C.program) (st : C2C.State) (d : Diagnostics.DiagState) :
    Option (Csyntax.program × C2C.State × Diagnostics.DiagState × Int32) :=
  match Diagnostics.Diag.run (StateT.run
    (C2C.convertProgramWithDebugEvents init C2C.process_pragma events p) st) d with
  | .error _ => none
  | .ok ((tp, st'), d') => do return (tp, st', d', ← validate p tp)

theorem checkedConvert_iff {init : Env.Initial} {events : List Unblock.DebugEvent}
    {p : C.program} {st st' : C2C.State} {d d' : Diagnostics.DiagState}
    {tp : Csyntax.program} {r : Int32} :
    checkedConvert init events p st d = some (tp, st', d', r) ↔
      Diagnostics.Diag.run (StateT.run
        (C2C.convertProgramWithDebugEvents init C2C.process_pragma events p) st) d =
          .ok ((tp, st'), d') ∧ validate p tp = some r := by
  unfold checkedConvert
  split <;> rename_i heq <;> rw [heq]
  · simp
  · simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq,
      Except.ok.injEq]
    constructor
    · rintro ⟨x, hx, rfl, rfl, rfl, rfl⟩
      exact ⟨⟨⟨rfl, rfl⟩, rfl⟩, hx⟩
    · rintro ⟨⟨⟨rfl, rfl⟩, rfl⟩, hx⟩
      exact ⟨r, hx, rfl, rfl, rfl, rfl⟩

theorem checkedConvert_sound [ExternalCalls]
    {init : Env.Initial} {events : List Unblock.DebugEvent}
    {p : C.program} {st st' : C2C.State} {d d' : Diagnostics.DiagState}
    {tp : Csyntax.program} {r : Int32}
    (h : checkedConvert init events p st d = some (tp, st', d', r)) :
    Diagnostics.Diag.run (StateT.run
      (C2C.convertProgramWithDebugEvents init C2C.process_pragma events p) st) d =
        .ok ((tp, st'), d') ∧
    CSemantics.evalProgram p = some r ∧
    ∀ beh, ProgramBehaves (Csem.semantics tp) beh ↔ beh = .Terminates E0 r :=
  ⟨(checkedConvert_iff.mp h).1, validate_sound (checkedConvert_iff.mp h).2⟩

end LCC.Cfrontend.C2CProof
