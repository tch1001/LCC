/-
  Predict successful conversion using only the real driver stages through
  transformation and the syntax of the transformed typed program. Even
  the existence of a frontend execution has no evaluation premise.
-/
import LCC.Driver.Integration.LoopRuns

namespace LCC.Integration

open Driver.FrontendHook Cparser Diagnostics Cfrontend C2CProof.Direct C2CProof.Direct.Loops

/-- The exact trees and Unblock events prior to the call to C2C. -/
structure LoopPrefix where
  parsed : List definition
  typed : C.program
  elabState : Elab.ElabState
  transformed : TransformResult

def Capture.loopPrefix (c : Capture) : LoopPrefix :=
  ⟨c.parsed, c.typed, c.tr.elabState, c.tr.cAst, c.tr.unblockEvents⟩

private def initialDiag (opts : Pipeline.Options) : DiagState :=
  DiagState.reset {opts.diagnostics with messages := #[]}

private def replayCleanup (st : Elab.ElabState) : Elab.ElabState :=
  {st with debugState := Cleanup.replayRemovalEvents st.cleanupRemovalEvents st.debugState}

/-- A source-only prediction of whether the loop frontend can proceed.
    No call to the C2C converter or to any evaluator is made here. -/
def checkLoopPrefix (opts : Pipeline.Options) (name text : String) : Option LoopPrefix :=
  if opts.flags.main_function_name == "main" then
    match Parse.parse_preprocessed_text name text with
    | .error _ => none
    | .ok parsed =>
      match Diag.run ((Elab.elab_file parsed).run (elabInput opts.flags name)) (initialDiag opts) with
      | .error _ => none
      | .ok ((typed, st), d) =>
        if d.num_errors == 0 then
          let state := replayCleanup st
          match Diag.run (transformWithDebug opts.flags initialEnvironment.1 state typed) d with
          | .error _ => none
          | .ok (transformed, e) =>
            if e.num_errors == 0 && loopProgram transformed.program then
              some ⟨parsed, typed, state, transformed⟩
            else none
        else none
  else none

variable {opts : Pipeline.Options} {name text : String} {c : Capture} {l : LoopPrefix}

private theorem step {α β : Type} {m : Diag α} {f : α → Diag β}
    {a : α} {d d' : DiagState} (h : Diag.run m d = .ok (a, d')) :
    Diag.run (m >>= f) d = Diag.run (f a) d' := by
  change ((Diag.run m d) >>= fun (a, t) => Diag.run (f a) t) = _
  rw [h]
  rfl

private theorem checkpoint (d : DiagState) (h : d.num_errors = 0) :
    Diag.run check_errors d = .ok ((), d) := by
  unfold check_errors
  rw [step (m := get) (d := d) (a := d) (d' := d) rfl]
  simp only [h, Nat.lt_irrefl, if_false]
  rfl

private theorem parse_phase {parsed : List definition}
    (h : Parse.parse_preprocessed_text name text = .ok parsed) :
    Parse.check_preprocessed name text = .ok text ∧
      Parse.parse_string name text = .ok parsed := by
  unfold Parse.parse_preprocessed_text at h
  cases hc : Parse.check_preprocessed name text <;> rw [hc] at h
  · contradiction
  obtain ⟨rfl, _⟩ := (Parse.check_preprocessed_iff ..).mp hc
  exact ⟨rfl, h⟩

/-- A successful real driver call satisfying the entry and syntax checks
    is accepted by the shorter computation, with identical source trees. -/
theorem Execution.checkLoopPrefix (h : Execution opts name text c)
    (main : opts.flags.main_function_name = "main")
    (shape : loopProgram c.tr.cAst) :
    Integration.checkLoopPrefix opts name text = some c.loopPrefix := by
  obtain ⟨_, hc, hp, st, d, e, elaborated, state, clean, transform, ok, _⟩ := h
  have parsed : Parse.parse_preprocessed_text name text = .ok c.parsed := by
    rw [Parse.parse_preprocessed_text, hc]
    exact hp
  change c.tr.elabState = replayCleanup st at state
  rw [state] at transform
  unfold Integration.checkLoopPrefix Capture.loopPrefix initialDiag
  simp only [main, beq_self_eq_true, if_true, parsed, elaborated, clean, transform,
    ok, shape, Bool.and_self, state]

/-- The converse constructs the real driver execution. A valid Csem
    initial state exists even when source execution will not terminate.
    The driver retains the exact replayed debug state and events. -/
theorem checkLoopPrefix_sound (h : checkLoopPrefix opts name text = some l) :
    opts.flags.main_function_name = "main" ∧ loopProgram l.transformed.program ∧
    ∃ c, Execution opts name text c ∧ c.loopPrefix = l ∧
      InstalledProgram l.transformed.program c.tr.csyntax := by
  unfold checkLoopPrefix at h
  split at h <;> try contradiction
  rename_i main
  have hmain := beq_iff_eq.mp main
  split at h <;> try contradiction
  rename_i parsed hp
  obtain ⟨checked, parse⟩ := parse_phase hp
  split at h <;> try contradiction
  rename_i typed st d elaborated
  split at h <;> try contradiction
  rename_i hd
  have clean := beq_iff_eq.mp hd
  dsimp only at h
  split at h <;> try contradiction
  rename_i t e transform
  split at h <;> try contradiction
  rename_i ok
  obtain ⟨he, shape⟩ := Bool.and_eq_true_iff.mp ok
  have clean' := beq_iff_eq.mp he
  cases h
  obtain ⟨q, st', converted, installed⟩ := loopProgram_converts shape _ driver_prototypes
    t.unblockEvents (conversionInput opts.flags (replayCleanup st)) Regular.empty hmain e
  let tr : Translation := ⟨t.program, q, replayCleanup st, t.unblockEvents, st'⟩
  refine ⟨hmain, shape, ⟨parsed, typed, tr, e.reset⟩, ⟨?_, checked, parse, st, d, e,
    elaborated, rfl, clean, transform, clean', converted⟩, rfl, installed⟩
  change run (frontend opts) name text = .ok (tr, e.reset)
  unfold run translate
  erw [step (m := reset) (d' := initialDiag opts) (a := ()) rfl]
  simp only [checked, parse, pure_bind]
  erw [step elaborated, step (checkpoint d clean), step transform, step (checkpoint e clean')]
  erw [step (m := (C2C.convertProgramWithDebugEvents initialEnvironment.1 C2C.process_pragma
    t.unblockEvents t.program).run (conversionInput opts.flags (replayCleanup st))) converted]
  rfl

theorem checkLoopPrefix_iff :
    checkLoopPrefix opts name text = some l ↔
    opts.flags.main_function_name = "main" ∧ loopProgram l.transformed.program ∧
    ∃ c, capture opts name text = some c ∧ c.loopPrefix = l := by
  constructor
  · intro h
    obtain ⟨main, shape, c, exec, same, _⟩ := checkLoopPrefix_sound h
    exact ⟨main, shape, c, exec.capture_eq, same⟩
  · rintro ⟨main, shape, c, captured, rfl⟩
    exact (capture_iff.mp captured).checkLoopPrefix main shape

/-- Finite post-transform evaluation now suffices for both frontend
    success and the behavior theorem. Neither is a premise. -/
theorem checkLoopPrefix_csem [ExternalCalls] {r : Int32}
    (h : checkLoopPrefix opts name text = some l)
    (finite : CSemantics.Loops.Returns l.transformed.program r) :
    ∃ c, Execution opts name text c ∧ c.loopPrefix = l ∧
      ∀ b, ProgramBehaves (Csem.semantics c.tr.csyntax) b ↔ b = .Terminates E0 r := by
  obtain ⟨_, _, c, exec, same, installed⟩ := checkLoopPrefix_sound h
  obtain ⟨_, run⟩ := finite
  exact ⟨c, exec, same, installed.exits run⟩

/-- Unlike the syntax check, this observation requires a defined finite
    return. The compiler and Csyntax evaluator remain absent. -/
def observeLoops (opts : Pipeline.Options) (name text : String) (n : Nat) : Option Int32 := do
  let l ← checkLoopPrefix opts name text
  CSemantics.Loops.runProgram n l.transformed.program

variable {r : Int32} {n : Nat}

theorem observeLoops_iff :
    observeLoops opts name text n = some r ↔ opts.flags.main_function_name = "main" ∧
      ∃ c, Execution opts name text c ∧ loopProgram c.tr.cAst ∧
        CSemantics.Loops.runProgram n c.tr.cAst = some r := by
  unfold observeLoops
  constructor
  · intro h
    obtain ⟨l, hp, run⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨main, shape, c, captured, rfl⟩ := checkLoopPrefix_iff.mp hp
    exact ⟨main, c, capture_iff.mp captured, shape, run⟩
  · rintro ⟨main, c, exec, shape, run⟩
    exact Option.bind_eq_some_iff.mpr ⟨c.loopPrefix, exec.checkLoopPrefix main shape, run⟩

/-- Connect a pre-conversion observation to the real checked compiler.
    The compiler result refers to a capture of this same input. -/
theorem observeLoops_compile [ExternalCalls] {fuel : Nat} {q : Asm.program}
    (observed : observeLoops opts name text n = some r)
    (compiled : (capture opts name text >>= fun c => compileExpanded opts c.tr fuel) = some q) :
    ∃ c, Execution opts name text c ∧ compileLoops opts c n fuel = some (r, q) ∧
      LoopResult opts c n fuel r q := by
  obtain ⟨main, c, exec, shape, run⟩ := observeLoops_iff.mp observed
  rw [exec.capture_eq] at compiled
  have accepted := compileLoops_iff.mpr ⟨main, shape, run,
    show compileExpanded opts c.tr fuel = some q from compiled⟩
  exact ⟨c, exec, accepted, compileLoops_sound exec accepted⟩

end LCC.Integration
