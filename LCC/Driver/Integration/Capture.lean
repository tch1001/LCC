/-
  Recover the syntax trees discarded by a successful frontend run, so
  validators can relate the exact values crossing the driver boundaries.
-/
import LCC.Driver.FrontendHookProof
import LCC.Driver.Integration.Expanded
import LCC.Cparser.ParseTokensProof

namespace LCC.Integration

open Driver.FrontendHook Cparser Diagnostics

structure Capture where
  parsed : List definition
  typed : C.program
  tr : Translation
  diagnostics : DiagState

def frontend (opts : Pipeline.Options) : Options :=
  { flags := opts.flags, diagnostics := opts.diagnostics }

/-- Replay only the pure prefix that the driver discards. The full
    translation is the original run's output, including the C2C tables. -/
def capture (opts : Pipeline.Options) (name text : String) : Option Capture :=
  match run (frontend opts) name text with
  | .error _ => none
  | .ok (tr, ds) =>
    match Parse.parse_string name text with
    | .error _ => none
    | .ok parsed =>
      match Diag.run ((Elab.elab_file parsed).run (elabInput opts.flags name))
          (DiagState.reset { opts.diagnostics with messages := #[] }) with
      | .error _ => none
      | .ok ((typed, _), _) => some ⟨parsed, typed, tr, ds⟩

/-- One common execution through preprocessing checks, parsing, Elab,
    Cleanup replay, C-to-C and C2C, including the two diagnostic states. -/
def Execution (opts : Pipeline.Options) (name text : String) (c : Capture) : Prop :=
  run (frontend opts) name text = .ok (c.tr, c.diagnostics) ∧
  Parse.check_preprocessed name text = .ok text ∧
  Parse.parse_string name text = .ok c.parsed ∧
  ∃ st d e,
    Diag.run ((Elab.elab_file c.parsed).run (elabInput opts.flags name))
      (DiagState.reset { opts.diagnostics with messages := #[] }) = .ok ((c.typed, st), d) ∧
    c.tr.elabState = { st with debugState :=
      Cleanup.replayRemovalEvents st.cleanupRemovalEvents st.debugState } ∧
    d.num_errors = 0 ∧
    Diag.run (transformWithDebug opts.flags initialEnvironment.1 c.tr.elabState c.typed) d =
      .ok (⟨c.tr.cAst, c.tr.unblockEvents⟩, e) ∧
    e.num_errors = 0 ∧
    Diag.run ((Cfrontend.C2C.convertProgramWithDebugEvents initialEnvironment.1
      Cfrontend.C2C.process_pragma c.tr.unblockEvents c.tr.cAst).run
        (conversionInput opts.flags c.tr.elabState)) e =
      .ok ((c.tr.csyntax, c.tr.c2cState), c.diagnostics)

variable {opts : Pipeline.Options} {name text : String} {c : Capture}

theorem Execution.capture_eq (h : Execution opts name text c) :
    capture opts name text = some c := by
  obtain ⟨hr, _, hp, st, d, _, he, _⟩ := h
  unfold capture
  simp only [hr, hp, he]

/-- The replay never rejects a successful invocation. -/
theorem capture_complete {tr : Translation} {ds : DiagState}
    (h : run (frontend opts) name text = .ok (tr, ds)) :
    ∃ parsed typed, Execution opts name text ⟨parsed, typed, tr, ds⟩ := by
  obtain ⟨hc, parsed, typed, st, d, e, hp, hs⟩ := run_decompose h
  exact ⟨parsed, typed, h, hc, hp, st, d, e, hs⟩

theorem capture_iff : capture opts name text = some c ↔ Execution opts name text c := by
  refine ⟨fun h => ?_, Execution.capture_eq⟩
  cases hr : run (frontend opts) name text with
  | error e => simp only [capture, hr] at h; contradiction
  | ok v =>
    obtain ⟨parsed, typed, hs⟩ := capture_complete hr
    cases Option.some.inj (hs.capture_eq.symm.trans h)
    exact hs

theorem Execution.grammar (h : Execution opts name text c) :
    ∃ tokens, Parse.tokens_stream name text = .ok tokens ∧
      Parse.Derives (Parse.parser_log_fuel tokens) (Parse.inputWord tokens) c.parsed := by
  have hp := h.2.2.1
  unfold Parse.parse_string at hp
  cases ht : Parse.tokens_stream name text with
  | error _ => rw [ht] at hp; contradiction
  | ok tokens =>
    rw [ht] at hp
    exact ⟨tokens, rfl, (Parse.parse_tokens_with_source_iff _ _ _ _ _).mp hp⟩

end LCC.Integration
