/-
  Derive success of the real driver frontend on a direct Cabs grammar.
  The only transformation checks inspect the C-to-C stages and transformed
  source syntax, before lowering to Csyntax.
-/
import LCC.Cparser.ElabDirect
import LCC.Cparser.ParseProof
import LCC.Cparser.TransformDriverProof
import LCC.Cfrontend.C2CLocalCheck
import LCC.Driver.Integration.Capture
import LCC.Driver.Integration.Candidate

namespace LCC.Integration

open Cparser Cfrontend Driver.FrontendHook Cparser.Diagnostics

private theorem step {α β : Type} {m : Diag α} {f : α → Diag β}
    {a : α} {d d' : DiagState} (h : Diag.run m d = .ok (a, d')) :
    Diag.run (m >>= f) d = Diag.run (f a) d' := by
  change ((Diag.run m d) >>= fun (a, t) => Diag.run (f a) t) = _
  rw [h]
  rfl

private theorem checkpoint (d : DiagState) (hd : d.num_errors = 0) :
    Diag.run check_errors d = .ok ((), d) := by
  unfold check_errors
  rw [step (m := get) (d := d) (a := d) (d' := d) rfl]
  simp only [hd, Nat.lt_irrefl, if_false]
  rfl

private def start (opts : Pipeline.Options) : DiagState :=
  DiagState.reset { opts.diagnostics with messages := #[] }

private def replay (st : Elab.ElabState) : Elab.ElabState :=
  { st with debugState := Cleanup.replayRemovalEvents st.cleanupRemovalEvents st.debugState }

/-- All recorded stages in this predicate precede the C2C call. -/
def ready (opts : Pipeline.Options) (name : String) (ast : List definition) : Bool :=
  match Diag.run ((Elab.elab_file ast).run (elabInput opts.flags name)) (start opts) with
  | .error _ => false
  | .ok ((p, st), d) =>
    match traceTransforms opts.flags initialEnvironment.1 (replay st) p d with
    | .error _ => false
    | .ok (t, d') => d'.num_errors == 0 && t.check p && C2CProof.Direct.localProgram t.result.program

/-- Parser success, source grammar, source evaluation and checks ending
    before conversion imply actual driver success and full Csem agreement.
    There is no successful frontend or converter premise. -/
theorem frontend_success [ExternalCalls] {opts : Pipeline.Options} {name text : String}
    {ast : List definition} {n : Int32}
    (mainName : opts.flags.main_function_name = "main")
    (hp : Parse.parse_preprocessed_text name text = .ok ast)
    (hd : ElabProof.direct ast)
    (hv : ElabProof.evalProgram ast = some n)
    (hr : ready opts name ast) :
    ∃ c, Execution opts name text c ∧ c.parsed = ast ∧
      ∀ b, ProgramBehaves (Csem.semantics c.tr.csyntax) b ↔ b = .Terminates E0 n := by
  obtain ⟨phase, parse⟩ := Parse.parse_preprocessed_text_sound hp
  have checked := (Parse.check_preprocessed_iff name text text).mpr ⟨rfl, phase⟩
  have parsed := (Parse.parse_string_iff ..).mpr parse
  obtain ⟨p, st, hs, _, _, he⟩ := ElabProof.direct_run hd (st := elabInput opts.flags name) rfl (start opts)
  rw [ready, hs] at hr
  dsimp only at hr
  split at hr <;> try contradiction
  rename_i t d ht
  simp only [Bool.and_eq_true, beq_iff_eq] at hr
  obtain ⟨⟨err, passes⟩, localShape⟩ := hr
  obtain ⟨u, s, k, b, r⟩ := TransformTrace.check_sound passes
  have after : CSemantics.evalProgram t.result.program = some n := by
    rw [← r, ← b, ← k, ← s, ← u, ← he, hv]
  have action : Diag.run (transformWithDebug opts.flags initialEnvironment.1 (replay st) p)
      (start opts) = .ok (t.result, d) := by
    rw [← traceTransforms_erase]
    change Except.map (fun r => (TransformTrace.result r.1, r.2))
      (traceTransforms opts.flags initialEnvironment.1 (replay st) p (start opts)) = _
    rw [ht]
    rfl
  obtain ⟨q, state, hc, correct⟩ := C2CProof.Direct.convertLocal_correct localShape after
    t.result.unblockEvents (conversionInput opts.flags (replay st)) rfl mainName d
  let tr : Translation := ⟨t.result.program, q, replay st, t.result.unblockEvents, state⟩
  refine ⟨⟨ast, p, tr, d.reset⟩, ⟨?_, checked, parsed, st, start opts, d, hs, rfl, rfl, action, err, hc⟩,
    rfl, correct⟩
  change run (frontend opts) name text = .ok (tr, d.reset)
  unfold run translate
  erw [step (m := reset) (d' := start opts) (a := ()) rfl]
  simp only [checked, parsed, pure_bind]
  erw [step hs, step (checkpoint (start opts) rfl), step action, step (checkpoint d err)]
  erw [step (m := (C2C.convertProgramWithDebugEvents initialEnvironment.1 C2C.process_pragma
    t.result.unblockEvents t.result.program).run (conversionInput opts.flags (replay st))) hc]
  rfl

/-- A source derivation in the admitted grammar suffices to construct a
    successful driver run on the canonical text. The LR parser has no
    acceptance or fuel premise. -/
theorem frontend_from_grammar [ExternalCalls] {opts : Pipeline.Options} {env : Preprocess.Env}
    {name source text : String} {tokens : List Parser.token}
    {ast : List definition} {n : Int32}
    (mainName : opts.flags.main_function_name = "main")
    (prep : Preprocess.Translates env source text)
    (stream : Parse.tokens_stream name text = .ok tokens)
    (tree : Parse.Accepts tokens ast)
    (hd : ElabProof.direct ast)
    (hv : ElabProof.evalProgram ast = some n)
    (hr : ready opts name ast) :
    SourceReturns env name source n ∧
    ∃ c, Execution opts name text c ∧ c.parsed = ast ∧
      ∀ b, ProgramBehaves (Csem.semantics c.tr.csyntax) b ↔ b = .Terminates E0 n := by
  obtain ⟨_, _, hl, _, hclass, hm⟩ := (Parse.tokens_stream_iff ..).mp stream
  have eof := Lexer.concatStringLiterals_eof hm (hclass.terminated (Lexer.tokenize_eof hl))
  have ok := (Parse.parse_string_exact_iff stream eof ast).mpr tree
  have parsed := (Parse.parse_preprocessed_text_iff ..).mpr
    ⟨prep.no_splices, Parse.parse_string_sound ok⟩
  exact ⟨⟨text, tokens, ast, prep, stream, tree, hv⟩, frontend_success mainName parsed hd hv hr⟩

end LCC.Integration
