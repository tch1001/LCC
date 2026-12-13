/-
  Give accepted executions a source meaning without mentioning the LR parser,
  either compiler backend, a preprocessing fuel bound or compiled artifacts.
  Lexing, typedef classification and string concatenation are the real stages.
-/
import LCC.Cparser.ParseCompleteness
import LCC.Cparser.ParseFailure
import LCC.Cparser.TypedefProof
import LCC.Cparser.Preprocess.Unique
import LCC.Cparser.Preprocess.Complete
import LCC.Driver.Integration.Execution

namespace LCC.Integration

open Cparser

/-- The preprocessing relation supplies canonical text. A full grammar tree
    over the token stream supplies the Cabs term for direct evaluation. -/
def SourceReturns (env : Preprocess.Env) (name source : String) (result : Int32) : Prop :=
  ∃ text tokens ast, Preprocess.Translates env source text ∧
    Parse.tokens_stream name text = .ok tokens ∧ Parse.Accepts tokens ast ∧
    ElabProof.evalProgram ast = some result

variable {env : Preprocess.Env} {name source : String} {a b : Int32}

theorem SourceReturns.unique (ha : SourceReturns env name source a)
    (hb : SourceReturns env name source b) : a = b := by
  obtain ⟨_, _, _, pa, sa, ⟨ta, rfl⟩, ea⟩ := ha
  obtain ⟨_, _, _, pb, sb, ⟨tb, rfl⟩, eb⟩ := hb
  cases pa.unique pb
  cases Except.ok.inj (sa.symm.trans sb)
  rw [Parse.grammar_semantics_unique ta tb] at ea
  exact Option.some.inj (ea.symm.trans eb)

theorem SourceReturns.of_observe (h : observe env name source = some a) :
    SourceReturns env name source a := by
  obtain ⟨text, hp, hs⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ast, ha, heval⟩ := Option.bind_eq_some_iff.mp hs
  have ok : Parse.parse_string name text = .ok ast := by
    cases hp : Parse.parse_string name text <;> simp [hp, Except.toOption] at ha
    rw [ha]
  obtain ⟨raw, classified, tokens, hl, hc, hclass, hm, _, tree, ht, _⟩ :=
    Parse.ParsedWith.exact (Parse.parse_string_sound ok)
      Lexer.tokenize_eof Lexer.concatStringLiterals_eof
  exact ⟨text, tokens, ast, Preprocess.run_sound hp,
    (Parse.tokens_stream_iff ..).mpr ⟨raw, classified, hl, hc, hclass, hm⟩, ⟨tree, ht⟩, heval⟩

/-- Completeness here concerns observing a source term. It does not
    imply that elaboration, compilation or a later validator must succeed. -/
theorem SourceReturns.complete (h : SourceReturns env name source a) :
    Preprocess.Sufficient fun fuel => observe {env with fuel} name source = some a := by
  obtain ⟨text, tokens, ast, hp, hs, ht, he⟩ := h
  obtain ⟨_, _, hl, _, hclass, hm⟩ := (Parse.tokens_stream_iff ..).mp hs
  have eof := Lexer.concatStringLiterals_eof hm (hclass.terminated (Lexer.tokenize_eof hl))
  have ok := (Parse.parse_string_exact_iff hs eof ast).mpr ht
  obtain ⟨n, hrun⟩ := hp.complete
  refine ⟨n, fun fuel bound => ?_⟩
  simp [observe, hrun fuel bound, ok, Except.toOption, he]

theorem sourceReturns_iff :
    SourceReturns env name source a ↔ ∃ fuel, observe {env with fuel} name source = some a := by
  constructor
  · intro h
    obtain ⟨n, ok⟩ := h.complete
    exact ⟨n, ok n (Nat.le_refl _)⟩
  · rintro ⟨fuel, h⟩
    exact SourceReturns.of_observe (env := {env with fuel}) h

private theorem fresh {name text : String} {raw : List PreToken}
    (h : Lexer.Lexed name text raw) : ∀ t ∈ raw, Preparser.original t = t := by
  obtain ⟨body, rfl, _, hall⟩ := Lexer.Stream.wellFormed h
  intro t ht
  rcases List.mem_append.mp ht with h | h
  · have ho := hall t h
    cases t with
    | name => rfl
    | tok t => cases t <;> first | rfl | exact False.elim ho
  · cases List.mem_singleton.mp h
    rfl

/-- Pre-parser errors also recover the actual span or the implicit
    end fallback. The only inputs are the real successful tokenization
    and the actual failure of the classifier. -/
theorem preparser_failure {text : String} {raw : List PreToken} {e : Preparser.ParseError}
    (hl : Lexer.tokenize name text = .ok raw)
    (hc : Preparser.classifyDetailed raw = .error e) :
    ∃ located, Parse.Span.Scanned name text located ∧
      ((e.invalid ≠ none ∧ ∃ token ctx,
        located[e.tokenIndex]? = some token ∧
        e.invalid.map Preparser.original = some token.token ∧
        e.loc = (Preparser.preInfo token.token).2 ∧
        Parse.Span.Within text.utf8ByteSize (token.token = .tok (.EOF ())) token.span ∧
        Parse.Span.DiagnosticAt (located.map Lexer.LocatedPreToken.span)
          e.tokenIndex token.span ctx ∧
        Parse.parse_string name text = .error (ErrorReports.reportLocatedContext text
          { spans := ctx
            explanation := e.message ++ "\nPre-parser token: " ++
              Parse.preTokenDiagnosticText e.invalid ++ "." })) ∨
       (e.invalid = none ∧ e.tokenIndex = located.length ∧
        Parse.parse_string name text = .error (Parse.preparserLineFailureReport name text e))) := by
  obtain ⟨located, scan⟩ := Parse.Span.Scanned.of_projection hl (Lexer.runLocated_project {} name text)
    (fresh (Lexer.tokenize_sound hl)) (Lexer.tokenize_eof hl)
  have hraw := Except.ok.inj (scan.tokens.symm.trans hl)
  rw [← hraw] at hc
  refine ⟨located, scan, ?_⟩
  by_cases hi : e.invalid = none
  · exact .inr ⟨hi, Parse.Span.preparser_at_end scan hc hi⟩
  · obtain ⟨_, hr⟩ := scan.located
    obtain ⟨hb, _, hend⟩ := Lexer.runLocated_bounds hr
    exact .inl ⟨hi, Parse.Span.preparser_report scan (Parse.Span.widths_of_bounds hb hend) hc hi⟩

/-- Following successful lexing and classification, a failed LR parse
    identifies its actual token, diagnostic text and bounded byte span.
    The token stream alone supplies all upstream span prerequisites. -/
theorem parse_failure {text msg : String} {ts : List Parser.grammar.token}
    (ht : Parse.tokens_stream name text = .ok ts)
    (hf : Parse.parse_string name text = .error msg) :
    ∃ raw state t i spans invalid ctx,
      Parse.Span.Scanned name text raw ∧
      Parser.translation_unit_file (Parse.parser_log_fuel ts) (ts ++ Parse.eofBuffer) =
        .Fail_pr_full state t ∧
      Parse.parserFailureIndex ts (Parse.parser_log_fuel ts) = some i ∧ ts[i]? = some t ∧
      Parse.Span.Alignment raw ts spans ∧ Parse.locatedParserSpans name text ts = some spans ∧
      spans[i]? = some invalid ∧ Parse.Span.Within text.utf8ByteSize (t = .EOF ()) invalid ∧
      Parse.Span.DiagnosticAt spans i invalid ctx ∧
      msg = ErrorReports.reportLocatedContext text
        { spans := ctx
          state := some (Parse.parser_state_number state)
          explanation := Parse.parserFailureExplanation state t true } := by
  obtain ⟨raw, classified, hl, _, hc, hm⟩ := (Parse.tokens_stream_iff ..).mp ht
  have he := Lexer.tokenize_eof hl
  obtain ⟨located, scan⟩ := Parse.Span.Scanned.of_projection hl (Lexer.runLocated_project {} name text)
    (fresh (Lexer.tokenize_sound hl)) he
  obtain ⟨_, hr⟩ := scan.located
  obtain ⟨hb, hp, hend⟩ := Lexer.runLocated_bounds hr
  obtain ⟨state, tok, i, spans, bad, ctx, report⟩ := Parse.Span.failure_report scan
    (Parse.Span.widths_of_bounds hb hend) hp ht (Lexer.concatStringLiterals_eof hm (hc.terminated he)) hf
  exact ⟨located, state, tok, i, spans, bad, ctx, scan, report⟩

/-- Classification uses a complete resolution trace. Every typedef lookup
    has an earlier same-spelled declarator or names the built-in type. -/
theorem SourceReturns.resolution (h : SourceReturns env name source a) :
    ∃ text, ∃ (raw : List PreToken) (classified : List Parser.token), ∃ tokens ast ctx,
      Preprocess.Translates env source text ∧ Lexer.Lexed name text raw ∧
      Preparser.Resolution raw [] classified ctx ∧
      (∀ (i : Nat) id l, classified[i]? = some (.TYPEDEF_NAME (id, l)) →
        id = "__builtin_va_list" ∨ ∃ (kw decl : Nat), ∃ kl dl, kw < decl ∧ decl < i ∧
          raw[kw]? = some (.tok (.TYPEDEF kl)) ∧ raw[decl]? = some (.name id dl)) ∧
      Lexer.Merged classified tokens ∧ Parser.Terminated tokens ∧ Parse.Accepts tokens ast ∧
      ElabProof.evalProgram ast = some a := by
  obtain ⟨text, tokens, ast, hp, hs, ht, he⟩ := h
  obtain ⟨raw, classified, hl, hc, hclass, hm⟩ := (Parse.tokens_stream_iff ..).mp hs
  have eof := Lexer.tokenize_eof hl
  have endRaw : raw.getLast? = some (.tok (.EOF ())) := by
    obtain ⟨body, rfl, _⟩ := eof
    simp
  obtain ⟨ctx, resolution⟩ := Preparser.classifyDetailed_resolved hc endRaw
  have lex := Lexer.tokenize_sound hl
  exact ⟨text, raw, classified, tokens, ast, ctx, hp, lex, resolution,
    fun _ _ _ => Preparser.classifyDetailed_type_declared hc (fresh lex),
    Lexer.concatStringLiterals_sound hm, Lexer.concatStringLiterals_eof hm (hclass.terminated eof),
    ht, he⟩

variable {opts : Pipeline.Options} {fuel : Nat} {q : Asm.program}

theorem compile_returns [ExternalCalls] (h : compile opts fuel env name source = some q)
    (beh : ProgramBehavior) :
    ProgramBehaves (AsmexpandProof.semantics q) beh ↔
      ∃ r, SourceReturns env name source r ∧ beh = .Terminates E0 r := by
  rw [compile_behavior h]
  constructor
  · rintro ⟨r, hr, eq⟩
    exact ⟨r, .of_observe hr, eq⟩
  · rintro ⟨r, hr, eq⟩
    obtain ⟨_, _, _, _, _, _, _, ho, _⟩ := compile_sound h
    cases hr.unique (.of_observe ho)
    exact ⟨_, ho, eq⟩

/-- Every compatible byte-level run returns the unique source value.
    A real entry satisfying the layout exists by checkLeaf_runs. -/
theorem checkLeaf_returns [ExternalCalls] {obj exe : ByteArray} {o : Output}
    (h : checkLeaf opts fuel env name source obj exe = some o) :
    SourceReturns env name source o.result ∧
    ∃ s, Binary.Located ⟨o.names, o.program, obj, exe⟩ o.program.prog_main s ∧
      ∀ bias sp ra mem acc (n : Int32), Binary.Machine.Entry exe s.exe bias sp ra mem →
        (Binary.Machine.run 6 ⟨bias + s.exe.addr, sp, acc, mem⟩ =
          some ⟨ra, sp + 8, n.toNat, Binary.Machine.store mem (sp - 8) (sp + 8)⟩ ↔
            SourceReturns env name source n) := by
  obtain ⟨v, _, s, hl, _, _, _, run⟩ := checkLeaf_sound h
  have hr := SourceReturns.of_observe v.observation
  refine ⟨hr, s, hl, ?_⟩
  intro bias sp ra mem acc n entry
  rw [run _ _ _ _ acc entry]
  constructor
  · intro eq
    have same : o.result.toNat = n.toNat := congrArg Binary.Machine.State.rax (Option.some.inj eq)
    rwa [← BitVec.eq_of_toNat_eq same]
  · intro hn
    rw [hr.unique hn]

end LCC.Integration
