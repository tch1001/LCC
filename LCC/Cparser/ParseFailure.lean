/-
  LCC — Lean C Compiler
  Complete set of rejection cases for the preprocessed string API.
-/
import LCC.Cparser.ParseSpans

namespace LCC.Cparser.Parse

open Parser
open Lexer (LocatedPreToken)

namespace Span

/-- A pre-parser failure with a current token uses the raw (unmerged)
    span at that cursor. A lookahead may have classified the identifier,
    but cannot change its spelling or location. -/
theorem preparser_report {filename text : String} {raw : List LocatedPreToken}
    {e : Preparser.ParseError} (hs : Scanned filename text raw)
    (hw : Widths text.utf8ByteSize raw)
    (hf : Preparser.classifyDetailed (raw.map LocatedPreToken.token) = .error e)
    (hi : e.invalid ≠ none) :
    ∃ token ctx, raw[e.tokenIndex]? = some token ∧
      e.invalid.map Preparser.original = some token.token ∧
      e.loc = (Preparser.preInfo token.token).2 ∧
      Within text.utf8ByteSize (token.token = .tok (.EOF ())) token.span ∧
      DiagnosticAt (raw.map LocatedPreToken.span) e.tokenIndex token.span ctx ∧
      parse_string filename text = .error (ErrorReports.reportLocatedContext text
        { spans := ctx
          explanation := e.message ++ "\nPre-parser token: " ++
            preTokenDiagnosticText e.invalid ++ "." }) := by
  have ha := Preparser.classifyDetailed_failure hf
  have hlt : e.tokenIndex < raw.length := by
    simpa using Nat.lt_of_le_of_ne ha.bounds (mt ha.implicit_end.mpr hi)
  have hm := List.getElem_mem hlt
  have ht := List.getElem?_eq_getElem hlt
  have hspan : (raw.map LocatedPreToken.span)[e.tokenIndex]? =
      some raw[e.tokenIndex].span := by rw [List.getElem?_map, ht]; rfl
  obtain ⟨ctx, hctx, hb⟩ := diagnosticAt hspan
  obtain ⟨warnings, hl⟩ := hs.located
  refine ⟨_, _, ht, ?_, ?_, hw _ hm, hctx, ?_⟩
  · rw [ha.current, List.getElem?_map, ht, Option.map_some, Option.map_some, hs.names _ hm]
  · rw [ha.location, List.getElem?_map, ht]
    rfl
  · rw [parse_string_preparser_report hl hs.tokens hf, hb]

/-- The implicit end case has no raw token. It selects the line fallback. -/
theorem preparser_at_end {filename text : String} {raw : List LocatedPreToken}
    {e : Preparser.ParseError} (hs : Scanned filename text raw)
    (hf : Preparser.classifyDetailed (raw.map LocatedPreToken.token) = .error e)
    (hi : e.invalid = none) :
    e.tokenIndex = raw.length ∧ parse_string filename text =
      .error (preparserLineFailureReport filename text e) := by
  have hend : e.tokenIndex = raw.length := by
    simpa using (Preparser.classifyDetailed_failure hf).implicit_end.mp hi
  obtain ⟨_, hl⟩ := hs.located
  refine ⟨hend, ?_⟩
  rw [parse_string_preparser_report hl hs.tokens hf]
  simp [spanBufferAt, hend]

end Span

private theorem inputWord_cursor {ts : List token} {i : Nat}
    (hb : i ≤ ts.length) (hp : ∀ k < i, ts[k]? ≠ some (.EOF ())) :
    (inputWord ts)[i]? = some (ts[i]?.getD (.EOF ())) := by
  induction ts generalizing i with
  | nil =>
    have : i = 0 := by simpa using hb
    subst i
    rfl
  | cons t ts ih =>
    rw [inputWord]
    cases i with
    | zero => split <;> rfl
    | succ i =>
      have hn : t ≠ .EOF () := by
        intro he
        exact hp 0 (Nat.succ_pos _) (by simp [he])
      rw [if_neg hn]
      exact ih (Nat.le_of_succ_le_succ hb) (fun k hk => hp (k+1) (Nat.succ_lt_succ hk))

/-- A real error at one of the four compiler stages. The final case
    includes a failing LR action on a token in the canonical input word.
    The automatic fuel policy admits no additional timeout case. -/
inductive Rejection (filename text : String) : String → Prop
  | lexical {message} : Lexer.tokenize filename text = .error message →
      Rejection filename text message
  | preparser {raw e} : Lexer.tokenize filename text = .ok raw →
      Preparser.classifyDetailed raw = .error e → Preparser.AtCursor raw e →
      Rejection filename text (preparserFailureReport filename text e)
  | literals {raw classified e} : Lexer.tokenize filename text = .ok raw →
      Preparser.classifyDetailed raw = .ok classified → Preparser.Classified raw classified →
      Lexer.concatStringLiterals classified = .error e →
      Rejection filename text (toString e)
  | grammar {ts : List Parser.grammar.token} {s t} {i : Nat} :
      tokens_stream filename text = .ok ts →
      translation_unit_file (parser_log_fuel ts) (ts ++ eofBuffer) = .Fail_pr_full s t →
      parserFailureIndex ts (parser_log_fuel ts) = some i →
      (inputWord ts)[i]? = some t →
      Rejection filename text (locatedParserFailureReport filename text ts (parser_log_fuel ts) s t)

theorem parse_string_error_iff (filename text message : String) :
    parse_string filename text = .error message ↔ Rejection filename text message := by
  constructor
  · intro hf
    cases hl : Lexer.tokenize filename text with
    | error m =>
      simp only [parse_string, tokens_stream, hl, bind, Except.bind, Except.error.injEq] at hf
      exact hf ▸ Rejection.lexical hl
    | ok raw =>
      cases hc : Preparser.classifyDetailed raw with
      | error e =>
        simp only [parse_string, tokens_stream, hl, hc, bind, Except.bind, Except.error.injEq] at hf
        exact hf ▸ Rejection.preparser hl hc (Preparser.classifyDetailed_failure hc)
      | ok classified =>
        have he := Preparser.classifyDetailed_sound hc
        cases hm : Lexer.concatStringLiterals classified with
        | error e =>
          simp only [parse_string, tokens_stream, hl, hc, hm, bind, Except.bind, pure,
            Except.pure, Except.error.injEq] at hf
          exact hf ▸ Rejection.literals hl hc he hm
        | ok ts =>
          have ht := (tokens_stream_iff filename text ts).mpr ⟨raw, classified, hl, hc, he, hm⟩
          obtain ⟨s, t, hp⟩ := parse_string_failure ht hf
          have hr := parserFailureIndex_spec ts (parser_log_fuel ts)
          rw [hp] at hr
          obtain ⟨i, hi, htok⟩ := hr
          obtain ⟨hb, hprefix⟩ := parserFailureIndex_bounds hi
          rw [parse_string_lr_failure ht hp] at hf
          cases hf
          exact .grammar ht hp hi ((inputWord_cursor hb hprefix).trans (congrArg some htok.symm))
  · intro h
    cases h with
    | lexical hl => simp [parse_string, tokens_stream, hl, bind, Except.bind]
    | preparser hl hc _ => simp [parse_string, tokens_stream, hl, hc, bind, Except.bind]
    | literals hl hc _ hm =>
      simp [parse_string, tokens_stream, hl, hc, hm, bind, Except.bind, pure, Except.pure]
    | grammar ht hp _ _ => exact parse_string_lr_failure ht hp

/-- All rejection cases of the preprocessed text API, including the
    filter that runs before any lexing takes place. -/
theorem parse_preprocessed_text_error_iff (filename text message : String) :
    parse_preprocessed_text filename text = .error message ↔
      check_preprocessed filename text = .error message ∨
      PhaseChecked text ∧ Rejection filename text message := by
  unfold parse_preprocessed_text
  cases hc : check_preprocessed filename text with
  | ok checked =>
    obtain ⟨rfl, hp⟩ := (check_preprocessed_iff ..).mp hc
    simp [bind, Except.bind, hp, parse_string_error_iff]
  | error err =>
    have hp : ¬PhaseChecked text := by
      intro h
      cases hc.symm.trans ((check_preprocessed_iff filename text text).mpr ⟨rfl, h⟩)
    simp [bind, Except.bind, hp]

end LCC.Cparser.Parse
