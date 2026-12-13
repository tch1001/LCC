/-
  LCC — Lean C Compiler
  Port of the parsing/file-I/O portion of `cparser/Parse.ml`.

  The lexer and typedef pre-parser are pure Lean functions.  This module
  supplies the missing bridge to the verified LR parser: it merges adjacent
  string literals, builds the infinite parser buffer, exposes text/file
  entry points, and checks the translation-phase invariant expected of a
  preprocessed C file.  Elaboration and source-to-source transformations are
  deliberately separate because their active ports live in `Elab.lean` and
  `C2C.lean`.
-/
import LCC.Cparser.Lexer
import LCC.Cparser.Preparser
import LCC.Cparser.Parser
import LCC.Cparser.DeLexer
import LCC.Cparser.ErrorReports
import LCC.MenhirLib.Interpreter
import LCC.Cparser.Diagnostics
import LCC.Cparser.Unblock
import LCC.Cparser.SwitchNorm
import LCC.Cparser.PackedStructs
import LCC.Cparser.StructPassing
import LCC.Cparser.Rename

namespace LCC.Cparser.Parse

open LCC.Cparser
open LCC.Cparser.Parser
open LCC.MenhirLib
open LCC.Cparser.Diagnostics

/-! ## Preprocessed-source checks -/

private def startsWithChars : List Char → List Char → Bool
  | [], _ => true
  | _ :: _, [] => false
  | c :: cs, d :: ds => c == d && startsWithChars cs ds

private def containsChars (needle : List Char) (haystack : List Char) : Bool :=
  if needle.isEmpty then
    true
  else
    match haystack with
    | [] => false
    | _ :: rest => startsWithChars needle haystack || containsChars needle rest
termination_by haystack.length

private def containsText (needle text : String) : Bool :=
  containsChars needle.toList text.toList

/-- CompCert's `Parse.check_preprocessed`: reject backslash-newline and
    trigraph-backslash-newline sequences that a real preprocessor must have
    removed before the C parser is called. -/
def check_preprocessed (filename text : String) : Except String String :=
  if containsText "\\\n" text then
    .error s!"{filename}: illegal backslash-newline sequence in preprocessed source"
  else if containsText "??/\n" text then
    .error s!"{filename}: illegal ??/-newline sequence in preprocessed source"
  else
    .ok text

/-- Exact text condition enforced by this driver. It does not characterize
    the other operations of the external C preprocessor. -/
def PhaseChecked (text : String) : Prop :=
  ¬ List.IsInfix "\\\n".toList text.toList ∧
  ¬ List.IsInfix "??/\n".toList text.toList

private theorem startsWithChars_spec (needle text : List Char) :
    startsWithChars needle text = true ↔ List.IsPrefix needle text := by
  induction needle generalizing text with
  | nil => simp [startsWithChars]
  | cons c cs ih =>
    cases text <;> simp [startsWithChars, ih]

private theorem containsChars_spec (needle text : List Char) :
    containsChars needle text = true ↔ List.IsInfix needle text := by
  cases needle with
  | nil => rw [containsChars.eq_def]; simp
  | cons c cs =>
    induction text with
    | nil => rw [containsChars]; simp
    | cons t ts ih =>
      rw [containsChars]
      simp only [List.isEmpty_cons, Bool.false_eq_true, if_false, Bool.or_eq_true,
        startsWithChars_spec, ih, List.infix_cons_iff]

theorem check_preprocessed_iff (filename text checked : String) :
    check_preprocessed filename text = .ok checked ↔ checked = text ∧ PhaseChecked text := by
  unfold check_preprocessed containsText PhaseChecked
  simp only [containsChars_spec]
  split
  · rename_i h
    exact ⟨fun e => by contradiction, fun e => False.elim (e.2.1 h)⟩
  · rename_i h
    split
    · rename_i h'
      exact ⟨fun e => by contradiction, fun e => False.elim (e.2.2 h')⟩
    · rename_i h'
      simp only [Except.ok.injEq, h, h', not_false_eq_true, and_true]
      exact eq_comm

/-- The ordinary splice diagnostic has priority if both occur. -/
theorem check_preprocessed_error_iff (filename text message : String) :
    check_preprocessed filename text = .error message ↔
      (List.IsInfix "\\\n".toList text.toList ∧
        message = s!"{filename}: illegal backslash-newline sequence in preprocessed source") ∨
      (¬List.IsInfix "\\\n".toList text.toList ∧ List.IsInfix "??/\n".toList text.toList ∧
        message = s!"{filename}: illegal ??/-newline sequence in preprocessed source") := by
  unfold check_preprocessed containsText
  simp only [containsChars_spec]
  split
  · rename_i h
    simp at h
    simp [h, eq_comm]
  · rename_i h
    split <;> rename_i h' <;> simp at h h' <;> simp [h, h', eq_comm]

/-! ## Lexer/pre-parser to verified-parser bridge -/

/-- Source-oriented spelling of a verified-parser token.  Payload-bearing
    tokens retain their actual identifier where possible; generated terminal
    names are decoded with the same table as CompCert's `deLexer`. -/
private def tokenSourceText (tok : token) : String :=
  match tok with
  | .VAR_NAME (id, _) | .TYPEDEF_NAME (id, _) | .OTHER_NAME (id, _) => id
  | .EOF _ => "end of input"
  | _ =>
      let diagnosticName := Lexer.tokenToString tok
      (DeLexer.tokenText diagnosticName).getD diagnosticName

private def preTokenSourceText : Option PreToken → String
  | none => "end of input"
  | some (.name id _) => id
  | some (.tok tok) => tokenSourceText tok

def preTokenDiagnosticText : Option PreToken → String
  | none => "EOF"
  | some (.name id location) => s!"NAME({id})@{location.lineno}"
  | some (.tok (.EOF _)) => "EOF"
  | some (.tok tok) =>
      s!"{Lexer.tokenToString tok}@{(Preparser.tokInfo tok).2.lineno}"

private def sourceEndPosition (text : String) : Nat × Nat :=
  text.toUTF8.toList.foldl (fun (line, column) (byte : UInt8) =>
    if byte.toNat == 10 then (line + 1, 1) else (line, column + 1)) (1, 1)

private def sourcePosition (filename : String) (text : Option String)
    (location : Option loc) : String × Nat × Option Nat :=
  match location with
  | some location =>
      let actualFilename := if location.filename.isEmpty then filename else location.filename
      (actualFilename, location.lineno, none)
  | none =>
      match text with
      | some source =>
          let (line, column) := sourceEndPosition source
          (filename, line, some column)
      | none => (filename, 0, none)

private def tokenLocation? : token → Option loc
  | .EOF _ => none
  | tok => some (Preparser.tokInfo tok).2

private def preTokenLocation? : Option PreToken → Option loc
  | none | some (.tok (.EOF _)) => none
  | some token => some (Preparser.preInfo token).2

def errorPosition (position : Lexer.SourcePosition) : ErrorReports.Position :=
  { filename := position.filename
    line := position.line
    beginningOfLine := position.beginningOfLine
    character := position.byteOffset }

def errorSpan (span : Lexer.TokenSpan) : ErrorReports.Position × ErrorReports.Position :=
  (errorPosition span.start, errorPosition span.stop)

def spanBufferAt (spans : List Lexer.TokenSpan) (index : Nat) :
    Option (ErrorReports.Buffer (ErrorReports.Position × ErrorReports.Position)) := do
  let invalid ← spans[index]?
  match index with
  | 0 => pure (.One (errorSpan invalid))
  | previousIndex + 1 =>
      let previous ← spans[previousIndex]?
      pure (.Two (errorSpan previous) (errorSpan invalid))

def preparserLineFailureReport (filename text : String)
    (error : Preparser.ParseError) : String :=
  let invalidText := preTokenSourceText error.invalid
  let tokenBuffer := match error.previous with
    | none => ErrorReports.Buffer.One invalidText
    | some previous => .Two (tokenSourceText previous) invalidText
  let (actualFilename, line, column) :=
    sourcePosition filename (some text) (preTokenLocation? error.invalid)
  ErrorReports.reportLineContext (some text)
    { filename := actualFilename
      line := line
      column := column
      tokens := tokenBuffer
      explanation := error.message ++ "\nPre-parser token: " ++
        preTokenDiagnosticText error.invalid ++ "." }

def preparserFailureReport (filename text : String)
    (error : Preparser.ParseError) : String :=
  let fallback := preparserLineFailureReport filename text error
  match Lexer.runLocated {} filename text with
  | .error _ => fallback
  | .ok (tokens, _) =>
      match spanBufferAt (tokens.map (·.span)) error.tokenIndex with
      | none => fallback
      | some spans =>
          ErrorReports.reportLocatedContext text
            { spans
              explanation := error.message ++ "\nPre-parser token: " ++
                preTokenDiagnosticText error.invalid ++ "." }

/-- `Lexer.tokens_stream`: lex, classify typedef names, and merge adjacent
    string literals before feeding the verified parser. -/
def tokens_stream (filename text : String) : Except String (List token) := do
  let preTokens ← Lexer.tokenize filename text
  let classified ← match Preparser.classifyDetailed preTokens with
    | .ok tokens => pure tokens
    | .error error => .error (preparserFailureReport filename text error)
  match Lexer.concatStringLiterals classified with
  | .ok tokens => pure tokens
  | .error error => .error (toString error)

structure LocatedToken where
  token : token
  span : Lexer.TokenSpan

private def eofToken : token := .EOF ()

structure LocatedStringRun where
  location : loc
  contents : List (encoding × List char_code)
  span : Lexer.TokenSpan
  rest : List Lexer.LocatedPreToken

def takeLocatedStringRun : List Lexer.LocatedPreToken → Option LocatedStringRun
  | [] => none
  | first :: rest =>
      match first.token with
      | .tok (.STRING_LITERAL ((firstEncoding, firstContents), location)) =>
          let rec go (values : List (encoding × List char_code))
              (stop : Lexer.SourcePosition) : List Lexer.LocatedPreToken → LocatedStringRun
            | located :: locatedRest =>
                match located.token with
                | .tok (.STRING_LITERAL ((nextEncoding, nextContents), _)) =>
                    go ((nextEncoding, nextContents) :: values) located.span.stop locatedRest
                | _ =>
                    { location
                      contents := values.reverse
                      span := { start := first.span.start, stop }
                      rest := located :: locatedRest }
            | [] =>
                { location
                  contents := values.reverse
                  span := { start := first.span.start, stop }
                  rest := [] }
          some (go [(firstEncoding, firstContents)] first.span.stop rest)
      | _ => none

def preTokenMatches (expected : token) : PreToken → Bool
  | .name id location =>
      match expected with
      | .VAR_NAME (expectedId, expectedLocation)
      | .TYPEDEF_NAME (expectedId, expectedLocation)
      | .OTHER_NAME (expectedId, expectedLocation) =>
          id == expectedId && location == expectedLocation
      | _ => false
  | .tok actual => decide (actual = expected)

/-- Attach lexer spans directly to an already classified parser stream.
    Identifier classifications are accepted from `expected`; all source
    spelling and locations must still match.  String runs are merged before
    comparison, so this also works when the malformed source cannot be
    classified by the pre-parser a second time. -/
def attachLocatedParserTokens : List token → List Lexer.LocatedPreToken →
    Option (List LocatedToken)
  | [], [] => some []
  | expected :: expectedRest, located =>
      match expected with
      | .STRING_LITERAL _ => do
          let run ← takeLocatedStringRun located
          let (encoding, contents) ← (Lexer.mergeRun run.location run.contents).toOption
          let actual := token.STRING_LITERAL ((encoding, contents), run.location)
          if decide (actual = expected) then
            let rest ← attachLocatedParserTokens expectedRest run.rest
            pure ({ token := expected, span := run.span } :: rest)
          else
            none
      | _ =>
          match located with
          | [] => none
          | first :: locatedRest =>
              if preTokenMatches expected first.token then do
                let rest ← attachLocatedParserTokens expectedRest locatedRest
                pure ({ token := expected, span := first.span } :: rest)
              else
                none
  | [], _ => none

def hasTrailingEof : List token → Bool
  | [] => false
  | [.EOF _] => true
  | _ :: rest => hasTrailingEof rest

def withTrailingEof (tokens : List token) : List token :=
  if hasTrailingEof tokens then tokens else tokens ++ [eofToken]

def locatedParserSpans (filename text : String) (expected : List token) :
    Option (List Lexer.TokenSpan) := do
  let (locatedPreTokens, _) ← (Lexer.runLocated {} filename text).toOption
  let located ← attachLocatedParserTokens (withTrailingEof expected) locatedPreTokens
  pure (located.map (·.span))

private def nthOrEof : List token → Nat → token
  | [], _ => eofToken
  | token :: _, 0 => token
  | _ :: rest, n + 1 => nthOrEof rest n

@[noinline] private def bufferOfArray (tokens : Array token) : Interpreter.Buffer grammar :=
  Interpreter.Buffer.ofFn (fun index => tokens[index]?.getD eofToken)

/-- Turn the finite token list into the stream-shaped buffer expected by the
    kernel-checked Menhir interpreter.  EOF is repeated beyond the list, as
    in CompCert's coinductive `buffer_end`. -/
private def bufferOfList (tokens : List token) : Interpreter.Buffer grammar :=
  bufferOfArray tokens.toArray

private theorem bufferOfList_spec (tokens : List token) (index : Nat) :
    (bufferOfList tokens).buf index = nthOrEof tokens index := by
  simp only [bufferOfList, bufferOfArray, Interpreter.Buffer.buf_ofFn, List.getElem?_toArray]
  induction tokens generalizing index with
  | nil => rfl
  | cons first rest inductionHypothesis =>
      cases index with
      | zero => rfl
      | succ index => exact inductionHypothesis index

/-- Infinite suffix used by the finite-token interface. -/
def eofBuffer : Interpreter.Buffer grammar := Interpreter.Buffer.ofFn (fun _ => .EOF ())

private theorem bufferOfList_eq (tokens : List grammar.token) :
    bufferOfList tokens = tokens ++ eofBuffer := by
  apply Interpreter.Buffer.ext
  funext i
  rw [bufferOfList_spec]
  induction tokens generalizing i with
  | nil => simp only [nthOrEof, Interpreter.nil_app_buf, eofBuffer,
      Interpreter.Buffer.buf_ofFn, eofToken]
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i =>
      rw [Interpreter.cons_app_buf, Interpreter.Buffer.buf_cons_succ]
      exact ih i

def parserStepShifts (stack : Interpreter.stack Parser.automaton)
    (buffer : Interpreter.Buffer Parser.grammar) : Bool :=
  match Parser.automaton.action_table
      (Interpreter.state_of_stack Parser.automaton .Init'0 stack) with
  | .Default_reduce_act _ => false
  | .Lookahead_act action =>
      match action (Parser.grammar.token_term buffer.head) with
      | .Shift_act _ _ => true
      | .Reduce_act _ | .Fail_act => false

/-- Current cursor in the diagnostic replay. -/
def replayBuffer (buffer : Interpreter.Buffer grammar) (tokenIndex : Nat) :
    Interpreter.Buffer grammar :=
  Interpreter.Buffer.ofFn (fun index => buffer.buf (tokenIndex + index))

def traceParserFailure :
    (steps tokenIndex : Nat) →
    (stack : Interpreter.stack Parser.automaton) →
    (buffer : Interpreter.Buffer Parser.grammar) →
    Interpreter.thunkP
      (Interpreter.StackInvariant Parser.automaton .Init'0 stack) →
    Option Nat
  | 0, _, _, _, _ => none
  | steps + 1, tokenIndex, stack, buffer, invariant =>
      let currentBuffer := replayBuffer buffer tokenIndex
      let shifted := parserStepShifts stack currentBuffer
      match Interpreter.parse_fix Parser.automaton
          (Validator_safe.safe_is_validator Parser.automaton Parser.parser_safe) .Init'0
          stack currentBuffer 0 invariant with
      | ⟨.Fail_sr_full _ _, _⟩ => some tokenIndex
      | ⟨.Accept_sr _ _, _⟩ => none
      | ⟨.Progress_sr nextStack nextBuffer, preserves⟩ =>
          traceParserFailure steps (if shifted then tokenIndex + 1 else tokenIndex)
            nextStack buffer (fun _ => preserves nextStack nextBuffer rfl)

def parserFailureIndex (tokens : List token) (logFuel : Nat) : Option Nat :=
  traceParserFailure (2 ^ logFuel) 0 [] (bufferOfList tokens)
    (fun _ => Interpreter.parse_subproof Parser.automaton .Init'0)

theorem parserFailureIndex_eq (tokens : List grammar.token) (logFuel : Nat) :
    parserFailureIndex tokens logFuel =
      traceParserFailure (2 ^ logFuel) 0 [] (tokens ++ eofBuffer)
        (fun _ => Interpreter.parse_subproof Parser.automaton .Init'0) := by
  rw [parserFailureIndex, bufferOfList_eq]

/-- The parser's fuel is a logarithmic-step exponent.  The old port used the
    fixed constant `50`, which made the entry point silently size-limited even
    though the verified Menhir completeness theorem accepts arbitrary fuel.
    Retaining that baseline and adding the base-2 logarithm of the token count
    gives a total, kernel-reducible policy that grows with the input without
    turning the exponent into a linear quantity.  The `+ 1` handles the empty
    token list without a special case. -/
def parser_log_fuel (tokens : List token) : Nat :=
  50 + Nat.log2 (tokens.length + 1)

theorem parser_log_fuel_mono {tokens₁ tokens₂ : List token}
    (h : tokens₁.length ≤ tokens₂.length) :
    parser_log_fuel tokens₁ ≤ parser_log_fuel tokens₂ := by
  unfold parser_log_fuel
  apply Nat.add_le_add_left
  have h₁ : tokens₁.length + 1 ≠ 0 := Nat.succ_ne_zero _
  have h₂ : tokens₂.length + 1 ≠ 0 := Nat.succ_ne_zero _
  exact (Nat.le_log2 h₂).2
    (Nat.le_trans (Nat.log2_self_le h₁) (Nat.add_le_add_right h 1))

/-- Recover Menhir's original numeric state from the compact verified-parser
    representation.  The generated Coq automaton numbers the initial state
    `0` and non-initial states `1 .. 665`, with unreachable state `410`
    omitted.  The Lean translation stores those non-initial states in reverse
    `Numbered.inj` order as `Fin 664`; this is the inverse of that compression,
    not merely `Fin.val`.

    These are verified-parser state numbers.  They must not be used to index
    `PreParserMessages`, whose numbers belong to CompCert's distinct
    diagnostic pre-parser automaton. -/
def parser_state_number : Parser.state → Nat
  | .Init _ => 0
  | .Ninit state =>
      if state.val < 255 then 665 - state.val else 664 - state.val

private def terminalSourceTexts : List String :=
  ["+=", "_Alignas", "__alignof__", "&", "&&", "&=", "__asm", "__attribute",
   "auto", "!", "|", "||", "break", "__builtin_offsetof", "__builtin_va_arg",
   "case", "char", ":", ",", "const", "constant", "continue", "--", "default",
   "/=", "do", ".", "double", "...", "else", "enum", "end of input", "=", "==",
   "extern", "float", "_Float16", "for", "_Generic", ">=", "goto", ">", "^", "if",
   "++", "inline", "int", "{", "[", "<<", "<<=", "<=", "long", "(", "<", "-",
   "%=", "*=", "!=", "_Noreturn", "|=", "identifier", "__packed__", "%", "+",
   "#pragma", "->", "?", "}", "]", "register", "restrict", "return", ">>", ">>=",
   ")", ";", "short", "signed", "sizeof", "/", "*", "static", "_Static_assert",
   "string literal", "struct", "-=", "switch", "~", "typedef", "typedef name", "_Bool",
   "union", "unsigned", "identifier", "void", "volatile", "while", "^="]

/-- Source-oriented names of the terminals for which the failing verified
    parser state has an immediate shift or reduce action.  This is exact state
    context from the generated LR table; it does not attempt to reconstruct
    the unavailable semantic stack. -/
def parser_state_lookaheads (state : Parser.state) : List String :=
  match Parser.automaton.action_table state with
  | .Default_reduce_act _ => []
  | .Lookahead_act action =>
      (List.range 99).filterMap fun index =>
        let terminal := Parser.terminalSurj index
        match action terminal with
        | .Fail_act => none
        | .Shift_act _ _ | .Reduce_act _ =>
            terminalSourceTexts[Parser.terminalInj terminal]?

private def parserStateContext (state : Parser.state) : String :=
  match parser_state_lookaheads state with
  | [] => ""
  | lookaheads =>
      "Immediate parser actions exist for: " ++ String.intercalate ", " lookaheads ++ ".\n"

def parserFailureExplanation (state : Parser.state) (tok : token)
    (hasSpan : Bool) : String :=
  s!"Verified parser rejected lookahead token {Lexer.tokenToString tok}.\n" ++
    parserStateContext state ++
    if hasSpan then
      "Parser-stack fragments are unavailable in ParseResult."
    else
      "Parser-stack fragments and the token byte span are unavailable in ParseResult."

private def parserFailureReport (filename : String) (text : Option String)
    (state : Parser.state) (tok : token) : String :=
  let (actualFilename, line, column) :=
    sourcePosition filename text (tokenLocation? tok)
  ErrorReports.reportLineContext text
    { filename := actualFilename
      line := line
      column := column
      tokens := .One (tokenSourceText tok)
      state := some (parser_state_number state)
      explanation := parserFailureExplanation state tok false }

def locatedParserFailureReport (filename text : String)
    (tokens : List token) (logFuel : Nat) (state : Parser.state) (tok : token) : String :=
  let fallback := parserFailureReport filename (some text) state tok
  match parserFailureIndex tokens logFuel with
  | none => fallback
  | some tokenIndex =>
      match locatedParserSpans filename text tokens >>= (spanBufferAt · tokenIndex) with
      | none => fallback
      | some spans =>
          ErrorReports.reportLocatedContext text
            { spans
              state := some (parser_state_number state)
              explanation := parserFailureExplanation state tok true }

private def parseTokensCore (filename : String) (text : Option String)
    (tokens : List token) (logFuel : Nat) : Except String (List definition) :=
  match Parser.translation_unit_file logFuel (bufferOfList tokens) with
  | .Parsed_pr ast _ => pure ast
  | .Fail_pr_full state tok =>
      .error (parserFailureReport filename text state tok)
  | .Timeout_pr =>
      .error s!"{filename}: parser timed out"

private def parseSourceTokensCore (filename text : String)
    (tokens : List token) (logFuel : Nat) : Except String (List definition) :=
  match Parser.translation_unit_file logFuel (bufferOfList tokens) with
  | .Parsed_pr ast _ => pure ast
  | .Fail_pr_full state tok =>
      .error (locatedParserFailureReport filename text tokens logFuel state tok)
  | .Timeout_pr =>
      .error s!"{filename}: parser timed out"

/-- Source-aware token-list parser.  Successful behavior is identical to
    `parse_tokens`; on failure an opt-in located lexer pass validates the
    supplied token stream against the source and recovers exact spans.  If the
    two do not correspond, the report honestly falls back to token-carried
    lines (and a physical EOF position). -/
def parse_tokens_with_source (filename text : String) (tokens : List token)
    (logFuel : Nat) : Except String (List definition) :=
  parseSourceTokensCore filename text tokens logFuel

/-- Parse an already-tokenized preprocessed source with explicit parser fuel.
    Keeping this boundary public lets callers with a known parse-tree bound
    select the same kernel-checked fuel parameter used by Menhir. -/
def parse_tokens (filename : String) (tokens : List token) (logFuel : Nat) :
    Except String (List definition) :=
  parseTokensCore filename none tokens logFuel

/-- The diagnostic wrapper returns the LR result unchanged on success.
    Its concrete array buffer is extensionally the finite word followed
    by infinite EOF. -/
theorem parse_tokens_success_iff (filename : String) (tokens : List grammar.token)
    (logFuel : Nat) (ast : List definition) :
    parse_tokens filename tokens logFuel = .ok ast ↔
      ∃ rest, Parser.translation_unit_file logFuel (tokens ++ eofBuffer) = .Parsed_pr ast rest := by
  unfold parse_tokens parseTokensCore
  rw [bufferOfList_eq]
  cases Parser.translation_unit_file logFuel (tokens ++ eofBuffer) <;>
    simp [pure, Except.pure]

/-- Attaching source spans to diagnostics cannot change acceptance or
    the returned declarations. -/
theorem parse_tokens_with_source_success_iff (filename text : String) (tokens : List token)
    (logFuel : Nat) (ast : List definition) :
    parse_tokens_with_source filename text tokens logFuel = .ok ast ↔
      parse_tokens filename tokens logFuel = .ok ast := by
  unfold parse_tokens_with_source parseSourceTokensCore parse_tokens parseTokensCore
  cases Parser.translation_unit_file logFuel (bufferOfList tokens) <;> simp

/-- Parse a preprocessed C string with an explicitly selected log fuel. -/
def parse_string_with_fuel (logFuel : Nat) (filename text : String) :
    Except String (List definition) := do
  let tokens ← tokens_stream filename text
  parse_tokens_with_source filename text tokens logFuel

/-- Parse a preprocessed C string through the verified LR(1) parser.  Fuel is
    derived from the token stream rather than fixed globally. -/
def parse_string (filename text : String) : Except String (List definition) := do
  let tokens ← tokens_stream filename text
  parse_tokens_with_source filename text tokens (parser_log_fuel tokens)

/-- A pre-parser failure prevents literal merging and LR parsing. A
    successful located scan supplies an error buffer at the given index. -/
theorem parse_string_preparser_report {filename text : String} {raw warnings error}
    (hl : Lexer.runLocated {} filename text = .ok (raw, warnings))
    (ht : Lexer.tokenize filename text = .ok (raw.map Lexer.LocatedPreToken.token))
    (hf : Preparser.classifyDetailed (raw.map Lexer.LocatedPreToken.token) = .error error) :
    parse_string filename text = .error
      (match spanBufferAt (raw.map Lexer.LocatedPreToken.span) error.tokenIndex with
        | none => preparserLineFailureReport filename text error
        | some spans => ErrorReports.reportLocatedContext text
            { spans
              explanation := error.message ++ "\nPre-parser token: " ++
                preTokenDiagnosticText error.invalid ++ "." }) := by
  simp only [parse_string, tokens_stream, ht, bind, Except.bind, hf,
    preparserFailureReport, hl]

/-- Forward a failing LR state and lookahead to the diagnostic renderer. -/
theorem parse_string_lr_failure {filename text : String} {tokens : List grammar.token}
    {s : state} {t : token} (ht : tokens_stream filename text = .ok tokens)
    (hf : translation_unit_file (parser_log_fuel tokens) (tokens ++ eofBuffer) =
      .Fail_pr_full s t) :
    parse_string filename text =
      .error (locatedParserFailureReport filename text tokens (parser_log_fuel tokens) s t) := by
  unfold parse_string
  rw [ht]
  change parseSourceTokensCore filename text tokens _ = _
  unfold parseSourceTokensCore
  rw [bufferOfList_eq, hf]

/-- The source API uses the located report whenever both replay and
    span attachment produced their evidence. -/
theorem parse_string_report {filename text : String} {tokens : List grammar.token}
    {s : state} {t : token} {i : Nat} {spans : List Lexer.TokenSpan} {context}
    (ht : tokens_stream filename text = .ok tokens)
    (hf : translation_unit_file (parser_log_fuel tokens) (tokens ++ eofBuffer) =
      .Fail_pr_full s t)
    (hi : parserFailureIndex tokens (parser_log_fuel tokens) = some i)
    (ha : locatedParserSpans filename text tokens = some spans)
    (hc : spanBufferAt spans i = some context) :
    parse_string filename text = .error (ErrorReports.reportLocatedContext text
      { spans := context
        state := some (parser_state_number s)
        explanation := parserFailureExplanation s t true }) := by
  rw [parse_string_lr_failure ht hf]
  simp only [locatedParserFailureReport, hi, ha, Option.bind_eq_bind, Option.bind, hc]

/-! ## C-AST emulation pipeline -/

/-- Run a total C-to-C pass and then perform CompCert's diagnostic checkpoint.
    The OCaml `Parse.transform_program` checks diagnostics after every pass so
    an error from one emulation is reported before a later pass runs. -/
private def runTotalPass (pass : LCC.C.program → LCC.C.program)
    (p : LCC.C.program) : Diagnostics.Diag LCC.C.program := do
  let p' := pass p
  Diagnostics.check_errors
  pure p'

/-- Run switch normalization and perform the same diagnostic checkpoint as
    CompCert's `run_opt_pass3`.  `none` is `\`Off`, `some false` is `\`Partial`,
    and `some true` is `\`Full`. -/
private def runSwitchPass (supportUnstructured : Bool) (p : LCC.C.program) :
    Diagnostics.Diag LCC.C.program := do
  let p' ← SwitchNorm.program supportUnstructured p
  Diagnostics.check_errors
  pure p'

/-- CompCert's `Parse.transform_program`.

    The `switchNorm` option uses `none` for `\`Off`, `some false` for
    `\`Partial`, and `some true` for `\`Full`.  Switch normalization, packed
    structs, and struct passing imply `Unblock`, exactly as in the OCaml
    driver.  Every enabled pass is followed by the source diagnostic check;
    the final alpha-renaming pass is always run. -/
def transform_program (unblock : Bool) (switchNorm : Option Bool)
    (structPassing packedStructs : Bool) (p : LCC.C.program) :
    Diagnostics.Diag LCC.C.program := do
  let unblock := unblock || switchNorm.isSome || packedStructs
  let p ← if unblock then runTotalPass Unblock.program p else pure p
  let p ← match switchNorm with
    | none => pure p
    | some supportUnstructured => runSwitchPass supportUnstructured p
  let p ← if packedStructs then runTotalPass PackedStructs.program p else pure p
  let p ← if structPassing then runTotalPass StructPassing.program p else pure p
  runTotalPass Rename.program p

/-! ## File entry points -/

/-- Read a complete source file, matching `Parse.read_file`. -/
def read_file (sourcefile : String) : IO String :=
  IO.FS.readFile (System.FilePath.mk sourcefile)

/-- Parse a preprocessed source file, including the translation-phase check. -/
def parse_file (filename sourcefile : String) : IO (Except String (List definition)) := do
  let text ← read_file sourcefile
  pure (check_preprocessed filename text >>= parse_string filename)

/-- Text-shaped counterpart of `parse_file`, useful for tests and callers
    that already own the preprocessor output. -/
def parse_preprocessed_text (filename text : String) : Except String (List definition) :=
  check_preprocessed filename text >>= parse_string filename

/-! ## Focused lexer/parser bridge checks -/

#guard check_preprocessed "t.i" "int x;" = .ok "int x;"
#guard match check_preprocessed "t.i" "int\\\nx;" with | .error _ => true | .ok _ => false
#guard match check_preprocessed "t.i" "int??/\nx;" with | .error _ => true | .ok _ => false
#guard (tokens_stream "t.i" "int x;").isOk
#guard sourceEndPosition "é" = (1, 3)
#guard sourceEndPosition "a\né" = (2, 3)
#guard parser_log_fuel ([] : List token) = 50
#guard parser_log_fuel (List.replicate 64 (.EOF ())) = 56
#guard parser_log_fuel (List.replicate 64 (.EOF ())) > parser_log_fuel ([] : List token)
#guard parser_state_number (.Init .Init'0) = 0
#guard parser_state_number (.Ninit (Parser.nis 0)) = 665
#guard parser_state_number (.Ninit (Parser.nis 254)) = 411
#guard parser_state_number (.Ninit (Parser.nis 255)) = 409
#guard parser_state_number (.Ninit (Parser.nis 663)) = 1
#guard (parser_state_lookaheads (.Init .Init'0)).contains "int"
#guard (parser_state_lookaheads (.Init .Init'0)).contains "end of input"
#guard !(parser_state_lookaheads (.Init .Init'0)).contains "return"
#guard parserFailureIndex
    [.RETURN { filename := "bad.c", lineno := 1 }, .EOF ()] 50 = some 0
#guard parserFailureIndex
    [.INT { filename := "bad.c", lineno := 1 },
     .VAR_NAME ("x", { filename := "bad.c", lineno := 1 }), .EOF ()] 50 = some 2
#guard match tokens_stream "t.i" "char *x = \"a\" \"b\";" with
  | .error _ => false
  | .ok tokens =>
      match locatedParserSpans "t.i" "char *x = \"a\" \"b\";" tokens with
      | some spans =>
          match spans[4]? with
          | some span => span.start.byteOffset == 10 && span.stop.byteOffset == 17
          | none => false
      | none => false
#guard match parse_tokens_with_source "physical.i" "# 40 \"mapped.c\"\nint x"
    [.INT { filename := "mapped.c", lineno := 40 },
     .VAR_NAME ("x", { filename := "mapped.c", lineno := 40 })] 50 with
  | .error message =>
      message.contains "mapped.c:40:6: syntax error after 'x' and before ''" &&
      message.contains "Source line: 'int x'"
  | .ok _ => false
#guard match parse_tokens_with_source "physical.i" "# 12 \"mapped.c\"\n\"a\" \"b\""
    [.STRING_LITERAL ((.EncNone, [97, 98]), { filename := "mapped.c", lineno := 12 }),
     .EOF ()] 50 with
  | .error message =>
      message.contains "mapped.c:12:1: syntax error before '\"a\" \"b\"'" &&
      message.contains "Source line: '\"a\" \"b\"'"
  | .ok _ => false
#guard (parse_string_with_fuel 50 "t.i" "int x;").isOk
#guard (parse_string "t.i" "int x;").isOk
#guard match parse_string "bad.c" "int x = ;" with
  | .error message => message.contains "bad.c:1:9: syntax error after '=' and before ';'" &&
      message.contains "Source line: 'int x = ;'" &&
      message.contains "Pre-parser token: SEMICOLON@1"
  | .ok _ => false
#guard match parse_string "bad.c" "/* é */ int x = ;" with
  | .error message => message.contains "bad.c:1:18: syntax error after '=' and before ';'"
  | .ok _ => false
#guard match parse_string "bad.c" "# 10 \"mapped.c\"\nint x = ;" with
  | .error message => message.contains "mapped.c:10:9: syntax error after '=' and before ';'" &&
      message.contains "Source line: 'int x = ;'"
  | .ok _ => false
#guard match parse_string "bad.c" "int f(void) {" with
  | .error message => message.contains "bad.c:1:14: syntax error after '{' and before ''"
  | .ok _ => false
#guard match parse_tokens_with_source "bad.c" "return" [.RETURN { filename := "bad.c", lineno := 1 }, .EOF ()] 50 with
  | .error message => message.contains "bad.c:1:1: syntax error before 'return'" &&
      message.contains "lookahead token RETURN" && message.contains "Parser state: 0" &&
      message.contains "Immediate parser actions exist for:" && message.contains "int" &&
      !message.contains "Immediate parser actions exist for: return" &&
      !message.contains "internal error while parsing"
  | .ok _ => false
#guard match parse_tokens_with_source "bad.c" "int x"
    [.INT { filename := "bad.c", lineno := 1 },
     .VAR_NAME ("x", { filename := "bad.c", lineno := 1 }), .EOF ()] 50 with
  | .error message => message.contains "bad.c:1:6: syntax error after 'x' and before ''" &&
      message.contains "token EOF"
  | .ok _ => false
#guard (transform_program false none false false ([] : LCC.C.program)).run {} |>.isOk
#guard (transform_program false (some false) false false ([] : LCC.C.program)).run {} |>.isOk

end LCC.Cparser.Parse
