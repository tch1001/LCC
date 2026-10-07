/-
  LCC — Lean C Compiler
  Port of `cparser/ErrorReports.ml` (OCaml, unverified diagnostic glue).

  CompCert's generated pre-parser reports syntax errors using a two-token
  buffer, source spans from `Lexing.position`, a Menhir state number, and the
  generated `pre_parser_messages` table.  The verified parser in this
  repository has a different, proof-oriented result type, so this module
  keeps both the exact checkpoint-based contract and an explicitly reduced
  line/token context for callers that cannot recover stack spans.
-/
import LCC.Cparser.PreParserMessages

namespace LCC.Cparser.ErrorReports

/-! ## Source positions and parser stack -/

/-- Lean counterpart of the part of `Lexing.position` used by CompCert.
    `character` and `beginningOfLine` are absolute UTF-8 byte offsets, matching
    OCaml's `pos_cnum` and `pos_bol`. -/
structure Position where
  filename : String := ""
  line : Nat := 1
  beginningOfLine : Nat := 0
  character : Nat := 0
deriving Repr, DecidableEq, Inhabited

/-- A source span stored in a pre-parser stack element. -/
structure Element where
  start : Position
  stop : Position
deriving Repr, DecidableEq, Inhabited

/-- The two-place token buffer used while reporting syntax errors. -/
inductive Buffer (α : Type) where
  | Zero
  | One (invalid : α)
  | Two (valid invalid : α)
deriving Repr, DecidableEq

/-- Push one item into the sliding two-place buffer. -/
def update (buffer : Buffer α) (value : α) : Buffer α :=
  match buffer with
  | .Zero => .One value
  | .One previous => .Two previous value
  | .Two _ previous => .Two previous value

/-- A small explicit representation of the part of a Menhir error checkpoint
    needed by `ErrorReports`. `stack[0]` is the topmost known element, as in
    the OCaml interpreter's `get` operation. -/
structure Checkpoint where
  state : Nat
  stack : List Element := []
deriving Repr, Inhabited

/-! ## Buffer rendering -/

/-- Render the location around the invalid token. -/
def showBuffer (render : α → String) : Buffer α → String
  | .Zero => ""
  | .One invalid => s!"before '{render invalid}'"
  | .Two valid invalid =>
      s!"after '{render valid}' and before '{render invalid}'"

/-- The most recently read item, if one exists. -/
def last? : Buffer α → Option α
  | .Zero => none
  | .One invalid => some invalid
  | .Two _ invalid => some invalid

/-! ## Source-text normalization -/

private def isSpace (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\n' || c == '\r'

private def compressChars : List Char → Bool → List Char
  | [], _ => []
  | c :: rest, inSpace =>
      if isSpace c then
        if inSpace then compressChars rest true
        else ' ' :: compressChars rest true
      else
        c :: compressChars rest false

/-- Replace every run of spaces, tabs, and line endings with one space. -/
def compress (text : String) : String :=
  String.ofList (compressChars text.toList false)

/-- Replace every control or non-ASCII UTF-8 byte by a dot, matching OCaml's
    byte-oriented `String.map`. -/
def sanitize (text : String) : String :=
  String.ofList (text.toUTF8.toList.map fun byte =>
    if byte.toNat < 32 || byte.toNat ≥ 127 then '.' else Char.ofNat byte.toNat)

private def extractBytes (text : String) (start stop : Nat) : String :=
  let startPos : String.Pos.Raw := ⟨start⟩
  let stopPos : String.Pos.Raw := ⟨stop⟩
  if start ≤ stop then
    if hStart : startPos.IsValid text then
      if hStop : stopPos.IsValid text then
        text.extract
          ({ offset := startPos, isValid := hStart } : text.Pos)
          ({ offset := stopPos, isValid := hStop } : text.Pos)
      else
        "???"
    else
      "???"
  else
    "???"

/-- Extract a source fragment by UTF-8 byte offsets. Out-of-bounds or reversed
    spans use the non-fatal `???` fallback of the OCaml implementation. Since
    Lean strings must remain valid UTF-8, split-code-point spans use the same
    fallback; lexer-produced spans always lie on code-point boundaries. -/
def extract (text : String) (start stop : Position) : String :=
  extractBytes text start.character stop.character

/-- Keep at most `2 * k + 3` characters, replacing the middle by `...`. -/
def shorten (k : Nat) (text : String) : String :=
  let chars := text.toList
  if chars.length ≤ 2 * k + 3 then
    text
  else
    String.ofList (chars.take k) ++ "..." ++ String.ofList (chars.drop (chars.length - k))

/-! ## `$n` stack-fragment substitution -/

private def decimalDigit (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat) else none

private def readDigits : List Char → Nat → Nat × List Char
  | [], value => (value, [])
  | c :: rest, value =>
      match decimalDigit c with
      | some digit => readDigits rest (10 * value + digit)
      | none => (value, c :: rest)

private def listGet? : List α → Nat → Option α
  | [], _ => none
  | value :: _, 0 => some value
  | _ :: rest, n + 1 => listGet? rest n

private def range (text : String) (checkpoint : Checkpoint) (index : Nat) : String :=
  match listGet? checkpoint.stack index with
  | none => "???"
  | some element =>
      let fragment := extract text element.start element.stop
      "'" ++ shorten 30 (sanitize (compress fragment)) ++ "'"

private def fragmentsChars : Nat → String → Checkpoint → List Char → List Char
  | 0, _, _, _ => []
  | _ + 1, _, _, [] => []
  | fuel + 1, text, checkpoint, '$' :: rest =>
      let (index, remaining) := readDigits rest 0
      if remaining.length = rest.length then
        '$' :: fragmentsChars fuel text checkpoint rest
      else
        (range text checkpoint index).toList ++ fragmentsChars fuel text checkpoint remaining
  | fuel + 1, text, checkpoint, c :: rest =>
      c :: fragmentsChars fuel text checkpoint rest

/-- Replace `$0`, `$1`, ... in a generated message with source-stack ranges. -/
def fragments (text : String) (checkpoint : Checkpoint) (message : String) : String :=
  String.ofList (fragmentsChars (message.toList.length + 1) text checkpoint message.toList)

/-! ## Complete report -/

private def positionText (position : Position) : String :=
  let column := position.character - position.beginningOfLine + 1
  s!"{position.filename}:{position.line}:{column}"

private def messageFor (state : Nat) (text : String) (checkpoint : Checkpoint) : String :=
  match PreParserMessages.message state with
  | some message => fragments text checkpoint message
  | none =>
      s!"This is an unknown syntax error ({state}).\nPlease report this problem to the compiler vendor.\n"

/-- Construct the source-location-rich syntax error text emitted by CompCert.
    The explicit fallback for an empty token buffer keeps this glue total on
    malformed caller state; normal parser failures always supply at least one
    buffered token. -/
def report (text : String) (buffer : Buffer (Position × Position))
    (checkpoint : Checkpoint) : String :=
  let defaultPosition : Position := { filename := "", line := 0 }
  let invalid := (last? buffer).getD (defaultPosition, defaultPosition)
  let position := invalid.1
  let render : Position × Position → String := fun span => extract text span.1 span.2
  let contextText := showBuffer render buffer
  s!"{positionText position}: syntax error {contextText}.\n{messageFor checkpoint.state text checkpoint}"

/-! ## Reports without an incremental-parser checkpoint -/

/-- The diagnostic information that remains available when a parser does not
    expose Menhir's incremental checkpoint.  In particular, `line` is exact,
    while `column = none` records that the token type carried no byte offset.
    `tokens` contains actual token descriptions, not reconstructed source
    spans. -/
structure LineContext where
  filename : String
  line : Nat
  column : Option Nat := none
  tokens : Buffer String := .Zero
  state : Option Nat := none
  explanation : String := ""
deriving Repr, DecidableEq

/-- Diagnostic context backed by exact source spans.  This is the reduced
    counterpart of `report` for callers that know the invalid token's span
    but do not have an incremental Menhir stack checkpoint. -/
structure LocatedContext where
  spans : Buffer (Position × Position)
  state : Option Nat := none
  explanation : String := ""
deriving Repr, DecidableEq

private def linePositionText (context : LineContext) : String :=
  match context.column with
  | some column => s!"{context.filename}:{context.line}:{column}"
  | none => s!"{context.filename}:{context.line}"

private def sourceLine? (text : String) : Nat → Option String
  | 0 => none
  | line + 1 => listGet? (text.splitOn "\n") line

private def sourceLineAtPosition (text : String) (position : Position) : String :=
  let bytes := text.toUTF8.toList
  let lineLength := ((bytes.drop position.beginningOfLine).takeWhile (· != 0x0A)).length
  extractBytes text position.beginningOfLine (position.beginningOfLine + lineLength)

private def terminated (text : String) : String :=
  if text.isEmpty || text.endsWith "\n" then text else text ++ "\n"

/-- Construct an honest source-line report when only a failing line, token
    context, and (optionally) an automaton state are available.  This is the
    diagnostic boundary used by the verified parser: unlike `report`, it does
    not pretend that a parser stack or token byte span was recovered.

    Supplying `none` for `text` is useful for the public token-list API, whose
    callers need not retain the source text. -/
def reportLineContext (text : Option String) (context : LineContext) : String :=
  let tokenContext := showBuffer id context.tokens
  let whereText := if tokenContext.isEmpty then "" else " " ++ tokenContext
  let explanation := terminated context.explanation
  let stateText := match context.state with
    | none => ""
    | some state => s!"Parser state: {state}.\n"
  let sourceText := match text.bind (sourceLine? · context.line) with
    | none => ""
    | some line =>
        "Source line: '" ++ shorten 60 (sanitize (compress line)) ++ "'.\n"
  s!"{linePositionText context}: syntax error{whereText}.\n{explanation}{stateText}{sourceText}"

/-- Construct a source-span-backed syntax report without claiming access to
    parser stack fragments.  Token context is extracted from the original
    UTF-8 source, and the invalid token's start position supplies the exact
    filename, line, and byte-oriented column. -/
def reportLocatedContext (text : String) (context : LocatedContext) : String :=
  let defaultPosition : Position := { filename := "", line := 0 }
  let invalid := (last? context.spans).getD (defaultPosition, defaultPosition)
  let render : Position × Position → String := fun span => extract text span.1 span.2
  let tokenContext := showBuffer render context.spans
  let whereText := if tokenContext.isEmpty then "" else " " ++ tokenContext
  let explanation := terminated context.explanation
  let stateText := match context.state with
    | none => ""
    | some state => s!"Parser state: {state}.\n"
  let line := sourceLineAtPosition text invalid.1
  let sourceText :=
    "Source line: '" ++ shorten 60 (sanitize (compress line)) ++ "'.\n"
  s!"{positionText invalid.1}: syntax error{whereText}.\n{explanation}{stateText}{sourceText}"

/-! ## Focused behavior checks -/

private def p (n : Nat) : Position :=
  { filename := "test.c", line := 1, beginningOfLine := 0, character := n }

private def cp : Checkpoint :=
  { state := 402, stack := [{ start := p 0, stop := p 5 }] }

#guard decide (update (.Zero : Buffer Nat) 1 = .One 1)
#guard decide (update (update (.Zero : Buffer Nat) 1) 2 = .Two 1 2)
#guard showBuffer (fun n : Nat => toString n) (.Two 1 2) == "after '1' and before '2'"
#guard compress "a  \t b\n c" == "a b c"
#guard sanitize "a\n\x7f" == "a.."
#guard sanitize "é" == ".."
#guard extract "é int" (p 3) (p 6) == "int"
#guard extract "é" (p 1) (p 2) == "???"
#guard shorten 2 "abcdefgh" == "ab...gh"
#guard fragments "int x" cp "before $0" == "before 'int x'"
#guard fragments "é" { state := 0, stack := [{ start := p 0, stop := p 2 }] } "$0" == "'..'"
#guard (messageFor 402 "int x" cp).contains "$0" == false
#guard (report "int x" (.One (p 0, p 3)) cp).contains "test.c:1:1: syntax error"
#guard report "é x" (.Two (p 0, p 2) (p 3, p 4)) { state := 100000 } ==
  "test.c:1:4: syntax error after 'é' and before 'x'.\nThis is an unknown syntax error (100000).\nPlease report this problem to the compiler vendor.\n"
#guard reportLineContext (some "int x = ;\n")
    { filename := "test.c", line := 1, tokens := .Two "x" ";",
      state := some 588, explanation := "expected an initializer" } ==
  "test.c:1: syntax error after 'x' and before ';'.\nexpected an initializer\nParser state: 588.\nSource line: 'int x = ;'.\n"
#guard reportLineContext none
    { filename := "test.c", line := 3, column := some 8,
      tokens := .One "end of input" } ==
  "test.c:3:8: syntax error before 'end of input'.\n"
#guard reportLocatedContext "int x = ;\n"
    { spans := .Two (p 6, p 7) (p 8, p 9),
      explanation := "expected an initializer" } ==
  "test.c:1:9: syntax error after '=' and before ';'.\nexpected an initializer\nSource line: 'int x = ;'.\n"

end LCC.Cparser.ErrorReports
