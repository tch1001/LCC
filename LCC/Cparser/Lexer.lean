/-
  LCC — Lean C Compiler
  Port of cparser/Lexer.mll (OCaml, unverified in CompCert too)

  CompCert's C lexer is an ocamllex specification, `cparser/Lexer.mll`;
  it lexes *preprocessed* C (`.i` files as produced by `gcc -E`) into
  `Pre_parser.token`s.  This file ports it to a pure Lean function
  `tokenize : String → String → Except String (List PreToken)` producing
  the `PreToken`s of `LCC.Cparser.Pretoken` (identifiers are left
  unclassified as `PreToken.name`; everything else is already a verified
  parser `Parser.token`).

  What is ported (OCaml name → Lean name):
  - the keyword table `lexicon` (incl. GCC extensions `__asm__`,
    `__attribute__`, `__inline`, `__restrict`, `__builtin_va_arg`, …),
    `ignored_keywords` (`__extension__`), `reserved_keyword`
    (`_Complex`, `_Imaginary`), `ident_or_keyword`;
  - escapes and encodings: `convert_escape`, `encoding_of`,
    `combine_encodings`, `check_utf8`, `check_universal_character`,
    `add_char_utf8`, `add_char_utf16`, `add_char`;
  - the ocamllex rules `initial`, `initial_linebegin`, `char`,
    `char_literal`, `string_literal`, `hash`, `multiline_comment`,
    `singleline_comment`, and the `lexer` entry point;
  - `currentLoc`, `fatal_error`, `error`, `warning`;
  - the string-literal merging done by `tokens_stream` (`doConcat`),
    exposed as `concatStringLiterals` for the pre-parser/driver stage.

  Deviations (all documented at the corresponding definition):
  - CompCert's `error` is non-fatal (it records the error and continues
    lexing so that several errors can be reported; compilation then fails
    at the end).  Here both `error` and `fatal_error` stop the lexer and
    return `Except.error`.  Warnings are collected (see `run`) and
    otherwise ignored by `tokenize`.
  - The existing String APIs accept a Lean `String`, i.e. a sequence of
    Unicode scalar values, whereas ocamllex works on bytes.  The
    ByteArray-oriented `runBytes`/`tokenizeBytes` APIs below provide the raw
    input path: they strictly decode UTF-8 and reject malformed, overlong,
    surrogate, and out-of-range sequences before delegating to the String
    lexer.  Thus the old String API cannot itself expose invalid-byte errors,
    while the byte API reports them as `LexError`.
  - `Cabs.loc` in Lean only carries `filename` and `lineno` (no `byteno`,
    no `ident`).  The additive `runLocated`/`runBytesLocated` APIs retain
    exact UTF-8 byte spans separately without changing token payloads.
  - `char_code` is `Nat`, not `int64`: values of `\x` escapes are kept
    unsigned (`\xFFFFFFFFFFFFFFFF` is 2^64-1, where OCaml's `Int64`
    would wrap to -1).
  - Machine-dependent parameters (`Cutil.sizeof_ikind (Cutil.wchar_ikind ())`
    and `Configuration.system <> "diab"`) are fields of `Config`, with the
    x86-Linux defaults (`wchar_t` is 4 bytes; `__extension__` ignored).

  Totality: every scanner is either structurally recursive on the
  remaining `List Char` or carries a fuel argument that is at least the
  length of the remaining input plus one (every iteration consumes at
  least one character), so fuel exhaustion is unreachable; it is reported
  as an "internal error" rather than proved impossible.  No `partial`.
-/
import LCC.Cparser.Pretoken

namespace LCC.Cparser.Lexer

open LCC.Cparser (loc encoding floatInfo constant char_code PreToken)
open LCC.Cparser.Parser (token)

/-! ## Instances needed for tests and debugging -/

deriving instance DecidableEq, Repr for encoding
deriving instance DecidableEq, Repr for floatInfo
/-- `Cabs.constant` is declared inside the big `mutual` block of `Cabs`
    (with `expression`), which the deriving handlers refuse (they would
    need instances for the whole block); `Repr` and `DecidableEq` are
    written by hand (the type itself is not recursive). -/
instance : Repr constant where
  reprPrec c _ :=
    match c with
    | .CONST_INT s => s!"CONST_INT {repr s}"
    | .CONST_FLOAT fi => s!"CONST_FLOAT {repr fi}"
    | .CONST_CHAR enc cs => s!"CONST_CHAR {repr enc} {repr cs}"
    | .CONST_STRING enc cs => s!"CONST_STRING {repr enc} {repr cs}"

instance : DecidableEq constant := fun a b =>
  match a, b with
  | .CONST_INT x, .CONST_INT y =>
    decidable_of_iff (x = y) ⟨fun h => h ▸ rfl, fun h => by cases h; rfl⟩
  | .CONST_FLOAT x, .CONST_FLOAT y =>
    decidable_of_iff (x = y) ⟨fun h => h ▸ rfl, fun h => by cases h; rfl⟩
  | .CONST_CHAR e x, .CONST_CHAR f y =>
    decidable_of_iff (e = f ∧ x = y)
      ⟨fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ rfl, fun h => by cases h; exact ⟨rfl, rfl⟩⟩
  | .CONST_STRING e x, .CONST_STRING f y =>
    decidable_of_iff (e = f ∧ x = y)
      ⟨fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ rfl, fun h => by cases h; exact ⟨rfl, rfl⟩⟩
  | .CONST_INT _, .CONST_FLOAT _ | .CONST_INT _, .CONST_CHAR _ _ | .CONST_INT _, .CONST_STRING _ _
  | .CONST_FLOAT _, .CONST_INT _ | .CONST_FLOAT _, .CONST_CHAR _ _ | .CONST_FLOAT _, .CONST_STRING _ _
  | .CONST_CHAR _ _, .CONST_INT _ | .CONST_CHAR _ _, .CONST_FLOAT _ | .CONST_CHAR _ _, .CONST_STRING _ _
  | .CONST_STRING _ _, .CONST_INT _ | .CONST_STRING _ _, .CONST_FLOAT _ | .CONST_STRING _ _, .CONST_CHAR _ _ =>
    isFalse (by intro h; cases h)

deriving instance DecidableEq, Repr for token
deriving instance DecidableEq, Repr for PreToken

-- Equality of lexer results, for the tests (`#guard`/`decide`).
deriving instance DecidableEq for Except

/-! ## Configuration, diagnostics and lexer state -/

/-- Machine/target-dependent parameters that `Lexer.mll` reads from
    `Cutil`/`Configuration`.  Defaults are those of x86-64 Linux. -/
structure Config where
  /-- `Cutil.sizeof_ikind (Cutil.wchar_ikind ())`: 4 on Linux/macOS/BSD
      (`wchar_ikind = IInt`), 2 on Windows/cygwin (`IUShort`).  Decides how
      `L"..."` literals are encoded (`add_char`). -/
  wcharSize : Nat := 4
  /-- `Configuration.system <> "diab"`: when true `__extension__` is in
      `ignored_keywords` and is skipped by the lexer. -/
  ignoreExtension : Bool := true
deriving Repr

/-- Lean counterpart of the `Lexing.position` fields retained by CompCert's
    two-token diagnostic buffer.  Offsets are absolute UTF-8 byte offsets. -/
structure SourcePosition where
  filename : String
  line : Nat
  beginningOfLine : Nat
  byteOffset : Nat
deriving Repr, DecidableEq

def SourcePosition.column (position : SourcePosition) : Nat :=
  position.byteOffset - position.beginningOfLine + 1

/-- Half-open UTF-8 byte span of one emitted pre-token. -/
structure TokenSpan where
  start : SourcePosition
  stop : SourcePosition
deriving Repr, DecidableEq

/-- A lexer error.  OCaml: `Diagnostics.fatal_error (file, line) msg` /
    `Diagnostics.error (file, line) msg`.  The position and span are populated
    by the opt-in located path; the legacy `run` path leaves them absent. -/
structure LexError where
  loc : loc
  msg : String
  position : Option SourcePosition := none
  span : Option TokenSpan := none
deriving Repr, DecidableEq

instance : ToString LexError :=
  ⟨fun e =>
    match e.position with
    | some position =>
        s!"{position.filename}:{position.line}:{position.column}: error: {e.msg}"
    | none => s!"{e.loc.filename}:{e.loc.lineno}: error: {e.msg}"⟩

/-- A lexer warning (OCaml: `Diagnostics.warning (file, line) kind msg`);
    `kind` is the `Diagnostics.warning_type` constructor name. -/
structure Warning where
  loc : loc
  kind : String
  msg : String
deriving Repr, DecidableEq

instance : ToString Warning :=
  ⟨fun w => s!"{w.loc.filename}:{w.loc.lineno}: warning: {w.msg} [-W{w.kind}]"⟩

/-- Existing public pre-token payload paired with its source span. -/
structure LocatedPreToken where
  token : PreToken
  span : TokenSpan
deriving Repr, DecidableEq

/-- Lexer state: the part of `Lexing.lexbuf.lex_curr_p` that CompCert
    uses (`pos_fname`, `pos_lnum`), plus the accumulated warnings
    (most recent first). -/
structure St where
  filename : String
  lineno : Nat
  warnings : List Warning := []
deriving Repr

private structure ErrorHint where
  startLoc : Option loc := none
  startRemainingBytes : Nat := 0
  stopRemainingBytes : Nat

private structure ScanError where
  error : LexError
  hint : Option ErrorHint := none

/-- The lexing monad: state `St`, failing with an internal error that can carry
    suffix-based byte offsets.  Public entry points erase those hints unless
    the caller explicitly requests locations. -/
abbrev M (α : Type) := StateT St (Except ScanError) α

/-- OCaml `currentLoc`: the location of the token being produced.  ocamllex
    takes it from `lexeme_start_p`; since every rule starts a new lexeme
    and no token spans a newline, the current line number is exactly that. -/
def currentLoc (st : St) : loc := { filename := st.filename, lineno := st.lineno }

/-- OCaml `fatal_error lb fmt`: abort lexing. -/
def fatalError (msg : String) : M α := do
  let st ← get
  throw { error := { loc := currentLoc st, msg } }

/-- OCaml `error lb fmt`.  Deviation: in CompCert `Diagnostics.error`
    records the error and lexing continues (compilation fails later); here
    it stops the lexer like `fatal_error`. -/
def error (msg : String) : M α := fatalError msg

/-- OCaml `warning lb kind fmt`: record a warning and continue. -/
def warning (kind msg : String) : M Unit :=
  modify fun st => { st with warnings := { loc := currentLoc st, kind, msg } :: st.warnings }

/-- `Lexing.new_line`: advance to the next line. -/
def newLine : M Unit := modify fun st => { st with lineno := st.lineno + 1 }

/-- Unreachable by construction (fuel is always ≥ remaining input + 1). -/
def internalError (what : String) : M α := fatalError s!"internal lexer error: {what}"

/-! ## Character classes (the `let` definitions of Lexer.mll) -/

/-- `digit`. -/
def isDigit (c : Char) : Bool := c.isDigit
/-- `hexadecimal_digit`. -/
def isHexDigit (c : Char) : Bool :=
  c.isDigit || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')
/-- `octal_digit`. -/
def isOctalDigit (c : Char) : Bool := '0' ≤ c && c ≤ '7'
/-- `nonzero_digit`. -/
def isNonzeroDigit (c : Char) : Bool := '1' ≤ c && c ≤ '9'
/-- `nondigit` (ASCII letters and `_`; `Char.isAlpha` is ASCII-only). -/
def isNondigit (c : Char) : Bool := c == '_' || c.isAlpha
/-- `identifier_nondigit` (`nondigit | '$'`; universal character names are
    not accepted in identifiers, as in Lexer.mll where that case is
    commented out). -/
def isIdentNondigit (c : Char) : Bool := isNondigit c || c == '$'
/-- Continuation character of `identifier`. -/
def isIdentChar (c : Char) : Bool := isIdentNondigit c || c.isDigit
/-- `whitespace_char_no_newline` = `[' ' '\t' '\011' '\012' '\r']` (OCaml
    `'\011'`/`'\012'` are *decimal* escapes: VT and FF). -/
def isWs (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\x0b' || c == '\x0c' || c == '\r'

def utf8ByteLength (c : Char) : Nat :=
  if c.toNat ≤ 0x7F then 1
  else if c.toNat ≤ 0x7FF then 2
  else if c.toNat ≤ 0xFFFF then 3
  else 4

def utf8ByteLengthList (cs : List Char) : Nat :=
  cs.foldl (fun length c => length + utf8ByteLength c) 0

private def threeDigitDecimal (byte : Nat) : String :=
  String.ofList
    [ Char.ofNat ('0'.toNat + byte / 100)
    , Char.ofNat ('0'.toNat + (byte / 10) % 10)
    , Char.ofNat ('0'.toNat + byte % 10) ]

/-- OCaml `Printf`'s `%C` conversion uses `Char.escaped` inside single quotes:
    mnemonic escapes for common controls, escaped quote/backslash, printable
    ASCII as-is, and exactly three decimal digits for every other byte. -/
private def ocamlEscapedByte : Nat → String
  | 8 => "\\b"
  | 9 => "\\t"
  | 10 => "\\n"
  | 13 => "\\r"
  | 39 => "\\'"
  | 92 => "\\\\"
  | byte =>
      if 32 ≤ byte && byte ≤ 126 then String.singleton (Char.ofNat byte)
      else "\\" ++ threeDigitDecimal byte

private def utf8LeadingByte (c : Char) : Nat :=
  let value := c.toNat
  if value ≤ 0x7F then value
  else if value ≤ 0x7FF then 0xC0 + value / 0x40
  else if value ≤ 0xFFFF then 0xE0 + value / 0x1000
  else 0xF0 + value / 0x40000

/-- Byte-oriented rendering of the invalid-symbol character, matching the
    `%C` in CompCert's `fatal_error lexbuf "invalid symbol %C" c`.  Lean has
    already decoded valid UTF-8 scalars, so non-ASCII input is represented by
    the first source byte that ocamllex would reject. -/
private def ocamlCharLiteral (c : Char) : String :=
  "'" ++ ocamlEscapedByte (utf8LeadingByte c) ++ "'"

private def errorAtStop (msg : String) (stop : List Char) : M α := do
  let st ← get
  throw
    { error := { loc := currentLoc st, msg }
      hint := some { stopRemainingBytes := utf8ByteLengthList stop } }

private def errorAtRange (msg : String) (start stop : List Char) : M α := do
  let st ← get
  throw
    { error := { loc := currentLoc st, msg }
      hint := some
        { startLoc := some (currentLoc st)
          startRemainingBytes := utf8ByteLengthList start
          stopRemainingBytes := utf8ByteLengthList stop } }

private def withErrorStart (start : List Char) (action : M α) : M α :=
  fun st =>
    match action st with
    | .ok result => .ok result
    | .error failure =>
        match failure.hint with
        | some hint =>
            let hint := if hint.startLoc.isSome then hint else
              { hint with
                startLoc := some (currentLoc st)
                startRemainingBytes := utf8ByteLengthList start }
            .error { failure with hint := some hint }
        | none => .error failure

/-- Value of a digit in base ≤ 16. -/
def digitVal (c : Char) : Nat :=
  if c.isDigit then c.toNat - '0'.toNat
  else if 'a' ≤ c && c ≤ 'f' then c.toNat - 'a'.toNat + 10
  else if 'A' ≤ c && c ≤ 'F' then c.toNat - 'A'.toNat + 10
  else 0

/-- Numeric value of a digit string in the given base
    (OCaml `int_of_string ("0x" ^ n)` etc., without overflow). -/
def natOfDigits (base : Nat) (ds : List Char) : Nat :=
  ds.foldl (fun acc c => acc * base + digitVal c) 0

/-- OCaml `%X`: upper-case hexadecimal. -/
def hexUpper (n : Nat) : String := String.ofList ((Nat.toDigits 16 n).map Char.toUpper)

/-! ## Keywords -/

/-- OCaml `lexicon`: the keyword table.  `_Complex` and `_Imaginary` are
    handled by `identOrKeyword` (`reserved_keyword`). -/
def lexicon : String → Option (loc → token)
  | "_Alignas" => some .ALIGNAS
  | "_Alignof" => some .ALIGNOF
  | "_Bool" => some .UNDERSCORE_BOOL
  | "_Generic" => some .GENERIC
  | "_Float16" => some .FLOAT16
  | "_Static_assert" => some .STATIC_ASSERT
  | "__alignof" => some .ALIGNOF
  | "__alignof__" => some .ALIGNOF
  | "__asm" => some .ASM
  | "__asm__" => some .ASM
  | "__attribute" => some .ATTRIBUTE
  | "__attribute__" => some .ATTRIBUTE
  | "__builtin_va_arg" => some .BUILTIN_VA_ARG
  | "__builtin_offsetof" => some .BUILTIN_OFFSETOF
  | "__const" => some .CONST
  | "__const__" => some .CONST
  | "__inline" => some .INLINE
  | "__inline__" => some .INLINE
  | "__packed__" => some .PACKED
  | "__restrict" => some .RESTRICT
  | "__restrict__" => some .RESTRICT
  | "__signed" => some .SIGNED
  | "__signed__" => some .SIGNED
  | "__volatile" => some .VOLATILE
  | "__volatile__" => some .VOLATILE
  | "asm" => some .ASM
  | "auto" => some .AUTO
  | "break" => some .BREAK
  | "case" => some .CASE
  | "char" => some .CHAR
  | "const" => some .CONST
  | "continue" => some .CONTINUE
  | "default" => some .DEFAULT
  | "do" => some .DO
  | "double" => some .DOUBLE
  | "else" => some .ELSE
  | "enum" => some .ENUM
  | "extern" => some .EXTERN
  | "float" => some .FLOAT
  | "for" => some .FOR
  | "goto" => some .GOTO
  | "if" => some .IF_
  | "inline" => some .INLINE
  | "_Noreturn" => some .NORETURN
  | "int" => some .INT
  | "long" => some .LONG
  | "register" => some .REGISTER
  | "restrict" => some .RESTRICT
  | "return" => some .RETURN
  | "short" => some .SHORT
  | "signed" => some .SIGNED
  | "sizeof" => some .SIZEOF
  | "static" => some .STATIC
  | "struct" => some .STRUCT
  | "switch" => some .SWITCH
  | "typedef" => some .TYPEDEF
  | "union" => some .UNION
  | "unsigned" => some .UNSIGNED
  | "void" => some .VOID
  | "volatile" => some .VOLATILE
  | "while" => some .WHILE
  | _ => none

/-- Keywords that `lexicon` maps to `reserved_keyword` (a fatal error). -/
def isReservedKeyword (id : String) : Bool := id == "_Complex" || id == "_Imaginary"

/-- OCaml `ident_or_keyword`.  Takes the identifier as the character list
    matched by rule `initial` (`String.contains` is not kernel-reducible,
    `List.contains` is). -/
def identOrKeyword (idChars : List Char) : M PreToken := do
  let l := currentLoc (← get)
  let id := String.ofList idChars
  if isReservedKeyword id then
    -- `reserved_keyword loc id`
    fatalError s!"illegal use of reserved keyword `{id}'"
  else
    match lexicon id with
    | some mk => pure (.tok (mk l))
    | none =>
      if idChars == ['$'] then
        error "not supported: identifier consisting of a single '$' sign"
      else do
        if idChars.contains '$' then warning "Dollar_in_identifier" "'$' in identifier"
        pure (.name id l)

/-! ## Escapes and encodings -/

/-- OCaml `convert_escape`: value of a simple escape `\c`. -/
def convertEscape (c : Char) : Nat :=
  match c with
  | 'a' => 7   -- bell
  | 'b' => 8   -- backspace
  | 'e' => 27  -- escape (GCC extension)
  | 'f' => 12  -- form feed
  | 'n' => 10  -- new line
  | 'r' => 13  -- carriage return
  | 't' => 9   -- horizontal tab
  | 'v' => 11  -- vertical tab
  | c => c.toNat

/-- `simple_escape_sequence`: the characters allowed after `\`. -/
def isSimpleEscape (c : Char) : Bool :=
  c == '\'' || c == '"' || c == '?' || c == '\\' || c == 'a' || c == 'b' ||
  c == 'e' || c == 'f' || c == 'n' || c == 'r' || c == 't' || c == 'v'

/-- OCaml `encoding_of` (`""`, `"L"`, `"u"`, `"U"`, `"u8"`). -/
def encodingOf : String → Option encoding
  | "" => some .EncNone
  | "L" => some .EncWide
  | "u" => some .EncU16
  | "U" => some .EncU32
  | "u8" => some .EncUTF8
  | _ => none

/-- OCaml `combine_encodings loc e1 e2` (used when merging adjacent
    string literals). -/
def combineEncodings (l : loc) (e1 e2 : encoding) : Except LexError encoding :=
  if e1 = .EncNone then .ok e2
  else if e2 = .EncNone then .ok e1
  else if e1 = e2 then .ok e1
  else .error { loc := l, msg := "unsupported non-standard concatenation of string literals" }

/-- OCaml `type chr = Chr of int | Esc of int64`: a source character
    (to be encoded) or an escape value (never re-encoded). -/
inductive Chr where
  | Chr (x : Nat)
  | Esc (x : Nat)
deriving Repr, DecidableEq

/-- OCaml `check_utf8 lexbuf min x`.  Only the surrogate / out-of-range
    warning can be reached from a Lean `String` (and in fact it cannot,
    since `Char` excludes those values); the overlong check is kept for
    fidelity. -/
def checkUtf8 (min x : Nat) : M Chr := do
  if x > 0x10FFFF || (x ≥ 0xD800 && x ≤ 0xDFFF) then
    warning "Invalid_UTF8" s!"Wrong Unicode value U+{hexUpper x}"
  if x < min then
    warning "Invalid_UTF8" s!"Overlong UTF-8 encoding for Unicode value U+{hexUpper x}"
  pure (.Chr x)

def validUniversalCharacter (x : Nat) : Bool :=
  !(x > 0x10FFFF
    || (x ≥ 0xD800 && x ≤ 0xDFFF)
    || (x < 0xA0 && x != 0x24 && x != 0x40 && x != 0x60))

/-- OCaml `check_universal_character lexbuf x`. -/
def checkUniversalCharacter (x : Nat) : M Chr :=
  if validUniversalCharacter x then pure (.Chr x)
  else error s!"Wrong universal character name U+{hexUpper x}"

/-- OCaml `add_char_utf8 x accu`: push the UTF-8 encoding of `x` onto the
    (reversed) accumulator. -/
def addCharUtf8 (x : Nat) (accu : List char_code) : List char_code :=
  if x ≤ 0x007F then
    x :: accu
  else if x ≤ 0x07FF then
    (0x80 ||| (x &&& 0x3F)) ::
    (0xC0 ||| (x >>> 6)) ::
    accu
  else if x ≤ 0xFFFF then
    (0x80 ||| (x &&& 0x3F)) ::
    (0x80 ||| ((x >>> 6) &&& 0x3F)) ::
    (0xE0 ||| (x >>> 12)) ::
    accu
  else
    (0x80 ||| (x &&& 0x3F)) ::
    (0x80 ||| ((x >>> 6) &&& 0x3F)) ::
    (0x80 ||| ((x >>> 12) &&& 0x3F)) ::
    (0xF0 ||| (x >>> 18)) ::
    accu

/-- OCaml `add_char_utf16 x accu`. -/
def addCharUtf16 (x : Nat) (accu : List char_code) : List char_code :=
  if x ≤ 0xFFFF then
    x :: accu
  else
    let x := x - 0x10000
    (0xDC00 ||| (x &&& 0x3FF)) ::
    (0xD800 ||| (x >>> 10)) ::
    accu

/-- OCaml `add_char enc c accu`.  `cfg.wcharSize` stands for
    `Cutil.sizeof_ikind (Cutil.wchar_ikind ())`. -/
def addChar (cfg : Config) (enc : encoding) (c : Chr) (accu : List char_code) : List char_code :=
  match c, enc with
  | .Esc x, _ => x :: accu                       -- escapes are never encoded
  | .Chr x, .EncNone | .Chr x, .EncUTF8 => addCharUtf8 x accu   -- UTF-8
  | .Chr x, .EncU16 => addCharUtf16 x accu       -- UTF-16
  | .Chr x, .EncU32 => x :: accu                 -- not encoded
  | .Chr x, .EncWide =>                          -- depends on sizeof wchar_t
    if cfg.wcharSize = 2 then addCharUtf16 x accu else x :: accu

/-! ## Rule `char`: one (possibly escaped) character of a literal -/

/-- Take up to `n` leading characters satisfying `p`. -/
def takeUpTo (n : Nat) (p : Char → Bool) (cs : List Char) : List Char × List Char :=
  match n, cs with
  | remaining + 1, head :: tail =>
      if p head then
        let (taken, rest) := takeUpTo remaining p tail
        (head :: taken, rest)
      else ([], cs)
  | _, _ => ([], cs)

/-- OCaml rule `char`: read one character or escape sequence of a char or
    string literal.  The input is non-empty (callers check for `'`, `"`,
    newline and end of input first).  Rule priorities follow ocamllex's
    longest-match-then-first-rule: `\uXXXX`/`\UXXXXXXXX` (universal
    character name), `\x` + hex digits, `\` + 1–3 octal digits, simple
    escapes, then the error cases `\u`/`\U` (incomplete) and `\c`
    (incorrect escape); anything else is a plain character. -/
private def charWithLength (cs : List Char) : M (Chr × List Char × Nat) :=
  match cs with
  | '\\' :: 'u' :: rest =>
    -- universal_character_name: "\\u" hex_quad
    let (h, r) := takeUpTo 4 isHexDigit rest
    if h.length = 4 then
      let value := natOfDigits 16 h
      if validUniversalCharacter value then pure (.Chr value, r, 6)
      else errorAtRange s!"Wrong universal character name U+{hexUpper value}" cs r
    else errorAtRange "incomplete universal character name" cs rest
  | '\\' :: 'U' :: rest =>
    -- universal_character_name: "\\U" hex_quad hex_quad
    let (h, r) := takeUpTo 8 isHexDigit rest
    if h.length = 8 then
      let value := natOfDigits 16 h
      if validUniversalCharacter value then pure (.Chr value, r, 10)
      else errorAtRange s!"Wrong universal character name U+{hexUpper value}" cs r
    else errorAtRange "incomplete universal character name" cs rest
  | '\\' :: 'x' :: rest =>
    -- hexadecimal_escape_sequence: "\\x" hexadecimal_digit+
    let (h, r) := rest.span isHexDigit
    if h.isEmpty then errorAtRange "incorrect escape sequence '\\x'" cs rest
    else
      let v := natOfDigits 16 h
      -- `Int64.of_string` fails beyond 64 bits
      if v ≥ 2 ^ 64 then errorAtRange "overflow in hexadecimal escape sequence" cs r
      else pure (.Esc v, r, h.length + 2)
  | '\\' :: c :: rest =>
    if isOctalDigit c then
      -- octal_escape_sequence: 1 to 3 octal digits
      let (o, r) := takeUpTo 3 isOctalDigit (c :: rest)
      pure (.Esc (natOfDigits 8 o), r, o.length + 1)
    else if isSimpleEscape c then
      pure (.Esc (convertEscape c), rest, 2)
    else
      errorAtRange s!"incorrect escape sequence '\\{c}'" cs rest
  | c :: rest =>
    -- A lone trailing `\` falls in this case too (as in ocamllex, where
    -- `['\x00'-'\x7F']` matches the backslash byte); the caller then
    -- reports the missing terminator.
    if c.toNat ≤ 0x7F then pure (.Chr c.toNat, rest, 1)
    else do
      -- Multi-byte UTF-8 sequences are already decoded in a Lean `String`.
      let min := if c.toNat ≤ 0x7FF then 0x80 else if c.toNat ≤ 0xFFFF then 0x800 else 0x10000
      pure (← checkUtf8 min c.toNat, rest, 1)
  | [] => internalError "char on empty input"

def char (cs : List Char) : M (Chr × List Char) := do
  let (value, rest, _) ← charWithLength cs
  pure (value, rest)

private def literalWithLength (cfg : Config) (enc : encoding) (terminator : Char)
    (missing outOfFuel : String) :
    Nat → List Char → List char_code → Nat → M (List char_code × List Char × Nat)
  | 0, _, _, _ => internalError outOfFuel
  | fuel + 1, cs, accu, consumed =>
    match cs with
    | '\n' :: _ | [] => errorAtStop missing cs
    | head :: rest => do
        if head == terminator then pure (accu.reverse, rest, consumed + 1)
        else
          let (value, rest, width) ← charWithLength cs
          literalWithLength cfg enc terminator missing outOfFuel fuel rest
            (addChar cfg enc value accu) (consumed + width)

/-- OCaml rule `char_literal startp accu`: the body of `'...'` after the
    opening quote.  Characters of char literals are *not* encoded
    (`add_char Cabs.EncU32`). -/
def charLiteral (cfg : Config) (accu : List char_code) (fuel : Nat) (cs : List Char) :
    M (List char_code × List Char) := do
  let (value, rest, _) ← literalWithLength cfg .EncU32 '\''
    "missing terminating \"'\" character" "charLiteral: out of fuel" fuel cs accu 0
  pure (value, rest)

/-- OCaml rule `string_literal startp enc accu`: the body of `"..."`
    after the opening quote; characters are encoded according to `enc`. -/
def stringLiteral (cfg : Config) (enc : encoding) (accu : List char_code)
    (fuel : Nat) (cs : List Char) : M (List char_code × List Char) := do
  let (value, rest, _) ← literalWithLength cfg enc '"'
    "missing terminating '\"' character" "stringLiteral: out of fuel" fuel cs accu 0
  pure (value, rest)

/-- The `(""|"L"|"u"|"U") "'"` and `(""|"L"|"u"|"U"|"u8") "\""` patterns of
    rule `initial`: encoding prefix + opening quote.  Returns the encoding,
    whether it is a string (`true`) or a char (`false`) literal, and the
    input after the quote.  Because ocamllex prefers the longest match,
    `L'a'` is a wide char literal rather than the identifier `L`. -/
def literalPrefix : List Char → Option (encoding × Bool × List Char)
  | '\'' :: r => some (.EncNone, false, r)
  | '"' :: r => some (.EncNone, true, r)
  | 'L' :: '\'' :: r => some (.EncWide, false, r)
  | 'L' :: '"' :: r => some (.EncWide, true, r)
  | 'u' :: '8' :: '"' :: r => some (.EncUTF8, true, r)
  | 'u' :: '\'' :: r => some (.EncU16, false, r)
  | 'u' :: '"' :: r => some (.EncU16, true, r)
  | 'U' :: '\'' :: r => some (.EncU32, false, r)
  | 'U' :: '"' :: r => some (.EncU32, true, r)
  | _ => none

/-! ## Numeric constants -/

/-- `preprocessing_number` = `'.'? ['0'-'9'] (['0'-'9' 'A'-'Z' 'a'-'z' '_' '.']
    | ['e' 'E' 'p' 'P']['+' '-'])*`, longest match.  Returns the matched
    prefix and the rest, or `none` if the input does not start with a
    pp-number. -/
def ppNumber (cs : List Char) : Option (List Char × List Char) :=
  let start : Option (List Char × List Char) :=
    match cs with
    | '.' :: d :: r => if d.isDigit then some (['.', d], r) else none
    | d :: r => if d.isDigit then some ([d], r) else none
    | [] => none
  match start with
  | none => none
  | some (pre, r) =>
    let (body, rest) := go [] false r
    some (pre ++ body, rest)
where
  /-- Greedy scan of the `( ... )*` part (greedy = longest here, since the
      language of the star is prefix-closed at every consumption step). -/
  go (accu : List Char) (allowSign : Bool) : List Char → List Char × List Char
    | [] => (accu.reverse, [])
    | head :: tail =>
      if head.isAlphanum || head == '_' || head == '.' ||
          (allowSign && (head == '+' || head == '-')) then
        go (head :: accu) (head == 'e' || head == 'E' || head == 'p' || head == 'P') tail
      else (accu.reverse, head :: tail)

/-- `integer_suffix`, enumerated: `unsigned_suffix long_suffix? |
    unsigned_suffix long_long_suffix | long_suffix unsigned_suffix? |
    long_long_suffix unsigned_suffix?`. -/
def integerSuffixes : List String :=
  ["", "u", "U", "ul", "uL", "Ul", "UL", "ull", "uLL", "Ull", "ULL",
   "l", "L", "lu", "lU", "Lu", "LU", "ll", "LL", "llu", "llU", "LLu", "LLU"]

/-- The body of an `integer_constant` (`decimal_constant | octal_constant |
    hexadecimal_constant`) at the start of the input; returns the rest. -/
def integerBody : List Char → Option (List Char)
  | '0' :: c :: rest =>
    if c == 'x' || c == 'X' then
      -- hexadecimal_constant: needs at least one hex digit
      let (h, r) := rest.span isHexDigit
      if h.isEmpty then none else some r
    else
      -- octal_constant: '0' octal_digit*
      some ((c :: rest).dropWhile isOctalDigit)
  | ['0'] => some []
  | c :: rest => if isNonzeroDigit c then some (rest.dropWhile isDigit) else none
  | [] => none

/-- Does the whole string match `integer_constant`? -/
def isIntegerConstant (s : List Char) : Bool :=
  match integerBody s with
  | some r => integerSuffixes.contains (String.ofList r)
  | none => false

/-- `exponent_part` (`lo`/`hi` = `'e'`/`'E'`) or `binary_exponent_part`
    (`'p'`/`'P'`): `[eE] sign? digit_sequence`.  Returns the captured
    `expo` (sign included, as in the `as expo` binding) and the rest; if
    there is no exponent, `(none, cs)`. -/
def scanExponent (lo hi : Char) (cs : List Char) : Option String × List Char :=
  match cs with
  | c :: rest =>
    if c == lo || c == hi then
      let (sign, r1) :=
        match rest with
        | s :: r => if s == '+' || s == '-' then ([s], r) else ([], rest)
        | [] => ([], rest)
      let (ds, r2) := r1.span isDigit
      if ds.isEmpty then (none, cs) else (some (String.ofList (sign ++ ds)), r2)
    else (none, cs)
  | [] => (none, cs)

/-- `floating_suffix` = `['f' 'l' 'F' 'L']`, as `Some (String.make 1 c)`. -/
def scanFloatSuffix : List Char → Option String × List Char
  | c :: rest =>
    if c == 'f' || c == 'l' || c == 'F' || c == 'L' then (some (String.singleton c), rest)
    else (none, c :: rest)
  | [] => (none, [])

/-- An optional `as` capture: `None` for an empty (absent) digit sequence. -/
def optStr (ds : List Char) : Option String := if ds.isEmpty then none else some (String.ofList ds)

/-- Does the whole string match `decimal_floating_constant`?  If so, the
    `Cabs.floatInfo` that rule `initial` builds for it. -/
def decimalFloat (s : List Char) : Option floatInfo :=
  let (d1, r1) := s.span isDigit
  match r1 with
  | '.' :: r2 =>
    -- fractional_constant exponent_part? floating_suffix?
    let (d2, r3) := r2.span isDigit
    if d1.isEmpty && d2.isEmpty then none
    else
      let (expo, r4) := scanExponent 'e' 'E' r3
      let (suffix, r5) := scanFloatSuffix r4
      if r5.isEmpty then
        some { isHex_FI := false, integer_FI := optStr d1, fraction_FI := optStr d2,
               exponent_FI := expo, suffix_FI := suffix }
      else none
  | _ =>
    -- digit_sequence exponent_part floating_suffix?
    if d1.isEmpty then none
    else
      match scanExponent 'e' 'E' r1 with
      | (none, _) => none
      | (some expo, r4) =>
        let (suffix, r5) := scanFloatSuffix r4
        if r5.isEmpty then
          some { isHex_FI := false, integer_FI := some (String.ofList d1), fraction_FI := none,
                 exponent_FI := some expo, suffix_FI := suffix }
        else none

/-- Does the whole string match `hexadecimal_floating_constant`?  If so,
    its `Cabs.floatInfo`. -/
def hexFloat (s : List Char) : Option floatInfo :=
  match s with
  | '0' :: x :: r0 =>
    if x == 'x' || x == 'X' then
      let (h1, r1) := r0.span isHexDigit
      let (h2, r3, hasDot) :=
        match r1 with
        | '.' :: r2 => let (h2, r3) := r2.span isHexDigit; (h2, r3, true)
        | _ => ([], r1, false)
      if (hasDot && h1.isEmpty && h2.isEmpty) || (!hasDot && h1.isEmpty) then none
      else
        match scanExponent 'p' 'P' r3 with
        | (none, _) => none
        | (some expo, r4) =>
          let (suffix, r5) := scanFloatSuffix r4
          if r5.isEmpty then
            some { isHex_FI := true, integer_FI := optStr h1, fraction_FI := optStr h2,
                   exponent_FI := some expo, suffix_FI := suffix }
          else none
    else none
  | _ => none

/-- The numeric-constant cases of rule `initial`.  ocamllex picks the
    longest match, and `preprocessing_number` matches at least as much as
    any of `integer_constant`, `decimal_floating_constant`,
    `hexadecimal_floating_constant` (each is a sub-language of it); on
    equal length the earlier rule wins.  So: scan the pp-number, then
    classify the whole of it, in rule order. -/
def numberConstant (num : List Char) : M constant :=
  if isIntegerConstant num then pure (.CONST_INT (String.ofList num))
  else
    match decimalFloat num with
    | some fi => pure (.CONST_FLOAT fi)
    | none =>
      match hexFloat num with
      | some fi => pure (.CONST_FLOAT fi)
      | none =>
        error s!"invalid numerical constant '{String.ofList num}' These characters form a preprocessor number, but not a constant"

/-! ## Punctuators -/

/-- The punctuator rules of `initial`, longest first (ocamllex longest
    match); digraphs `<%`, `%>`, `<:`, `:>` included. -/
def punctuators : List (String × (loc → token)) :=
  [ ("...", .ELLIPSIS), ("<<=", .LEFT_ASSIGN), (">>=", .RIGHT_ASSIGN),
    ("+=", .ADD_ASSIGN), ("-=", .SUB_ASSIGN), ("*=", .MUL_ASSIGN), ("/=", .DIV_ASSIGN),
    ("%=", .MOD_ASSIGN), ("|=", .OR_ASSIGN), ("&=", .AND_ASSIGN), ("^=", .XOR_ASSIGN),
    ("<<", .LEFT), (">>", .RIGHT), ("==", .EQEQ), ("!=", .NEQ), ("<=", .LEQ), (">=", .GEQ),
    ("++", .INC), ("--", .DEC), ("->", .PTR), ("&&", .ANDAND), ("||", .BARBAR),
    ("<%", .LBRACE), ("%>", .RBRACE), ("<:", .LBRACK), (":>", .RBRACK),
    ("=", .EQ), ("<", .LT), (">", .GT), ("+", .PLUS), ("-", .MINUS), ("*", .STAR),
    ("/", .SLASH), ("%", .PERCENT), ("!", .BANG), ("&", .AND), ("|", .BAR), ("^", .HAT),
    ("?", .QUESTION), (":", .COLON), ("~", .TILDE), ("{", .LBRACE), ("}", .RBRACE),
    ("[", .LBRACK), ("]", .RBRACK), ("(", .LPAREN), (")", .RPAREN), (";", .SEMICOLON),
    (",", .COMMA), (".", .DOT) ]

/-- Longest punctuator at the start of the input, with the rest. -/
private def punctuatorWithLength (cs : List Char) : Option ((loc → token) × List Char × Nat) :=
  go punctuators
where
  go : List (String × (loc → token)) → Option ((loc → token) × List Char × Nat)
    | [] => none
    | (s, mk) :: ps =>
      let sl := s.toList
      if sl.isPrefixOf cs then some (mk, cs.drop sl.length, sl.length) else go ps

def punctuator (cs : List Char) : Option ((loc → token) × List Char) := do
  let (constructor, rest, _) ← punctuatorWithLength cs
  pure (constructor, rest)

/-! ## Comments and `#` lines -/

/-- OCaml rule `multiline_comment`: skip to the closing `*/`, counting
    newlines.  Deviation: "unterminated comment" is an `error` in CompCert
    (lexing continues to `EOF`); here it aborts. -/
private def multilineCommentWithLength (consumed : Nat) : List Char → M (List Char × Nat)
  | [] => errorAtStop "unterminated comment" []
  | '*' :: '/' :: rest => pure (rest, consumed + 2)
  | '\n' :: rest => do newLine; multilineCommentWithLength (consumed + 1) rest
  | _ :: rest => multilineCommentWithLength (consumed + 1) rest

def multilineComment (cs : List Char) : M (List Char) :=
  (multilineCommentWithLength 0 cs).map (·.1)

/-- OCaml rule `singleline_comment`: skip to and including the newline. -/
private def singlelineCommentWithLength (consumed : Nat) : List Char → M (List Char × Nat)
  | [] => pure ([], consumed)
  | '\n' :: rest => do newLine; pure (rest, consumed + 1)
  | _ :: rest => singlelineCommentWithLength (consumed + 1) rest

def singlelineComment (cs : List Char) : M (List Char) :=
  (singlelineCommentWithLength 0 cs).map (·.1)

/-- First alternative of rule `hash` (without the trailing newline):
    `whitespace+ (digit+ as n) whitespace* "\"" ([^ '\n' '\"']* as file) "\"" [^ '\n']*`.
    Returns `(n, file)`. -/
def lineMarker (line : List Char) : Option (List Char × List Char) :=
  let (ws, l1) := line.span isWs
  if ws.isEmpty then none
  else
    let (ds, l2) := l1.span isDigit
    if ds.isEmpty then none
    else
      match l2.dropWhile isWs with
      | '"' :: l4 =>
        let (file, l5) := l4.span (· != '"')
        match l5 with
        | '"' :: _ => some (ds, file)
        | _ => none
      | _ => none

/-- Second alternative of rule `hash` (without the trailing newline):
    `whitespace* "pragma" whitespace+ ([^ '\n']* as s)`.  The leading
    whitespace is consumed greedily, trailing whitespace stays in `s`
    (checked against `ccomp`: `#pragma   pack(1)  ` gives `"pack(1)  "`). -/
def pragmaLine (line : List Char) : Option (List Char) :=
  match line.dropWhile isWs with
  | 'p' :: 'r' :: 'a' :: 'g' :: 'm' :: 'a' :: l2 =>
    let (ws, s) := l2.span isWs
    if ws.isEmpty then none else some s
  | _ => none

/-- OCaml `int_of_string`'s upper bound (63-bit OCaml `int`). -/
def ocamlMaxInt : Nat := 4611686018427387903

/-- OCaml rule `hash`: a `#` line (the `#` is already consumed).  "We assume
    gcc -E syntax but try to tolerate variations."  Returns the `PRAGMA`
    token if the line is a `#pragma`, and the input after the line.  All
    three alternatives consume the whole line including its newline; at
    end of input without a newline it is a fatal error. -/
private def hashWithLength (cs : List Char) : M (Option PreToken × List Char × Nat) := do
  let (line, rest) := cs.span (· != '\n')
  match rest with
  | [] => fatalError "unexpected end of file"
  | _ :: after =>
    match lineMarker line with
    | some (digits, file) => do
      -- Line marker `# n "file"`: the *next* line is line `n` of `file`
      -- (no `new_line` here, `pos_lnum` is set directly).
      let n := natOfDigits 10 digits
      let n ← if n > ocamlMaxInt then do
                warning "Unnamed" "invalid line number"
                pure (← get).lineno
              else pure n
      modify fun st => { st with filename := String.ofList file, lineno := n }
      pure (none, after, line.length + 1)
    | none =>
      match pragmaLine line with
      | some s => do
        let l := currentLoc (← get)
        newLine
        pure (some (.tok (.PRAGMA (String.ofList s, l))), after, line.length + 1)
      | none => do
        warning "Unnamed" "unrecognized '#' line"
        newLine
        pure (none, after, line.length + 1)

def hash (cs : List Char) : M (Option PreToken × List Char) := do
  let (value, rest, _) ← hashWithLength cs
  pure (value, rest)

/-! ## Rules `initial` / `initial_linebegin` and the token loop -/

/-- Result of one step of the scanner: a token, or some skipped input
    (whitespace, comment, line marker, ignored keyword) after which
    scanning resumes — in `initial_linebegin` mode if `lineBegin`. -/
inductive Step where
  | emit (t : PreToken) (rest : List Char) (lineBegin : Bool)
  | skip (rest : List Char) (lineBegin : Bool)

/-- OCaml rule `initial`, one step (the recursive `initial lexbuf` calls
    become `Step.skip`).  Rule order below reproduces ocamllex's
    longest-match / first-rule resolution:
    newline, whitespace, comments, numbers (a pp-number is never shorter
    than a punctuator starting with `.`), literal prefixes (`L'` beats the
    identifier `L`), punctuators, identifiers, EOF, invalid symbol. -/
private def initialWithFuel (cfg : Config) (fuel : Nat) (cs : List Char) : M (Step × Nat) := do
  let l := currentLoc (← get)
  match cs with
  | [] => pure (.emit (.tok (.EOF ())) [] false, 0)
  | '\n' :: rest => do newLine; pure (.skip rest true, 1)
  | '/' :: '*' :: rest => do
      let (rest, consumed) ← withErrorStart cs (multilineCommentWithLength 2 rest)
      pure (.skip rest false, consumed)
  | '/' :: '/' :: rest => do
      let (rest, consumed) ← singlelineCommentWithLength 2 rest
      pure (.skip rest true, consumed)
  | c :: rest =>
    if isWs c then
      let (whitespace, rest) := rest.span isWs
      pure (.skip rest false, whitespace.length + 1)
    else
      match ppNumber cs with
      | some (num, rest') => do
        let cst ← numberConstant num
        pure (.emit (.tok (.CONSTANT (cst, l))) rest' false, num.length)
      | none =>
        match literalPrefix cs with
        | some (enc, false, rest') => do
          let (chars, rest'', consumed) ← withErrorStart cs
            (literalWithLength cfg .EncU32 '\'' "missing terminating \"'\" character"
              "charLiteral: out of fuel" fuel rest' [] (if enc == .EncNone then 1 else 2))
          pure (.emit (.tok (.CONSTANT (.CONST_CHAR enc chars, l))) rest'' false, consumed)
        | some (enc, true, rest') => do
          let (chars, rest'', consumed) ← withErrorStart cs
            (literalWithLength cfg enc '"' "missing terminating '\"' character"
              "stringLiteral: out of fuel" fuel rest' []
              (if enc == .EncNone then 1 else if enc == .EncUTF8 then 3 else 2))
          pure (.emit (.tok (.STRING_LITERAL ((enc, chars), l))) rest'' false, consumed)
        | none =>
          match punctuatorWithLength cs with
          | some (mk, rest', consumed) => pure (.emit (.tok (mk l)) rest' false, consumed)
          | none =>
            if isIdentNondigit c then
              let (idChars, rest') := cs.span isIdentChar
              let id := String.ofList idChars
              if cfg.ignoreExtension && id == "__extension__" then
                pure (.skip rest' false, idChars.length)
              else do
                pure (.emit (← identOrKeyword idChars) rest' false, idChars.length)
            else
              fatalError s!"invalid symbol {ocamlCharLiteral c}"

def initial (cfg : Config) (cs : List Char) : M Step :=
  (initialWithFuel cfg (cs.length + 1) cs).map (·.1)

/-- The whitespace-skipping part of rule `initial_linebegin`. -/
private def skipLineBeginWithLength (consumed : Nat) : List Char → M (List Char × Nat)
  | '\n' :: rest => do newLine; skipLineBeginWithLength (consumed + 1) rest
  | c :: rest =>
      if isWs c then skipLineBeginWithLength (consumed + 1) rest else pure (c :: rest, consumed)
  | [] => pure ([], consumed)

def skipLineBegin (cs : List Char) : M (List Char) :=
  (skipLineBeginWithLength 0 cs).map (·.1)

/-- OCaml rule `initial_linebegin`, one step: skip whitespace and
    newlines; a `#` starts a `hash` line; otherwise fall through to
    `initial`. -/
private def initialLinebeginWithFuel (cfg : Config) (fuel : Nat) (cs : List Char) : M Step := do
  let cs ← skipLineBegin cs
  match cs with
  | '#' :: rest => do
    match ← hash rest with
    | (some t, rest') => pure (.emit t rest' true)
    | (none, rest') => pure (.skip rest' true)
  | _ => (initialWithFuel cfg fuel cs).map (·.1)

def initialLinebegin (cfg : Config) (cs : List Char) : M Step :=
  initialLinebeginWithFuel cfg (cs.length + 1) cs

/-- OCaml `lexer : lexbuf -> Pre_parser.token` (the first one): produce
    the next token, starting in `initial_linebegin` mode iff at the
    beginning of a line.  Returns the token, the remaining input and
    whether the next token starts at a line beginning (true only after a
    `PRAGMA`, whose rule consumes the newline).  `fuel` must exceed the
    length of the input: every `Step.skip` consumes at least one
    character. -/
private def nextTokenWithBound (cfg : Config) (bound : Nat) :
    Nat → Bool → List Char → M (PreToken × List Char × Bool)
  | 0, _, _ => internalError "nextToken: out of fuel"
  | fuel + 1, lineBegin, cs => do
    let step ← if lineBegin then initialLinebeginWithFuel cfg bound cs
      else (initialWithFuel cfg bound cs).map (·.1)
    match step with
    | .emit t rest lb => pure (t, rest, lb)
    | .skip rest lb => nextTokenWithBound cfg bound fuel lb rest

def nextToken (cfg : Config) (fuel : Nat) (lineBegin : Bool) (cs : List Char) :
    M (PreToken × List Char × Bool) :=
  nextTokenWithBound cfg (cs.length + 1) fuel lineBegin cs

private structure LocatedScan where
  token : PreToken
  rest : List Char
  lineBegin : Bool
  startChars : List Char
  startLoc : loc
  skipped : Nat
  consumed : Nat

private def nextTokenLocatedWithLength (cfg : Config) (bound : Nat) :
    Nat → Bool → List Char → Nat → M LocatedScan
  | 0, _, _, _ => internalError "nextTokenLocated: out of fuel"
  | fuel + 1, lineBegin, cs, skipped => do
    if lineBegin then
      let (trimmed, whitespace) ← skipLineBeginWithLength 0 cs
      match trimmed with
      | '#' :: afterHash =>
        let start ← get
        match ← hashWithLength afterHash with
        | (some token, rest, consumed) =>
          pure { token, rest, lineBegin := true, startChars := afterHash
                 startLoc := currentLoc start, skipped := skipped + whitespace + 1, consumed }
        | (none, rest, consumed) =>
            nextTokenLocatedWithLength cfg bound fuel true rest (skipped + whitespace + 1 + consumed)
      | _ =>
        let start ← get
        match ← initialWithFuel cfg bound trimmed with
        | (.emit token rest nextLineBegin, consumed) =>
          pure { token, rest, lineBegin := nextLineBegin, startChars := trimmed
                 startLoc := currentLoc start, skipped := skipped + whitespace, consumed }
        | (.skip rest nextLineBegin, consumed) =>
          nextTokenLocatedWithLength cfg bound fuel nextLineBegin rest (skipped + whitespace + consumed)
    else
      let start ← get
      match ← initialWithFuel cfg bound cs with
      | (.emit token rest nextLineBegin, consumed) =>
        pure { token, rest, lineBegin := nextLineBegin, startChars := cs
               startLoc := currentLoc start, skipped, consumed }
      | (.skip rest nextLineBegin, consumed) =>
        nextTokenLocatedWithLength cfg bound fuel nextLineBegin rest (skipped + consumed)

/-- Position-preserving counterpart of `nextToken`.  It returns the suffix
    at the token's `lexeme_start_p` plus the logical filename and line there.
    This is a separate path so the legacy lexer state and `run` evaluator stay
    unchanged. -/
def nextTokenLocated (cfg : Config) (fuel : Nat) (lineBegin : Bool) (cs : List Char) :
    M (PreToken × List Char × Bool × List Char × String × Nat) := do
  let result ← nextTokenLocatedWithLength cfg (cs.length + 1) fuel lineBegin cs 0
  pure (result.token, result.rest, result.lineBegin, result.startChars,
    result.startLoc.filename, result.startLoc.lineno)

def beginningOfLineAt (bytes : List UInt8) (byteOffset : Nat) : Nat :=
  ((bytes.take byteOffset).foldl
    (fun position byte =>
      let nextOffset := position.1 + 1
      (nextOffset, if byte.toNat == 0x0A then nextOffset else position.2))
    (0, 0)).2

def sourcePositionAt (bytes : List UInt8) (filename : String) (line byteOffset : Nat) :
    SourcePosition :=
  { filename, line, beginningOfLine := beginningOfLineAt bytes byteOffset, byteOffset }

private def locateScanError (bytes : List UInt8) (totalBytes : Nat)
    (failure : ScanError) : LexError :=
  match failure.hint with
  | some { startLoc := some startLoc, startRemainingBytes, stopRemainingBytes } =>
      let startOffset := totalBytes - startRemainingBytes
      let stopOffset := totalBytes - stopRemainingBytes
      let start := sourcePositionAt bytes startLoc.filename startLoc.lineno startOffset
      let stop := sourcePositionAt bytes failure.error.loc.filename
        failure.error.loc.lineno stopOffset
      { failure.error with position := some stop, span := some { start, stop } }
  | _ => failure.error

private def advanceBytes (byteOffset beginningOfLine : Nat) :
    Nat → List Char → Nat × Nat
  | 0, _ | _, [] => (byteOffset, beginningOfLine)
  | count + 1, head :: rest =>
      let nextOffset := byteOffset + utf8ByteLength head
      advanceBytes nextOffset (if head == '\n' then nextOffset else beginningOfLine) count rest

private def tokenizeLocatedLoopFrom (cfg : Config) (bound : Nat) :
    Nat → Bool → List Char → List LocatedPreToken → Nat → Nat → M (List LocatedPreToken)
  | 0, _, _, _, _, _ => internalError "tokenizeLocatedLoop: out of fuel"
  | fuel + 1, lineBegin, cs, acc, byteOffset, beginningOfLine => do
    let result ← nextTokenLocatedWithLength cfg bound bound lineBegin cs 0
    let stopState ← get
    let (startOffset, startBeginningOfLine) :=
      advanceBytes byteOffset beginningOfLine result.skipped cs
    let (stopOffset, stopBeginningOfLine) :=
      advanceBytes startOffset startBeginningOfLine result.consumed result.startChars
    let located :=
      { token := result.token
        span :=
          { start := { filename := result.startLoc.filename, line := result.startLoc.lineno
                       beginningOfLine := startBeginningOfLine, byteOffset := startOffset }
            stop := { filename := stopState.filename, line := stopState.lineno
                      beginningOfLine := stopBeginningOfLine, byteOffset := stopOffset } } }
    match result.token with
    | .tok (.EOF ()) => pure (located :: acc).reverse
    | _ =>
        tokenizeLocatedLoopFrom cfg bound fuel result.lineBegin result.rest (located :: acc)
          stopOffset stopBeginningOfLine

/-- Located token loop.  The physical cursor advances over each consumed
    character once, counting UTF-8 bytes as OCaml's `Lexing.position` does.
    The legacy scanner state and lightweight successful path stay unchanged. -/
def tokenizeLocatedLoop (cfg : Config) (bytes : List UInt8) (totalBytes : Nat)
    (fuel : Nat) (lineBegin : Bool) (cs : List Char) (acc : List LocatedPreToken) :
    M (List LocatedPreToken) :=
  let byteOffset := totalBytes - utf8ByteLengthList cs
  tokenizeLocatedLoopFrom cfg (cs.length + 1) fuel lineBegin cs acc byteOffset
    (beginningOfLineAt bytes byteOffset)

/-- Token loop: `nextToken` until `EOF` (included).  Every non-`EOF` token
    consumes at least one character, so `fuel = input length + 1`
    suffices. -/
private def tokenizeLoopWithBound (cfg : Config) (bound : Nat) :
    Nat → Bool → List Char → List PreToken → M (List PreToken)
  | 0, _, _, _ => internalError "tokenizeLoop: out of fuel"
  | fuel + 1, lineBegin, cs, acc => do
    let (t, rest, lb) ← nextTokenWithBound cfg bound bound lineBegin cs
    match t with
    | .tok (.EOF ()) => pure (t :: acc).reverse
    | _ => tokenizeLoopWithBound cfg bound fuel lb rest (t :: acc)

def tokenizeLoop (cfg : Config) (fuel : Nat) (lineBegin : Bool) (cs : List Char)
    (acc : List PreToken) : M (List PreToken) :=
  tokenizeLoopWithBound cfg (cs.length + 1) fuel lineBegin cs acc

/-- Run the lexer on the whole text (OCaml `init filename` + repeated
    `lexer`): the token list ending with `EOF`, plus the warnings in
    order of emission.  Lexing starts on line 1 of `filename`, at a line
    beginning (`pos_cnum = pos_bol`). -/
def run (cfg : Config) (filename : String) (text : String) :
    Except LexError (List PreToken × List Warning) :=
  let cs := text.toList
  let bound := cs.length + 1
  match (tokenizeLoopWithBound cfg bound bound true cs []).run { filename, lineno := 1 } with
  | .ok (toks, st) => .ok (toks, st.warnings.reverse)
  | .error failure => .error failure.error

/-- Additive source-position-preserving entry point.  Its token projection and
    warnings are the same as `run`; existing token and public run APIs are
    unchanged.  Spans are half-open absolute UTF-8 byte ranges. -/
def runLocated (cfg : Config) (filename : String) (text : String) :
    Except LexError (List LocatedPreToken × List Warning) :=
  let cs := text.toList
  let bytes := text.toUTF8.toList
  match (tokenizeLocatedLoop cfg bytes bytes.length (cs.length + 1) true cs []).run
      { filename, lineno := 1 } with
  | .ok (tokens, st) => .ok (tokens, st.warnings.reverse)
  | .error failure => .error (locateScanError bytes bytes.length failure)

/-- Main entry point: the token sequence CompCert's `Lexer.mll` produces
    for the preprocessed C text `text` of file `filename` (default
    `Config`), ending with `EOF`.  Identifiers are `PreToken.name`;
    adjacent string literals are *not* merged (see
    `concatStringLiterals`).  Errors are rendered as
    `file:line:column: error: msg` for failures with a precise located span,
    falling back to `file:line: error: msg` otherwise.  Successful scans use
    the lightweight `run` path; only failures are replayed through
    `runLocated`. -/
def tokenize (filename : String) (text : String) : Except String (List PreToken) :=
  match run {} filename text with
  | .ok (toks, _) => .ok toks
  | .error fallback =>
      match runLocated {} filename text with
      | .error located => .error (toString located)
      | .ok _ => .error (toString fallback)

/-! ## Strict ByteArray entry points

The compiler-facing input path is often a byte buffer rather than a Lean
`String`.  `String.ofUTF8` is deliberately not used here: this decoder keeps
the OCaml lexer boundary explicit and rejects every non-canonical UTF-8
sequence before handing the resulting scalar string to the existing lexer.
-/

structure Utf8Error where
  byteOffset : Nat
  line : Nat
  msg : String
deriving Repr, DecidableEq

def utf8Failure {α : Type} (byteOffset line : Nat) (msg : String) : Except Utf8Error α :=
  .error { byteOffset, line, msg }

def isUtf8Continuation (b : UInt8) : Bool :=
  0x80 ≤ b.toNat && b.toNat ≤ 0xBF

/-- Validate a decoded scalar and retain the reason when the encoding is not
    canonical.  The lower bound catches overlong encodings; the other checks
    are the Unicode scalar-value restrictions. -/
def decodeUtf8Scalar (byteOffset line minimum value : Nat) : Except Utf8Error Char :=
  if value < minimum then
    utf8Failure byteOffset line "overlong UTF-8 encoding"
  else if value ≥ 0xD800 && value ≤ 0xDFFF then
    utf8Failure byteOffset line "UTF-8 encoding of a surrogate"
  else if value > 0x10FFFF then
    utf8Failure byteOffset line "UTF-8 code point out of range"
  else
    .ok (Char.ofNat value)

/-- Consume exactly `count` continuation bytes.  The returned list is in
    source order, and `byteOffset` points at the next byte to inspect. -/
def takeUtf8Continuations (byteOffset line : Nat) : Nat → List UInt8 →
    Except Utf8Error (List Nat × List UInt8)
  | 0, rest => .ok ([], rest)
  | _ + 1, [] => utf8Failure byteOffset line "truncated UTF-8 sequence"
  | count + 1, b :: rest =>
      if isUtf8Continuation b then
        match takeUtf8Continuations (byteOffset + 1) line count rest with
        | .ok (tail, rest') => .ok (b.toNat :: tail, rest')
        | .error e => .error e
      else
        utf8Failure byteOffset line "malformed UTF-8 continuation byte"

def decodeUtf8Bytes (bytes : List UInt8) : Except Utf8Error String :=
  go (bytes.length + 1) bytes 0 1 []
where
  /-- Fuel decreases once per decoded scalar.  A valid scalar consumes at
      least one byte, so the initial `length + 1` fuel is sufficient. -/
  go : Nat → List UInt8 → Nat → Nat → List Char → Except Utf8Error String
  | 0, _, byteOffset, line, _ =>
      utf8Failure byteOffset line "internal UTF-8 decoder fuel exhausted"
  | _ + 1, [], _, _, acc => .ok (String.ofList acc.reverse)
  | fuel + 1, b :: rest, byteOffset, line, acc =>
      let first := b.toNat
      if first ≤ 0x7F then
        let line' := if first == 0x0A then line + 1 else line
        go fuel rest (byteOffset + 1) line' (Char.ofNat first :: acc)
      else if first < 0xC0 then
        utf8Failure byteOffset line "malformed UTF-8 sequence"
      else if first ≤ 0xC1 then
        match takeUtf8Continuations (byteOffset + 1) line 1 rest with
        | .error e => .error e
        | .ok _ => utf8Failure byteOffset line "overlong UTF-8 encoding"
      else if first ≤ 0xDF then
        match takeUtf8Continuations (byteOffset + 1) line 1 rest with
        | .error e => .error e
        | .ok ([c₁], rest') => do
            let c ← decodeUtf8Scalar byteOffset line 0x80
              ((first - 0xC0) * 0x40 + (c₁ - 0x80))
            go fuel rest' (byteOffset + 2) line (c :: acc)
        | .ok _ => utf8Failure byteOffset line "internal UTF-8 decoder error"
      else if first ≤ 0xEF then
        match takeUtf8Continuations (byteOffset + 1) line 2 rest with
        | .error e => .error e
        | .ok ([c₁, c₂], rest') => do
            let c ← decodeUtf8Scalar byteOffset line 0x800
              ((first - 0xE0) * 0x1000 + (c₁ - 0x80) * 0x40 + (c₂ - 0x80))
            go fuel rest' (byteOffset + 3) line (c :: acc)
        | .ok _ => utf8Failure byteOffset line "internal UTF-8 decoder error"
      else if first ≤ 0xF4 then
        match takeUtf8Continuations (byteOffset + 1) line 3 rest with
        | .error e => .error e
        | .ok ([c₁, c₂, c₃], rest') => do
            let c ← decodeUtf8Scalar byteOffset line 0x10000
              ((first - 0xF0) * 0x40000 + (c₁ - 0x80) * 0x1000 +
                (c₂ - 0x80) * 0x40 + (c₃ - 0x80))
            go fuel rest' (byteOffset + 4) line (c :: acc)
        | .ok _ => utf8Failure byteOffset line "internal UTF-8 decoder error"
      else
        utf8Failure byteOffset line "UTF-8 code point out of range"

def utf8ErrorToLexError (filename : String) (e : Utf8Error) : LexError :=
  { loc := { filename, lineno := e.line },
    msg := s!"{e.msg} at byte offset {e.byteOffset}" }

/-- Structured lexer entry point for raw UTF-8 bytes.  Successful decoding is
    delegated to `run`, so tokenization and the existing String API stay in
    one implementation. -/
def runBytes (cfg : Config) (filename : String) (bytes : ByteArray) :
    Except LexError (List PreToken × List Warning) :=
  match decodeUtf8Bytes bytes.toList with
  | .ok text => run cfg filename text
  | .error e => .error (utf8ErrorToLexError filename e)

/-- Raw-byte counterpart of `runLocated`; decoding remains as strict as
    `runBytes`, and successful tokens carry exact source-byte spans. -/
def runBytesLocated (cfg : Config) (filename : String) (bytes : ByteArray) :
    Except LexError (List LocatedPreToken × List Warning) :=
  match decodeUtf8Bytes bytes.toList with
  | .ok text => runLocated cfg filename text
  | .error e => .error (utf8ErrorToLexError filename e)

/-- String-rendering ByteArray counterpart of `tokenize`. -/
def tokenizeBytes (filename : String) (bytes : ByteArray) : Except String (List PreToken) :=
  match runBytes {} filename bytes with
  | .ok (toks, _) => .ok toks
  | .error fallback =>
      match runBytesLocated {} filename bytes with
      | .error located => .error (toString located)
      | .ok _ => .error (toString fallback)

/-! ## String literal concatenation (OCaml `tokens_stream`/`doConcat`)

In CompCert, adjacent string literals are *not* merged by the lexer rules
nor by the verified parser grammar (`Parser.vy` has a single
`STRING_LITERAL` where a string is expected): the pre-parser grammar
(`pre_parser.mly`, `string_literals_list`) accepts a sequence of
literals, and `Lexer.tokens_stream` — the OCaml function that converts
the recorded `Pre_parser.token`s into `Parser.token`s after the
pre-parser has run — merges runs of consecutive `STRING_LITERAL`s (its
local `doConcat`).  `tokenize` therefore leaves them separate;
`concatStringLiterals` is the `doConcat` step, to be applied to the
`Parser.token` list produced by the pre-parser stage. -/

/-- The merge of a run of consecutive literals `run` given in source
    order (leftmost first), exactly as OCaml's `doConcat` recurses: the
    merge of the tail is computed first; if its contents are empty it is
    dropped (the head keeps its own encoding), otherwise the encodings are
    combined (error location: the first literal, `l0`) and the contents
    appended. -/
def mergeRun (l0 : loc) : List (encoding × List char_code) →
    Except LexError (encoding × List char_code)
  | [] => .ok (.EncNone, [])
  | [x] => .ok x
  | (enc, str) :: tail => do
    let (enc'', str'') ← mergeRun l0 tail
    if str''.isEmpty then pure (enc, str)
    else pure (← combineEncodings l0 enc enc'', str ++ str'')

/-- Port of `doConcat` in OCaml `tokens_stream`: merge every run of
    consecutive `STRING_LITERAL` tokens into one, carrying the location
    of the first literal.  `pending` is the current run (reversed) with
    the location of its first literal. -/
def concatStringLiterals (ts : List token) : Except LexError (List token) :=
  go none ts
where
  flush (pending : Option (loc × List (encoding × List char_code))) (ts : List token) :
      Except LexError (List token) :=
    match pending with
    | none => .ok ts
    | some (l0, run) => do
      let (enc, str) ← mergeRun l0 run.reverse
      pure (.STRING_LITERAL ((enc, str), l0) :: ts)
  go (pending : Option (loc × List (encoding × List char_code))) :
      List token → Except LexError (List token)
    | [] => flush pending []
    | .STRING_LITERAL ((enc, str), l) :: rest =>
      match pending with
      | none => go (some (l, [(enc, str)])) rest
      | some (l0, run) => go (some (l0, (enc, str) :: run)) rest
    | t :: rest => do
      let ts ← go none rest
      flush pending (t :: ts)

/-! ## Debug printing -/

/-- `Cabs.floatInfo` back to (approximately) its source text. -/
def floatInfoToString (fi : floatInfo) : String :=
  (if fi.isHex_FI then "0x" else "") ++
  fi.integer_FI.getD "" ++
  (match fi.fraction_FI with | some f => "." ++ f | none => if fi.integer_FI.isNone then "." else "") ++
  (match fi.exponent_FI with | some e => (if fi.isHex_FI then "p" else "e") ++ e | none => "") ++
  fi.suffix_FI.getD ""

/-- `Cabs.encoding` prefix as in the source. -/
def encodingToString : encoding → String
  | .EncNone => ""
  | .EncWide => "L"
  | .EncU16 => "u"
  | .EncU32 => "U"
  | .EncUTF8 => "u8"

/-- `Cabs.constant` for debugging. -/
def constantToString : constant → String
  | .CONST_INT s => s!"INT {s}"
  | .CONST_FLOAT fi => s!"FLOAT {floatInfoToString fi}"
  | .CONST_CHAR enc cs => s!"CHAR {encodingToString enc}{cs}"
  | .CONST_STRING enc cs => s!"STRING {encodingToString enc}{cs}"

/-- The name of a `Parser.token` constructor with its payload (no location). -/
def tokenToString : token → String
  | .XOR_ASSIGN _ => "XOR_ASSIGN" | .WHILE _ => "WHILE" | .VOLATILE _ => "VOLATILE"
  | .VOID _ => "VOID" | .VAR_NAME (s, _) => s!"VAR_NAME({s})" | .UNSIGNED _ => "UNSIGNED"
  | .UNION _ => "UNION" | .UNDERSCORE_BOOL _ => "UNDERSCORE_BOOL"
  | .TYPEDEF_NAME (s, _) => s!"TYPEDEF_NAME({s})" | .TYPEDEF _ => "TYPEDEF" | .TILDE _ => "TILDE"
  | .SWITCH _ => "SWITCH" | .SUB_ASSIGN _ => "SUB_ASSIGN" | .STRUCT _ => "STRUCT"
  | .STRING_LITERAL ((enc, cs), _) => s!"STRING_LITERAL({encodingToString enc}{cs})"
  | .STATIC_ASSERT _ => "STATIC_ASSERT" | .STATIC _ => "STATIC" | .STAR _ => "STAR"
  | .SLASH _ => "SLASH" | .SIZEOF _ => "SIZEOF" | .SIGNED _ => "SIGNED" | .SHORT _ => "SHORT"
  | .SEMICOLON _ => "SEMICOLON" | .RPAREN _ => "RPAREN" | .RIGHT_ASSIGN _ => "RIGHT_ASSIGN"
  | .RIGHT _ => "RIGHT" | .RETURN _ => "RETURN" | .RESTRICT _ => "RESTRICT"
  | .REGISTER _ => "REGISTER" | .RBRACK _ => "RBRACK" | .RBRACE _ => "RBRACE"
  | .QUESTION _ => "QUESTION" | .PTR _ => "PTR" | .PRAGMA (s, _) => s!"PRAGMA({s.quote})"
  | .PLUS _ => "PLUS" | .PERCENT _ => "PERCENT" | .PACKED _ => "PACKED"
  | .OTHER_NAME (s, _) => s!"OTHER_NAME({s})" | .OR_ASSIGN _ => "OR_ASSIGN"
  | .NORETURN _ => "NORETURN" | .NEQ _ => "NEQ" | .MUL_ASSIGN _ => "MUL_ASSIGN"
  | .MOD_ASSIGN _ => "MOD_ASSIGN" | .MINUS _ => "MINUS" | .LT _ => "LT" | .LPAREN _ => "LPAREN"
  | .LONG _ => "LONG" | .LEQ _ => "LEQ" | .LEFT_ASSIGN _ => "LEFT_ASSIGN" | .LEFT _ => "LEFT"
  | .LBRACK _ => "LBRACK" | .LBRACE _ => "LBRACE" | .INT _ => "INT" | .INLINE _ => "INLINE"
  | .INC _ => "INC" | .IF_ _ => "IF" | .HAT _ => "HAT" | .GT _ => "GT" | .GOTO _ => "GOTO"
  | .GEQ _ => "GEQ" | .GENERIC _ => "GENERIC" | .FOR _ => "FOR" | .FLOAT16 _ => "FLOAT16"
  | .FLOAT _ => "FLOAT" | .EXTERN _ => "EXTERN" | .EQEQ _ => "EQEQ" | .EQ _ => "EQ"
  | .EOF _ => "EOF" | .ENUM _ => "ENUM" | .ELSE _ => "ELSE" | .ELLIPSIS _ => "ELLIPSIS"
  | .DOUBLE _ => "DOUBLE" | .DOT _ => "DOT" | .DO _ => "DO" | .DIV_ASSIGN _ => "DIV_ASSIGN"
  | .DEFAULT _ => "DEFAULT" | .DEC _ => "DEC" | .CONTINUE _ => "CONTINUE"
  | .CONSTANT (c, _) => s!"CONSTANT({constantToString c})" | .CONST _ => "CONST"
  | .COMMA _ => "COMMA" | .COLON _ => "COLON" | .CHAR _ => "CHAR" | .CASE _ => "CASE"
  | .BUILTIN_VA_ARG _ => "BUILTIN_VA_ARG" | .BUILTIN_OFFSETOF _ => "BUILTIN_OFFSETOF"
  | .BREAK _ => "BREAK" | .BARBAR _ => "BARBAR" | .BAR _ => "BAR" | .BANG _ => "BANG"
  | .AUTO _ => "AUTO" | .ATTRIBUTE _ => "ATTRIBUTE" | .ASM _ => "ASM"
  | .AND_ASSIGN _ => "AND_ASSIGN" | .ANDAND _ => "ANDAND" | .AND _ => "AND"
  | .ALIGNOF _ => "ALIGNOF" | .ALIGNAS _ => "ALIGNAS" | .ADD_ASSIGN _ => "ADD_ASSIGN"

/-- One pre-token as `NAME@line` (identifiers as `NAME(id)@line`). -/
def preTokenToString : PreToken → String
  | .name id l => s!"NAME({id})@{l.lineno}"
  | .tok (.EOF ()) => "EOF"
  | .tok t => s!"{tokenToString t}@{(PreToken.tok t).loc.lineno}"

/-- Debug printing of a token list, one token per line. -/
def tokensToString (ts : List PreToken) : String :=
  String.intercalate "\n" (ts.map preTokenToString)

/-! ## Tests

`#guard` evaluates with the compiled evaluator (no `#eval` output, fails
the build on a mismatch).  A few small cases are also checked by kernel
reduction (`by decide`). -/

section Tests

/-- Location on line `n` of the test file `"t"`. -/
private def L (n : Nat) : loc := { filename := "t", lineno := n }

/-- Shorthand for a token pre-token. -/
private def T (t : token) : PreToken := .tok t

/-- `tokenize` with the structured error (default `Config`, file `"t"`). -/
private def tk (text : String) : Except LexError (List PreToken) := (run {} "t" text).map (·.1)

/-- The warnings of a successful run. -/
private def warns (text : String) : Except LexError (List Warning) := (run {} "t" text).map (·.2)

private def locatedByteSpans (text : String) : Except LexError (List (Nat × Nat)) :=
  (runLocated {} "t" text).map fun result =>
    result.1.map fun located => (located.span.start.byteOffset, located.span.stop.byteOffset)

private def locatedTokens (text : String) : Except LexError (List PreToken × List Warning) :=
  (runLocated {} "t" text).map fun result => (result.1.map (·.token), result.2)

private def referenceLocatedLoop (bytes : List UInt8) :
    Nat → Bool → List Char → List LocatedPreToken → M (List LocatedPreToken)
  | 0, _, _, _ => internalError "referenceLocatedLoop: out of fuel"
  | fuel + 1, lineBegin, cs, acc => do
      let (token, rest, nextLineBegin, startChars, startFile, startLine) ←
        nextTokenLocated {} (cs.length + 1) lineBegin cs
      let stopState ← get
      let located :=
        { token
          span :=
            { start := sourcePositionAt bytes startFile startLine
                (bytes.length - utf8ByteLengthList startChars)
              stop := sourcePositionAt bytes stopState.filename stopState.lineno
                (bytes.length - utf8ByteLengthList rest) } }
      match token with
      | .tok (.EOF ()) => pure (located :: acc).reverse
      | _ => referenceLocatedLoop bytes fuel nextLineBegin rest (located :: acc)

private def matchesReferencePositions (text : String) : Bool :=
  let cs := text.toList
  match (referenceLocatedLoop text.toUTF8.toList (cs.length + 1) true cs []).run
      { filename := "t", lineno := 1 } with
  | .ok (tokens, state) => runLocated {} "t" text == .ok (tokens, state.warnings.reverse)
  | .error _ => false

#guard ["", " \n\t", "x++ >>= <: :> <% %>", "0x1p+2 .1E-2 0xe 12ULL",
    "__extension__ a$b /* α\n😀 */ y // é\nz", "#pragma once\n# 42 \"f\"\n\"é\"",
    "u8\"😀\" L'α' u\"\\u00e9\\U0001F600\\x41\\1234\" U\"x\"",
    "\"\\\\\\\"\\n\" '' '\\e'", "# unknown\n\n# 3 \"g\"\nx"].all matchesReferencePositions

#guard ppNumber "0e++2".toList == some ("0e+".toList, "+2".toList)
#guard ppNumber "0e-p+2!".toList == some ("0e-p+2".toList, "!".toList)
#guard ppNumber "0e.+2".toList == some ("0e.".toList, "+2".toList)
#guard takeUpTo 3 isHexDigit "abcdef!".toList == ("abc".toList, "def!".toList)
#guard let text := String.join (List.replicate 64 "x 0 'a' u8\"é\" /* α */\n")
  locatedTokens text == run {} "t" text &&
    (run {} "t" text).map (fun result => result.1.length) == .ok 257 &&
    (locatedByteSpans text).map List.getLast? == .ok (some (text.utf8ByteSize, text.utf8ByteSize))
#guard match (charLiteral {} [] 0 "'".toList).run { filename := "t", lineno := 1 } with
  | .error failure => failure.error.msg == "internal lexer error: charLiteral: out of fuel"
  | _ => false
#guard match (stringLiteral {} .EncNone [] 1 "a\"".toList).run { filename := "t", lineno := 1 } with
  | .error failure => failure.error.msg == "internal lexer error: stringLiteral: out of fuel"
  | _ => false
#guard match (nextToken {} 1 false "'abcd'".toList).run { filename := "t", lineno := 1 } with
  | .ok ((.tok (.CONSTANT (.CONST_CHAR .EncNone [97, 98, 99, 100], _)), [], false), _) => true
  | _ => false
#guard match (nextTokenLocated {} 1 true " \n\"abcd\"".toList).run
    { filename := "t", lineno := 1 } with
  | .ok ((.tok (.STRING_LITERAL ((.EncNone, [97, 98, 99, 100]), _)), [], false, _, _, 2), _) => true
  | _ => false
#guard match (tokenizeLoop {} 1 true "'abcd'".toList []).run { filename := "t", lineno := 1 } with
  | .error failure => failure.error.msg == "internal lexer error: tokenizeLoop: out of fuel"
  | _ => false
#guard match (tokenizeLocatedLoop {} "'abcd'".toUTF8.toList 6 1 true "'abcd'".toList []).run
    { filename := "t", lineno := 1 } with
  | .error failure => failure.error.msg == "internal lexer error: tokenizeLocatedLoop: out of fuel"
  | _ => false

-- OCaml `%C` / `Char.escaped` compatibility.  Double quote is printable in a
-- single-quoted character rendering; single quote and backslash are escaped.
#guard ocamlCharLiteral (Char.ofNat 0) = "'\\000'"
#guard ocamlCharLiteral (Char.ofNat 1) = "'\\001'"
#guard ocamlCharLiteral (Char.ofNat 8) = "'\\b'"
#guard ocamlCharLiteral (Char.ofNat 9) = "'\\t'"
#guard ocamlCharLiteral (Char.ofNat 10) = "'\\n'"
#guard ocamlCharLiteral (Char.ofNat 13) = "'\\r'"
#guard ocamlCharLiteral '"' = "'\"'"
#guard ocamlCharLiteral '\'' = "'\\''"
#guard ocamlCharLiteral '\\' = "'\\\\'"
#guard ocamlCharLiteral (Char.ofNat 127) = "'\\127'"
#guard ocamlCharLiteral 'é' = "'\\195'"
#guard ocamlCharLiteral '😀' = "'\\240'"

-- Declarations, keywords, punctuators, identifiers.
#guard tokenize "t" "int x = 1;" =
  .ok [T (.INT (L 1)), .name "x" (L 1), T (.EQ (L 1)),
       T (.CONSTANT (.CONST_INT "1", L 1)), T (.SEMICOLON (L 1)), T (.EOF ())]

-- Longest-match punctuators and digraphs.
#guard tokenize "t" "a<<=b>>=c...d<%%><::>e->f--g" =
  .ok [.name "a" (L 1), T (.LEFT_ASSIGN (L 1)), .name "b" (L 1), T (.RIGHT_ASSIGN (L 1)),
       .name "c" (L 1), T (.ELLIPSIS (L 1)), .name "d" (L 1),
       T (.LBRACE (L 1)), T (.RBRACE (L 1)), T (.LBRACK (L 1)), T (.RBRACK (L 1)),
       .name "e" (L 1), T (.PTR (L 1)), .name "f" (L 1), T (.DEC (L 1)), .name "g" (L 1),
       T (.EOF ())]

-- `..` is two dots; `.5` is a float.
#guard tokenize "t" "x..y .5" =
  .ok [.name "x" (L 1), T (.DOT (L 1)), T (.DOT (L 1)), .name "y" (L 1),
       T (.CONSTANT (.CONST_FLOAT { isHex_FI := false, integer_FI := none, fraction_FI := some "5",
                                    exponent_FI := none, suffix_FI := none }, L 1)),
       T (.EOF ())]

-- GCC keywords, ignored `__extension__`, `$` in identifiers.
#guard tokenize "t" "__extension__ __inline__ __attribute__ _Bool __builtin_va_arg __asm__ asm a$b" =
  .ok [T (.INLINE (L 1)), T (.ATTRIBUTE (L 1)), T (.UNDERSCORE_BOOL (L 1)),
       T (.BUILTIN_VA_ARG (L 1)), T (.ASM (L 1)), T (.ASM (L 1)), .name "a$b" (L 1), T (.EOF ())]

-- Integer constants keep their text, including suffixes; octal/hex bodies.
#guard tokenize "t" "0 07 0x1F 42u 42ULL 42lu 0XaBcL" =
  .ok [T (.CONSTANT (.CONST_INT "0", L 1)), T (.CONSTANT (.CONST_INT "07", L 1)),
       T (.CONSTANT (.CONST_INT "0x1F", L 1)), T (.CONSTANT (.CONST_INT "42u", L 1)),
       T (.CONSTANT (.CONST_INT "42ULL", L 1)), T (.CONSTANT (.CONST_INT "42lu", L 1)),
       T (.CONSTANT (.CONST_INT "0XaBcL", L 1)), T (.EOF ())]

-- Floating constants: decimal forms and a hexadecimal one.
#guard tokenize "t" "1.5e+3f 1. 1e3 0x1.8p1L" =
  .ok [T (.CONSTANT (.CONST_FLOAT { isHex_FI := false, integer_FI := some "1", fraction_FI := some "5",
                                    exponent_FI := some "+3", suffix_FI := some "f" }, L 1)),
       T (.CONSTANT (.CONST_FLOAT { isHex_FI := false, integer_FI := some "1", fraction_FI := none,
                                    exponent_FI := none, suffix_FI := none }, L 1)),
       T (.CONSTANT (.CONST_FLOAT { isHex_FI := false, integer_FI := some "1", fraction_FI := none,
                                    exponent_FI := some "3", suffix_FI := none }, L 1)),
       T (.CONSTANT (.CONST_FLOAT { isHex_FI := true, integer_FI := some "1", fraction_FI := some "8",
                                    exponent_FI := some "1", suffix_FI := some "L" }, L 1)),
       T (.EOF ())]

-- Invalid numerical constants (pp-numbers that are not constants) are errors.
#guard tk "08" = .error { loc := L 1, msg := "invalid numerical constant '08' These characters form a preprocessor number, but not a constant" }
#guard (tk "1..2").isOk = false
#guard (tk "42lL").isOk = false

-- Char literals: no encoding (code points), escapes, prefixes.
#guard tokenize "t" "'a' '\\n' '\\x41' '\\101' L'é' u'\\u00e9' '\\''" =
  .ok [T (.CONSTANT (.CONST_CHAR .EncNone [97], L 1)),
       T (.CONSTANT (.CONST_CHAR .EncNone [10], L 1)),
       T (.CONSTANT (.CONST_CHAR .EncNone [0x41], L 1)),
       T (.CONSTANT (.CONST_CHAR .EncNone [65], L 1)),
       T (.CONSTANT (.CONST_CHAR .EncWide [0xE9], L 1)),
       T (.CONSTANT (.CONST_CHAR .EncU16 [0xE9], L 1)),
       T (.CONSTANT (.CONST_CHAR .EncNone [39], L 1)),
       T (.EOF ())]

-- String literals: UTF-8 encoding of plain strings, UTF-16 for `u`, raw
-- for `U` and (4-byte wchar_t) `L`; escapes are never re-encoded.
#guard tokenize "t" "\"aé\" u\"é\\u20AC\" U\"\\U0001F600\" L\"é\" u8\"€\" \"\\xff\"" =
  .ok [T (.STRING_LITERAL ((.EncNone, [97, 0xC3, 0xA9]), L 1)),
       T (.STRING_LITERAL ((.EncU16, [0xE9, 0x20AC]), L 1)),
       T (.STRING_LITERAL ((.EncU32, [0x1F600]), L 1)),
       T (.STRING_LITERAL ((.EncWide, [0xE9]), L 1)),
       T (.STRING_LITERAL ((.EncUTF8, [0xE2, 0x82, 0xAC]), L 1)),
       T (.STRING_LITERAL ((.EncNone, [0xFF]), L 1)),
       T (.EOF ())]

-- Astral characters: 4-byte UTF-8 and UTF-16 surrogate pairs.
#guard tokenize "t" "\"😀\" u\"😀\"" =
  .ok [T (.STRING_LITERAL ((.EncNone, [0xF0, 0x9F, 0x98, 0x80]), L 1)),
       T (.STRING_LITERAL ((.EncU16, [0xD83D, 0xDE00]), L 1)),
       T (.EOF ())]

-- Windows-style 2-byte wchar_t.
#guard (run { wcharSize := 2 } "t" "L\"😀\"").map (·.1) =
  .ok [T (.STRING_LITERAL ((.EncWide, [0xD83D, 0xDE00]), L 1)), T (.EOF ())]

-- Unterminated literals and bad escapes.
#guard tk "\"abc\n\"" = .error { loc := L 1, msg := "missing terminating '\"' character" }
#guard tk "'a" = .error { loc := L 1, msg := "missing terminating \"'\" character" }
#guard tk "\"\\q\"" = .error { loc := L 1, msg := "incorrect escape sequence '\\q'" }
#guard tk "\"\\u12\"" = .error { loc := L 1, msg := "incomplete universal character name" }
#guard tk "\"\\u0041\"" = .error { loc := L 1, msg := "Wrong universal character name U+41" }

-- Comments, newlines and line numbers.
#guard tokenize "t" "a /* multi\nline */ b // rest\nc" =
  .ok [.name "a" (L 1), .name "b" (L 2), .name "c" (L 3), T (.EOF ())]
#guard tk "/* open" = .error { loc := L 1, msg := "unterminated comment" }

-- Line markers change file and line; `#pragma` becomes a token whose
-- text keeps trailing but not leading whitespace; other `#` lines are
-- skipped with a warning.
#guard tokenize "t" "# 10 \"foo.c\"\nx\n#pragma   pack(1)  \ny\n# unknown\nz\n" =
  .ok [.name "x" { filename := "foo.c", lineno := 10 },
       T (.PRAGMA ("pack(1)  ", { filename := "foo.c", lineno := 11 })),
       .name "y" { filename := "foo.c", lineno := 12 },
       .name "z" { filename := "foo.c", lineno := 14 }, T (.EOF ())]
#guard warns "# unknown\nz\n" =
  .ok [{ loc := L 1, kind := "Unnamed", msg := "unrecognized '#' line" }]

-- `#` is only special at the beginning of a line.
#guard tk "x # 1 \"f\"\n" = .error { loc := L 1, msg := "invalid symbol '#'" }
#guard tk "# 1 \"f\"" = .error { loc := L 1, msg := "unexpected end of file" }

-- Invalid symbols use byte-oriented OCaml `%C` escaping, never raw controls.
#guard tk (String.singleton (Char.ofNat 0)) =
  .error { loc := L 1, msg := "invalid symbol '\\000'" }
#guard tk (String.singleton (Char.ofNat 1)) =
  .error { loc := L 1, msg := "invalid symbol '\\001'" }
#guard tk "\\" = .error { loc := L 1, msg := "invalid symbol '\\\\'" }
#guard tk "é" = .error { loc := L 1, msg := "invalid symbol '\\195'" }

-- Reserved keywords and a lone `$`.
#guard tk "_Complex" = .error { loc := L 1, msg := "illegal use of reserved keyword `_Complex'" }
#guard tk "$" = .error { loc := L 1, msg := "not supported: identifier consisting of a single '$' sign" }

-- Adjacent string literals are left separate by `tokenize` ...
#guard tokenize "t" "\"a\" \"b\"" =
  .ok [T (.STRING_LITERAL ((.EncNone, [97]), L 1)), T (.STRING_LITERAL ((.EncNone, [98]), L 1)),
       T (.EOF ())]

-- ... and merged by `concatStringLiterals` (as `ccomp` does: `"a" "\u00e9" L"b"`
-- becomes `L"a\xc3\xa9b"`); an empty tail does not force its encoding;
-- mixed non-`EncNone` encodings are an error at the first literal.
#guard concatStringLiterals
  [.STRING_LITERAL ((.EncNone, [97]), L 1), .STRING_LITERAL ((.EncNone, [0xC3, 0xA9]), L 1),
   .STRING_LITERAL ((.EncWide, [98]), L 2), .SEMICOLON (L 2),
   .STRING_LITERAL ((.EncNone, [99]), L 3), .STRING_LITERAL ((.EncU16, []), L 3), .EOF ()] =
  (.ok [.STRING_LITERAL ((.EncWide, [97, 0xC3, 0xA9, 98]), L 1), .SEMICOLON (L 2),
        .STRING_LITERAL ((.EncNone, [99]), L 3), .EOF ()] : Except LexError (List token))
#guard (concatStringLiterals
  [.STRING_LITERAL ((.EncU16, [97]), L 1), .STRING_LITERAL ((.EncU32, [98]), L 2), .EOF ()]).isOk = false

-- The rendered error of `tokenize`.
#guard tokenize "t" "08" =
  .error "t:1: error: invalid numerical constant '08' These characters form a preprocessor number, but not a constant"
#guard tokenize "f.c" "# 5 \"g.h\"\n\"abc" =
  .error "g.h:5:5: error: missing terminating '\"' character"

-- Same length, earlier rule wins: `0x1e5` is an integer, `0e5` a float;
-- `0x1p1` is only a hexadecimal float.
#guard tk "0x1e5 0e5 0x1p1 0x.8p-2" =
  .ok [T (.CONSTANT (.CONST_INT "0x1e5", L 1)),
       T (.CONSTANT (.CONST_FLOAT { isHex_FI := false, integer_FI := some "0", fraction_FI := none,
                                    exponent_FI := some "5", suffix_FI := none }, L 1)),
       T (.CONSTANT (.CONST_FLOAT { isHex_FI := true, integer_FI := some "1", fraction_FI := none,
                                    exponent_FI := some "1", suffix_FI := none }, L 1)),
       T (.CONSTANT (.CONST_FLOAT { isHex_FI := true, integer_FI := none, fraction_FI := some "8",
                                    exponent_FI := some "-2", suffix_FI := none }, L 1)),
       T (.EOF ())]

-- Prefix vs identifier: `u8` is not a char-literal prefix, `L` alone is an
-- identifier; `''` is an empty char literal; `\e` is the GCC escape.
#guard tk "u8'a' L Lx '' '\\e'" =
  .ok [.name "u8" (L 1), T (.CONSTANT (.CONST_CHAR .EncNone [97], L 1)),
       .name "L" (L 1), .name "Lx" (L 1),
       T (.CONSTANT (.CONST_CHAR .EncNone [], L 1)),
       T (.CONSTANT (.CONST_CHAR .EncNone [27], L 1)), T (.EOF ())]

-- Escapes inside strings: `\x` values are raw (never re-encoded), octal
-- escapes take at most three digits, `\u` exactly four hex digits.
#guard tk "\"\\x4142\\1234\\u00e9F\"" =
  .ok [T (.STRING_LITERAL ((.EncNone, [0x4142, 0o123, 52, 0xC3, 0xA9, 70]), L 1)), T (.EOF ())]

-- `#pragma` on the first line, the token after it is at a line beginning
-- (so a following `#` line is recognized); the `$` warning.
#guard tk "#pragma once\n# 3 \"h\"\ny" =
  .ok [T (.PRAGMA ("once", L 1)), .name "y" { filename := "h", lineno := 3 }, T (.EOF ())]
#guard warns "a$b" = .ok [{ loc := L 1, kind := "Dollar_in_identifier", msg := "'$' in identifier" }]

-- Located scanning is opt-in: non-ASCII source columns and token ends are
-- UTF-8 byte based, while the legacy `run` path above remains unchanged.
#guard locatedByteSpans "\"é\" x" = .ok [(0, 4), (5, 6), (6, 6)]
#guard match runLocated {} "t" "# 10 \"f\"\n\"é\"" with
  | .ok (first :: _, _) =>
      first.span.start ==
        { filename := "f", line := 10, beginningOfLine := 9, byteOffset := 9 } &&
      first.span.stop ==
        { filename := "f", line := 10, beginningOfLine := 9, byteOffset := 13 } &&
      first.span.start.column == 1 && first.span.stop.column == 5
  | _ => false
#guard locatedTokens "a /* x\n */\n#pragma once\n\"é\"" =
  run {} "t" "a /* x\n */\n#pragma once\n\"é\""

-- Located failures retain CompCert's logical filename/line while columns and
-- half-open spans use physical UTF-8 byte offsets.  An invalid escape covers
-- only the two-byte escape, not its surrounding literal.
#guard match runLocated {} "t" "# 7 \"mapped.c\"\n\"é\\q\"" with
  | .error failure =>
      failure.loc == { filename := "mapped.c", lineno := 7 } &&
      failure.position == some
        { filename := "mapped.c", line := 7, beginningOfLine := 15, byteOffset := 20 } &&
      failure.span == some
        { start := { filename := "mapped.c", line := 7, beginningOfLine := 15, byteOffset := 18 }
          stop := { filename := "mapped.c", line := 7, beginningOfLine := 15, byteOffset := 20 } }
  | _ => false

-- ocamllex's incomplete-UCN rule consumes exactly `\u`; following hex digits
-- remain outside that malformed escape.  The diagnostic span mirrors it.
#guard match runLocated {} "t" "\"\\u12\"" with
  | .error failure =>
      failure.position.map (·.column) == some 4 &&
      failure.span.map (fun span =>
        (span.start.byteOffset, span.stop.byteOffset)) == some (1, 3)
  | _ => false

-- Missing literal terminators and unterminated comments cover the whole
-- malformed construct.  A comment may end on a later remapped logical line.
#guard match runLocated {} "t" "\"éx" with
  | .error failure =>
      failure.position.map (·.column) == some 5 &&
      failure.span.map (fun span =>
        (span.start.byteOffset, span.stop.byteOffset)) == some (0, 4)
  | _ => false
#guard match runLocated {} "t" "# 20 \"m.c\"\n/* α\nx" with
  | .error failure =>
      failure.loc == { filename := "m.c", lineno := 21 } &&
      failure.position == some
        { filename := "m.c", line := 21, beginningOfLine := 17, byteOffset := 18 } &&
      failure.span == some
        { start := { filename := "m.c", line := 20, beginningOfLine := 11, byteOffset := 11 }
          stop := { filename := "m.c", line := 21, beginningOfLine := 17, byteOffset := 18 } }
  | _ => false

-- The public string API keeps the successful fast path and replays only a
-- failure to render the precise located point used by the driver CLI.
#guard tokenize "input.i"
    "# 73 \"mapped.c\"\nchar *ok = \"é\"; char *bad = \"x\\q\";" =
  .error "mapped.c:73:34: error: incorrect escape sequence '\\q'"
#guard tokenize "input.i" "# 80 \"literal.c\"\nchar *s = \"é" =
  .error "literal.c:80:14: error: missing terminating '\"' character"
#guard tokenize "input.i" "# 90 \"comment.c\"\nint x; /* α\nstill open" =
  .error "comment.c:91:11: error: unterminated comment"

-- Diab configuration: `__extension__` is not ignored (it is an identifier).
#guard (run { ignoreExtension := false } "t" "__extension__").map (·.1) =
  .ok [.name "__extension__" (L 1), T (.EOF ())]

-- Raw UTF-8 bytes use the same lexer after strict decoding.
#guard (runBytes {} "t" ([0x22, 0xC3, 0xA9, 0x22] : List UInt8).toByteArray).isOk = true
#guard match runBytesLocated {} "t"
    ([0x22, 0xC3, 0xA9, 0x22] : List UInt8).toByteArray with
  | .ok (first :: _, _) =>
      first.span.start.byteOffset == 0 && first.span.stop.byteOffset == 4
  | _ => false
#guard tokenizeBytes "t" ([0x69, 0x6E, 0x74, 0x20, 0x78, 0x3B] : List UInt8).toByteArray =
  tokenize "t" "int x;"
#guard tokenizeBytes "t" "\"é\\q\"".toUTF8 =
  .error "t:1:6: error: incorrect escape sequence '\\q'"
#guard runBytes {} "t" ([0xE2, 0x28, 0xA1] : List UInt8).toByteArray =
  .error { loc := L 1, msg := "malformed UTF-8 continuation byte at byte offset 1" }
#guard runBytes {} "t" ([0xC0, 0x80] : List UInt8).toByteArray =
  .error { loc := L 1, msg := "overlong UTF-8 encoding at byte offset 0" }
#guard runBytes {} "t" ([0xED, 0xA0, 0x80] : List UInt8).toByteArray =
  .error { loc := L 1, msg := "UTF-8 encoding of a surrogate at byte offset 0" }
#guard runBytes {} "t" ([0xF4, 0x90, 0x80, 0x80] : List UInt8).toByteArray =
  .error { loc := L 1, msg := "UTF-8 code point out of range at byte offset 0" }
#guard runBytes {} "t" ([0x0A, 0xE2, 0x82] : List UInt8).toByteArray =
  .error { loc := L 2, msg := "truncated UTF-8 sequence at byte offset 3" }

-- Kernel-checked examples.
example : tk "int x;" =
    .ok [T (.INT (L 1)), .name "x" (L 1), T (.SEMICOLON (L 1)), T (.EOF ())] := by decide
example : tk "x += 'a';" =
    .ok [.name "x" (L 1), T (.ADD_ASSIGN (L 1)), T (.CONSTANT (.CONST_CHAR .EncNone [97], L 1)),
         T (.SEMICOLON (L 1)), T (.EOF ())] := by decide

end Tests

end LCC.Cparser.Lexer
