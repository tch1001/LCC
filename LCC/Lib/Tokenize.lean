/-
  LCC — Lean C Compiler
  Port of CompCert `lib/Tokenize.ml` (the small configuration-string lexer).

  The generated OCaml lexer is represented as a total, pure scanner.  As in
  the source lexer, unterminated quoted strings are tolerated and become a
  token at end of input.
-/

namespace LCC.Tokenize

private def isAsciiLetter (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z')

private def isAsciiDigit (c : Char) : Bool :=
  '0' ≤ c && c ≤ '9'

private def isIdentStart (c : Char) : Bool :=
  isAsciiLetter c || isAsciiDigit c || c == '$' || c == '_'

private def isIdentCont (c : Char) : Bool :=
  isIdentStart c || c == '-' || c == '.'

private def isWhitespace (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\n' || c == '\r'

private partial def scanDouble (chars : List Char) (buffer : List Char) :
    String × List Char :=
  match chars with
  | [] => (String.ofList buffer.reverse, [])
  | '"' :: rest => (String.ofList buffer.reverse, rest)
  | '\\' :: 't' :: rest => scanDouble rest ('\t' :: buffer)
  | '\\' :: 'n' :: rest => scanDouble rest ('\n' :: buffer)
  | '\\' :: 'r' :: rest => scanDouble rest ('\r' :: buffer)
  | '\\' :: '\\' :: rest => scanDouble rest ('\\' :: buffer)
  | '\\' :: '"' :: rest => scanDouble rest ('"' :: buffer)
  | '\\' :: c :: rest => scanDouble (c :: rest) ('\\' :: buffer)
  | c :: rest => scanDouble rest (c :: buffer)

private partial def scanSingle (chars : List Char) (buffer : List Char) :
    String × List Char :=
  match chars with
  | [] => (String.ofList buffer.reverse, [])
  | '\'' :: rest => (String.ofList buffer.reverse, rest)
  | c :: rest => scanSingle rest (c :: buffer)

private partial def scanIdentifier (chars : List Char) (buffer : List Char) :
    String × List Char :=
  match chars with
  | c :: rest =>
      if isIdentCont c then scanIdentifier rest (c :: buffer)
      else (String.ofList buffer.reverse, chars)
  | [] => (String.ofList buffer.reverse, [])

private partial def scan (chars : List Char) (tokens : List String) : List String :=
  match chars with
  | [] => tokens.reverse
  | c :: rest =>
      if isWhitespace c then
        scan rest tokens
      else if c == '"' then
        let (token, remaining) := scanDouble rest []
        scan remaining (token :: tokens)
      else if c == '\'' then
        let (token, remaining) := scanSingle rest []
        scan remaining (token :: tokens)
      else if isIdentStart c then
        let (token, remaining) := scanIdentifier rest [c]
        scan remaining (token :: tokens)
      else
        scan rest (String.singleton c :: tokens)

/-- Decompose a configuration string into CompCert-compatible tokens. -/
def string (text : String) : List String :=
  scan text.toList []

end LCC.Tokenize
