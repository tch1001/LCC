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

private def scanDoubleFuel (fuel : Nat) (chars : List Char) (buffer : List Char) :
    String × List Char :=
  match fuel with
  | 0 => (String.ofList buffer.reverse, chars)
  | fuel + 1 =>
      match chars with
      | [] => (String.ofList buffer.reverse, [])
      | '"' :: rest => (String.ofList buffer.reverse, rest)
      | '\\' :: 't' :: rest => scanDoubleFuel fuel rest ('\t' :: buffer)
      | '\\' :: 'n' :: rest => scanDoubleFuel fuel rest ('\n' :: buffer)
      | '\\' :: 'r' :: rest => scanDoubleFuel fuel rest ('\r' :: buffer)
      | '\\' :: '\\' :: rest => scanDoubleFuel fuel rest ('\\' :: buffer)
      | '\\' :: '"' :: rest => scanDoubleFuel fuel rest ('"' :: buffer)
      | '\\' :: c :: rest => scanDoubleFuel fuel (c :: rest) ('\\' :: buffer)
      | c :: rest => scanDoubleFuel fuel rest (c :: buffer)

private def scanSingle (chars : List Char) (buffer : List Char) :
    String × List Char :=
  match chars with
  | [] => (String.ofList buffer.reverse, [])
  | '\'' :: rest => (String.ofList buffer.reverse, rest)
  | c :: rest => scanSingle rest (c :: buffer)

private def scanIdentifier (chars : List Char) (buffer : List Char) :
    String × List Char :=
  match chars with
  | c :: rest =>
      if isIdentCont c then scanIdentifier rest (c :: buffer)
      else (String.ofList buffer.reverse, chars)
  | [] => (String.ofList buffer.reverse, [])

private def scan : Nat → List Char → List String → List String
  | 0, _, tokens => tokens.reverse
  | fuel + 1, chars, tokens =>
      match chars with
      | [] => tokens.reverse
      | c :: rest =>
          if isWhitespace c then
            scan fuel rest tokens
          else if c == '"' then
            let (token, remaining) := scanDoubleFuel (rest.length + 1) rest []
            scan fuel remaining (token :: tokens)
          else if c == '\'' then
            let (token, remaining) := scanSingle rest []
            scan fuel remaining (token :: tokens)
          else if isIdentStart c then
            let (token, remaining) := scanIdentifier rest [c]
            scan fuel remaining (token :: tokens)
          else
            scan fuel rest (String.singleton c :: tokens)

/-- Decompose a configuration string into CompCert-compatible tokens. -/
def string (text : String) : List String :=
  scan (text.toList.length + 1) text.toList []

end LCC.Tokenize
