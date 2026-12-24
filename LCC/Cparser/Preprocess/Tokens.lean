/-
  C preprocessing token boundaries (phase 3), before macro replacement.
  Keep white space visible for function-like definitions. Keep a single
  space for each comment, including comments containing newlines.
-/
import LCC.Cparser.Preprocess.Physical

namespace LCC.Cparser.Preprocess

abbrev Chars := List Char
abbrev Tokens := List String

def idStart (c : Char) : Bool := c.isAlpha || c == '_'
def idChar (c : Char) : Bool := idStart c || c.isDigit

def identifier (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs => idStart c && cs.all idChar

/-- DFA states for the unbounded parts of preprocessing tokens.
    The number state records when an exponent sign is allowed. -/
inductive Body where
  | ident
  | number (sign : Bool)
  | quoted (delim : Char) (escaped : Bool)
  | blockComment (star : Bool)
  | lineComment
  | complete
  deriving DecidableEq, Repr

def Body.shift : Body → Char → Option Body
  | .ident, c => if idChar c then some .ident else none
  | .number sign, c =>
      if idChar c || c == '.' || (sign && (c == '+' || c == '-')) then
        some (.number (['e', 'E', 'p', 'P'].contains c))
      else none
  | .quoted d esc, c =>
      if c == '\n' then none
      else if esc then some (.quoted d false)
      else if c == d then some .complete
      else some (.quoted d (c == '\\'))
  | .blockComment star, c =>
      if star && c == '/' then some .complete else some (.blockComment (c == '*'))
  | .lineComment, c => if c == '\n' then none else some .lineComment
  | .complete, _ => none

def Body.accept : Body → Bool
  | .quoted .. | .blockComment _ => false
  | _ => true

/-- Tail-recursive longest scan, accumulating the spelling in reverse. -/
def consume (s : Body) (acc : Chars) : Chars → Option (Chars × Chars)
  | [] => if s.accept then some (acc.reverse, []) else none
  | c :: cs =>
    match s.shift c with
    | some next => consume next (c :: acc) cs
    | none => if s.accept then some (acc.reverse, c :: cs) else none

def punctuation : Tokens :=
  ["%:%:", "...", "<<=", ">>=", "->", "++", "--", "<<", ">>", "<=", ">=", "==",
   "!=", "&&", "||", "*=", "/=", "%=", "+=", "-=", "&=", "^=", "|=", "##", "<:",
   ":>", "<%", "%>", "%:", "[", "]", "(", ")", "{", "}", ".", "&", "*", "+", "-",
   "~", "!", "/", "%", "<", ">", "^", "|", "?", ":", ";", "=", ",", "#"]

/-- First match in descending order of spelling length. -/
def punct (cs : Chars) : Tokens → Option (String × Chars)
  | [] => none
  | p :: ps =>
      if p.toList.isPrefixOf cs then some (p, cs.drop p.toList.length)
      else punct cs ps

/-- C11 string and character prefixes. -/
def literalStart : Chars → Option (Chars × Char × Chars)
  | 'u' :: '8' :: '"' :: cs => some (['u', '8', '"'], '"', cs)
  | c :: d :: cs =>
    if (c == 'L' || c == 'u' || c == 'U') && (d == '"' || d == '\'') then
      some ([c, d], d, cs)
    else if c == '"' || c == '\'' then some ([c], c, d :: cs)
    else none
  | [c] => if c == '"' || c == '\'' then some ([c], c, []) else none
  | [] => none

def numberStart (c : Char) (cs : Chars) : Bool :=
  c.isDigit || (c == '.' && cs.head?.any Char.isDigit)

/-- Initial classification, with comment openers taking priority over
    punctuation, and encoding prefixes taking priority over identifiers. -/
inductive Opening where
  | space
  | newline
  | comment (s : Body) (rest : Chars)
  | token (s : Body) (start rest : Chars)
  | punct
  deriving Repr

def opening (c : Char) (cs : Chars) : Opening :=
  if c == '\n' then .newline
  else if c.toNat ≤ 32 then .space
  else if c == '/' && cs.head? == some '/' then .comment .lineComment cs.tail
  else if c == '/' && cs.head? == some '*' then .comment (.blockComment false) cs.tail
  else match literalStart (c :: cs) with
  | some (start, d, rest) => .token (.quoted d false) start rest
  | none =>
    if idStart c then .token .ident [c] cs
    else if numberStart c cs then .token (.number false) [c] cs
    else .punct

def ascii (c : Char) : Bool := c.toNat < 128

def scanOne (c : Char) (cs : Chars) : Option (String × Chars) :=
  match opening c cs with
  | .space => some (" ", cs)
  | .newline => some ("\n", cs)
  | .comment s rest => (consume s [] rest).map fun p => (" ", p.2)
  | .token s start rest =>
      (consume s start.reverse rest).bind fun p =>
        if p.1.all ascii then some (String.ofList p.1, p.2) else none
  | .punct => punct (c :: cs) punctuation

def scan : Nat → Chars → Tokens → Option Tokens
  | _, [], acc => some acc.reverse
  | 0, _ :: _, _ => none
  | fuel + 1, c :: cs, acc =>
    match scanOne c cs with
    | none => none
    | some (tok, tail) => scan fuel tail (tok :: acc)

/-- The number of characters that `scanOne` takes. -/
def width (c : Char) (cs : Chars) : Nat :=
  match opening c cs with
  | .space | .newline => 1
  | .comment s rest => (consume s [] rest).elim 0 (·.1.length + 2)
  | .token s start rest => (consume s start.reverse rest).elim 0 (·.1.length)
  | .punct => (punct (c :: cs) punctuation).elim 0 (·.1.toList.length)

/-- The same tokens, each with the number of the line in which it starts.
    `ns` has the lines of the characters. -/
def scanAt : Nat → Chars → List Nat → List (String × Nat) → Option (List (String × Nat))
  | _, [], _, acc => some acc.reverse
  | 0, _ :: _, _, _ => none
  | fuel + 1, c :: cs, ns, acc =>
    match scanOne c cs with
    | none => none
    | some (tok, tail) => scanAt fuel tail (ns.drop (width c cs)) ((tok, ns.headD 0) :: acc)

/-- Fail on unrecognized characters or unterminated literals/comments. -/
def tokens (source : String) : Option Tokens := do
  let cs ← physical source
  scan cs.length cs []

/-- The tokens of a source and their lines. -/
def numbered (source : String) : Option (List (String × Nat)) := do
  let cs ← physical source
  scanAt cs.length cs (numbers 1 (normalize source.toList)) []

end LCC.Cparser.Preprocess
