/-
  C99/C11 translation phases 1 and 2 for decoded source files. A CR is
  permitted only as part of CRLF. Trigraph replacement precedes splicing.
-/
import Std

namespace LCC.Cparser.Preprocess

/-- The punctuation table in C99 5.2.1.1. -/
def trigraph : Char → Option Char
  | '=' => some '#'
  | '/' => some '\\'
  | '\'' => some '^'
  | '(' => some '['
  | ')' => some ']'
  | '!' => some '|'
  | '<' => some '{'
  | '>' => some '}'
  | '-' => some '~'
  | _ => none

/-- Permit non-ASCII text above the control range through phase 2. Phase 3
    rejects it outside comments. VT and FF count as white space. -/
def admitted (c : Char) : Bool :=
  (9 ≤ c.toNat && c.toNat ≤ 13) || (32 ≤ c.toNat && c.toNat ≤ 126) || 160 ≤ c.toNat

def normalize : List Char → List Char
  | [] => []
  | '\r' :: '\n' :: cs => '\n' :: normalize cs
  | '?' :: '?' :: c :: cs =>
      match trigraph c with
      | some r => r :: normalize cs
      | none => '?' :: normalize ('?' :: c :: cs)
  | c :: cs => c :: normalize cs

def splice : List Char → List Char
  | [] => []
  | '\\' :: '\n' :: cs => splice cs
  | c :: cs => c :: splice cs

/-- Empty files are valid. A nonempty file must end in a newline which
    cannot be removed by phase 2. -/
def endsLine (cs : List Char) : Bool :=
  match cs.reverse with
  | [] | ['\n'] => true
  | '\n' :: c :: _ => c != '\\'
  | _ => false

def physical (source : String) : Option (List Char) :=
  let cs := normalize source.toList
  if source.toList.all admitted && !cs.contains '\r' && endsLine cs then
    some (splice cs)
  else none

end LCC.Cparser.Preprocess
