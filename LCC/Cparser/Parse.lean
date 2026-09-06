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
import LCC.MenhirLib.Interpreter

namespace LCC.Cparser.Parse

open LCC.Cparser
open LCC.Cparser.Parser
open LCC.MenhirLib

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

/-! ## Lexer/pre-parser to verified-parser bridge -/

/-- `Lexer.tokens_stream`: lex, classify typedef names, and merge adjacent
    string literals before feeding the verified parser. -/
def tokens_stream (filename text : String) : Except String (List token) := do
  let preTokens ← Lexer.tokenize filename text
  let classified ← Preparser.classify preTokens
  match Lexer.concatStringLiterals classified with
  | .ok tokens => pure tokens
  | .error error => .error (toString error)

private def eofToken : token := .EOF ()

private def nthOrEof : List token → Nat → token
  | [], _ => eofToken
  | token :: _, 0 => token
  | _ :: rest, n + 1 => nthOrEof rest n

/-- Turn the finite token list into the stream-shaped buffer expected by the
    kernel-checked Menhir interpreter.  EOF is repeated beyond the list, as
    in CompCert's coinductive `buffer_end`. -/
private def bufferOfList (tokens : List token) : Interpreter.Buffer grammar :=
  { buf := fun n => nthOrEof tokens n }

/-- Parse a preprocessed C string through the verified LR(1) parser. -/
def parse_string (filename text : String) : Except String (List definition) := do
  let tokens ← tokens_stream filename text
  match Parser.translation_unit_file 50 (bufferOfList tokens) with
  | .Parsed_pr ast _ => pure ast
  | .Fail_pr_full _ _ =>
      .error s!"{filename}: internal error while parsing"
  | .Timeout_pr =>
      .error s!"{filename}: parser timed out"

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

end LCC.Cparser.Parse
