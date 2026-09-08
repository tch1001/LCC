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

/-- Parse an already-tokenized preprocessed source with explicit parser fuel.
    Keeping this boundary public lets callers with a known parse-tree bound
    select the same kernel-checked fuel parameter used by Menhir. -/
def parse_tokens (filename : String) (tokens : List token) (logFuel : Nat) :
    Except String (List definition) :=
  match Parser.translation_unit_file logFuel (bufferOfList tokens) with
  | .Parsed_pr ast _ => pure ast
  | .Fail_pr_full _ _ =>
      .error s!"{filename}: internal error while parsing"
  | .Timeout_pr =>
      .error s!"{filename}: parser timed out"

/-- Parse a preprocessed C string with an explicitly selected log fuel. -/
def parse_string_with_fuel (logFuel : Nat) (filename text : String) :
    Except String (List definition) := do
  let tokens ← tokens_stream filename text
  parse_tokens filename tokens logFuel

/-- Parse a preprocessed C string through the verified LR(1) parser.  Fuel is
    derived from the token stream rather than fixed globally. -/
def parse_string (filename text : String) : Except String (List definition) := do
  let tokens ← tokens_stream filename text
  parse_tokens filename tokens (parser_log_fuel tokens)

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
#guard parser_log_fuel ([] : List token) = 50
#guard parser_log_fuel (List.replicate 64 (.EOF ())) = 56
#guard parser_log_fuel (List.replicate 64 (.EOF ())) > parser_log_fuel ([] : List token)
#guard (parse_string_with_fuel 50 "t.i" "int x;").isOk
#guard (parse_string "t.i" "int x;").isOk
#guard (transform_program false none false false ([] : LCC.C.program)).run {} |>.isOk
#guard (transform_program false (some false) false false ([] : LCC.C.program)).run {} |>.isOk

end LCC.Cparser.Parse
