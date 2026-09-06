/-
  LCC — Lean C Compiler
  Port of `cparser/deLexer.ml` (OCaml, unverified diagnostic utility).

  CompCert uses this helper to turn a Menhir terminal sentence back into a
  readable C-like sentence while reporting syntax errors.  The OCaml file is
  also executable as a small stdin script; this port provides both the pure
  transformation and the corresponding one-line stdin/stdout entry point.
-/

namespace LCC.Cparser.DeLexer

/-! ## Terminal spelling -/

/-- The C spelling used for one generated-parser terminal. -/
def tokenText : String → Option String
  | "ALIGNAS" => some "_Alignas"
  | "ALIGNOF" => some "__alignof__"
  | "UNDERSCORE_BOOL" => some "_Bool"
  | "ASM" => some "__asm"
  | "ATTRIBUTE" => some "__attribute"
  | "BUILTIN_VA_ARG" => some "__builtin_va_arg"
  | "CONST" => some "const"
  | "INLINE" => some "inline"
  | "PACKED" => some "__packed__"
  | "RESTRICT" => some "restrict"
  | "SIGNED" => some "signed"
  | "VOLATILE" => some "volatile"
  | "AUTO" => some "auto"
  | "BREAK" => some "break"
  | "CASE" => some "case"
  | "CHAR" => some "char"
  | "CONTINUE" => some "continue"
  | "DEFAULT" => some "default"
  | "DO" => some "do"
  | "DOUBLE" => some "double"
  | "ELSE" => some "else"
  | "ENUM" => some "enum"
  | "EXTERN" => some "extern"
  | "FLOAT" => some "float"
  | "FOR" => some "for"
  | "GENERIC" => some "_Generic"
  | "GOTO" => some "goto"
  | "IF" => some "if"
  | "INT" => some "int"
  | "LONG" => some "long"
  | "REGISTER" => some "register"
  | "RETURN" => some "return"
  | "SHORT" => some "short"
  | "SIZEOF" => some "sizeof"
  | "STATIC" => some "static"
  | "STRUCT" => some "struct"
  | "SWITCH" => some "switch"
  | "TYPEDEF" => some "typedef"
  | "UNION" => some "union"
  | "UNSIGNED" => some "unsigned"
  | "VOID" => some "void"
  | "WHILE" => some "while"
  | "TYPEDEF_NAME" => some "t"
  | "VAR_NAME" => some "x"
  | "PRE_NAME" => some ""
  | "CONSTANT" => some "42"
  | "STRING_LITERAL" => some "\"\""
  | "ELLIPSIS" => some "..."
  | "ADD_ASSIGN" => some "+="
  | "SUB_ASSIGN" => some "-="
  | "MUL_ASSIGN" => some "*="
  | "DIV_ASSIGN" => some "/="
  | "MOD_ASSIGN" => some "%="
  | "OR_ASSIGN" => some "|="
  | "AND_ASSIGN" => some "&="
  | "XOR_ASSIGN" => some "^="
  | "LEFT_ASSIGN" => some "<<="
  | "RIGHT_ASSIGN" => some ">>="
  | "LEFT" => some "<<"
  | "RIGHT" => some ">>"
  | "EQEQ" => some "=="
  | "NEQ" => some "!="
  | "LEQ" => some "<="
  | "GEQ" => some ">="
  | "EQ" => some "="
  | "LT" => some "<"
  | "GT" => some ">"
  | "INC" => some "++"
  | "DEC" => some "--"
  | "PTR" => some "->"
  | "PLUS" => some "+"
  | "MINUS" => some "-"
  | "STAR" => some "*"
  | "SLASH" => some "/"
  | "PERCENT" => some "%"
  | "BANG" => some "!"
  | "ANDAND" => some "&&"
  | "BARBAR" => some "||"
  | "AND" => some "&"
  | "BAR" => some "|"
  | "HAT" => some "^"
  | "QUESTION" => some "?"
  | "COLON" => some ":"
  | "TILDE" => some "~"
  | "LBRACE" => some "{"
  | "RBRACE" => some "}"
  | "LBRACK" => some "["
  | "RBRACK" => some "]"
  | "LPAREN" => some "("
  | "RPAREN" => some ")"
  | "SEMICOLON" => some ";"
  | "COMMA" => some ","
  | "DOT" => some "."
  | "PRAGMA" => some "#pragma \n"
  | "BUILTIN_OFFSETOF" => some "__builtin_offsetof"
  | "STATIC_ASSERT" => some "_Static_assert"
  | "EOF" => some ""
  | _ => none

/-! ## Sentence conversion -/

/-- Split a generated sentence on its ordinary single-space separators.
    Empty pieces are ignored, matching `Str.split (Str.regexp " ")` for the
    sentences produced by Menhir. -/
private def words (sentence : String) : List String :=
  (sentence.splitOn " ").filter (· ≠ "")

/-- Convert one terminal sentence to C-like text.

    The trailing space is intentional: the OCaml script prints every decoded
    symbol followed by a space, then prints a newline.  The result here omits
    only that final newline so callers can choose their output channel. -/
def delex (sentence : String) : Except String String := do
  let symbols := words sentence
  match symbols.getLast? with
  | some "PRE_NAME" => throw "token sequence terminating with PRE_NAME"
  | _ => pure ()
  let decoded ← symbols.mapM fun symbol =>
    match tokenText symbol with
    | some text => pure text
    | none => throw s!"unknown terminal {symbol}"
  pure (String.intercalate " " decoded ++ if decoded.isEmpty then "" else " ")

/-! ## One-line stdin script -/

/-- Remove the line terminator returned by `FS.Stream.getLine`.

    The stream API includes the newline when one is present.  CompCert's
    `input_line` does not, so the pure line adapter removes exactly that one
    terminator and leaves all other characters unchanged. -/
def withoutLineEnding (line : String) : String :=
  if line.endsWith "\n" then (line.dropEnd 1).copy else line

/-- Process the one line read by the OCaml utility.

    An empty input string is the stream's EOF marker.  A blank line is still a
    valid line because `FS.Stream.getLine` represents it as `"\n"`.  The
    returned text deliberately has no newline; `run` adds that through the
    output stream, just as the OCaml script calls `print_newline` separately. -/
def delexLine (line : String) : Except String String := do
  if line.isEmpty then
    throw "deLexer: end of input"
  delex (withoutLineEnding line)

/-- Faithful IO entry point for CompCert's `deLexer.ml` stdin script.

    It reads exactly one line, writes the decoded sentence followed by one
    newline, and reports EOF or a decoder failure as an ordinary IO error. -/
def run : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  let line ← input.getLine
  match delexLine line with
  | .ok text => output.putStrLn text
  | .error message => throw (IO.userError message)

/-! ## Focused source-of-truth checks -/

#guard tokenText "INT" = some "int"
#guard tokenText "STRING_LITERAL" = some "\"\""
#guard match delex "INT VAR_NAME SEMICOLON EOF" with
  | .ok text => text == "int x ;  "
  | .error _ => false
#guard match delex "PRE_NAME" with
  | .error message => message == "token sequence terminating with PRE_NAME"
  | .ok _ => false
#guard match delex "NOT_A_TOKEN" with | .error _ => true | .ok _ => false
#guard match delexLine "INT VAR_NAME SEMICOLON EOF\n" with
  | .ok text => text == "int x ;  "
  | .error _ => false
#guard match delexLine "\n" with
  | .ok text => text == ""
  | .error _ => false
#guard match delexLine "" with
  | .error message => message == "deLexer: end of input"
  | .ok _ => false

end LCC.Cparser.DeLexer
