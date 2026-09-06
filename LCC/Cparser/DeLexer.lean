/-
  LCC — Lean C Compiler
  Port of `cparser/deLexer.ml` (OCaml, unverified diagnostic utility).

  CompCert uses this helper to turn a Menhir terminal sentence back into a
  readable C-like sentence while reporting syntax errors.  The OCaml file is
  also executable as a small stdin script; this port keeps the useful pure
  transformation and leaves stdin/stdout handling to a future driver.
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

end LCC.Cparser.DeLexer
