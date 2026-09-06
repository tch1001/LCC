/-
  LCC — Lean C Compiler
  Interface between the lexer and the pre-parser (unverified glue; CompCert
  does this in OCaml: `cparser/Lexer.mll` produces `Pre_parser.token`s whose
  identifier tokens carry a mutable `ref` that `pre_parser.mly` sets to
  `VarId`/`TypedefId`/`OtherId`; `Lexer.tokens_stream` then turns them into
  the verified parser's `Parser.token`s).

  In Lean the lexer produces a `List PreToken`; the pre-parser consumes it
  and produces the `List LCC.Cparser.Parser.token` that
  `LCC.Cparser.Parser.translation_unit_file` expects.
-/
import LCC.Cparser.Parser_tables1

namespace LCC.Cparser

open LCC.Cparser.Parser (token)

instance : Inhabited loc := ⟨{ filename := "", lineno := 0 }⟩

/-- A lexer token before identifier classification.

    - `tok t`: any token that is already a verified-parser token (keywords,
      punctuators, constants, string literals, `PRAGMA`, `EOF`).
      The lexer must NOT produce `Parser.token.VAR_NAME` / `TYPEDEF_NAME`
      / `OTHER_NAME` through this constructor; identifiers go through `name`.
    - `name id loc`: an identifier, to be classified by the pre-parser into
      `VAR_NAME`, `TYPEDEF_NAME` or `OTHER_NAME` (OCaml: `Pre_parser.VAR_NAME`
      / `TYPEDEF_NAME` with a `ref` cell). -/
inductive PreToken : Type where
  | tok (t : token)
  | name (id : String) (loc : loc)
  deriving Inhabited

/-- Location of a pre-token (OCaml: the `loc` payload of every token). -/
def PreToken.loc : PreToken → loc
  | .name _ loc => loc
  | .tok t => match t with
    | .VAR_NAME (_, l) | .TYPEDEF_NAME (_, l) | .OTHER_NAME (_, l) | .PRAGMA (_, l) => l
    | .STRING_LITERAL (_, l) => l
    | .CONSTANT (_, l) => l
    | _ => default

end LCC.Cparser
