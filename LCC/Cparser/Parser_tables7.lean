/-
  LCC — Lean C Compiler
  GENERATED FILE — DO NOT EDIT.
  Regenerate with `tools/translate_parser.py` (translates the
  menhir-generated `cparser/Parser.v` of CompCert).

  The LR(1) items of each state (Coq: `Aut.lookahead_set_*`,
  `Aut.items_of_state_*` and `Aut.items_of_state`).
-/

import LCC.Cparser.Parser_tables3

set_option linter.unusedVariables false

namespace LCC.Cparser.Parser

open LCC.MenhirLib

/-- Coq `lookahead_set_1`. -/
def lookahead_set_1 : List terminal := [.VOLATILE't, .VOID't, .UNSIGNED't, .UNION't, .UNDERSCORE_BOOL't, .TYPEDEF_NAME't, .TYPEDEF't, .STRUCT't, .STATIC't, .SIGNED't, .SHORT't, .RESTRICT't, .REGISTER't, .PACKED't, .NORETURN't, .LONG't, .INT't, .INLINE't, .FLOAT16't, .FLOAT't, .EXTERN't, .ENUM't, .DOUBLE't, .CONST't, .CHAR't, .AUTO't, .ATTRIBUTE't, .ALIGNAS't]

/-- Coq `lookahead_set_2`. -/
def lookahead_set_2 : List terminal := [.VOLATILE't, .VOID't, .UNSIGNED't, .UNION't, .UNDERSCORE_BOOL't, .TYPEDEF_NAME't, .TYPEDEF't, .STRUCT't, .STATIC_ASSERT't, .STATIC't, .SIGNED't, .SHORT't, .SEMICOLON't, .RESTRICT't, .REGISTER't, .PRAGMA't, .PACKED't, .NORETURN't, .LONG't, .INT't, .INLINE't, .FLOAT16't, .FLOAT't, .EXTERN't, .EOF't, .ENUM't, .DOUBLE't, .CONST't, .CHAR't, .AUTO't, .ATTRIBUTE't, .ALIGNAS't]

/-- Coq `lookahead_set_3`. -/
def lookahead_set_3 : List terminal := [.VAR_NAME't, .STAR't, .SEMICOLON't, .LPAREN't]

/-- Coq `lookahead_set_4`. -/
def lookahead_set_4 : List terminal := [.VOLATILE't, .VOID't, .VAR_NAME't, .UNSIGNED't, .UNION't, .UNDERSCORE_BOOL't, .TYPEDEF_NAME't, .TYPEDEF't, .STRUCT't, .STATIC't, .STAR't, .SIGNED't, .SHORT't, .SEMICOLON't, .RESTRICT't, .REGISTER't, .PACKED't, .NORETURN't, .LPAREN't, .LONG't, .INT't, .INLINE't, .FLOAT16't, .FLOAT't, .EXTERN't, .ENUM't, .DOUBLE't, .CONST't, .CHAR't, .AUTO't, .ATTRIBUTE't, .ALIGNAS't]

/-- Coq `lookahead_set_5`. -/
def lookahead_set_5 : List terminal := [.PACKED't, .OTHER_NAME't, .LBRACE't, .ATTRIBUTE't, .ALIGNAS't]

/-- Coq `lookahead_set_6`. -/
def lookahead_set_6 : List terminal := [.XOR_ASSIGN't, .WHILE't, .VOLATILE't, .VOID't, .VAR_NAME't, .UNSIGNED't, .UNION't, .UNDERSCORE_BOOL't, .TYPEDEF_NAME't, .TYPEDEF't, .TILDE't, .SWITCH't, .SUB_ASSIGN't, .STRUCT't, .STRING_LITERAL't, .STATIC_ASSERT't, .STATIC't, .STAR't, .SLASH't, .SIZEOF't, .SIGNED't, .SHORT't, .SEMICOLON't, .RPAREN't, .RIGHT_ASSIGN't, .RIGHT't, .RETURN't, .RESTRICT't, .REGISTER't, .RBRACK't, .RBRACE't, .QUESTION't, .PTR't, .PRAGMA't, .PLUS't, .PERCENT't, .PACKED't, .OTHER_NAME't, .OR_ASSIGN't, .NORETURN't, .NEQ't, .MUL_ASSIGN't, .MOD_ASSIGN't, .MINUS't, .LT't, .LPAREN't, .LONG't, .LEQ't, .LEFT_ASSIGN't, .LEFT't, .LBRACK't, .LBRACE't, .INT't, .INLINE't, .INC't, .IF_'t, .HAT't, .GT't, .GOTO't, .GEQ't, .GENERIC't, .FOR't, .FLOAT16't, .FLOAT't, .EXTERN't, .EQEQ't, .EQ't, .EOF't, .ENUM't, .ELSE't, .ELLIPSIS't, .DOUBLE't, .DOT't, .DO't, .DIV_ASSIGN't, .DEFAULT't, .DEC't, .CONTINUE't, .CONSTANT't, .CONST't, .COMMA't, .COLON't, .CHAR't, .CASE't, .BUILTIN_VA_ARG't, .BUILTIN_OFFSETOF't, .BREAK't, .BARBAR't, .BAR't, .BANG't, .AUTO't, .ATTRIBUTE't, .ASM't, .AND_ASSIGN't, .ANDAND't, .AND't, .ALIGNOF't, .ALIGNAS't, .ADD_ASSIGN't]

/-- Coq `lookahead_set_7`. -/
def lookahead_set_7 : List terminal := [.VOLATILE't, .VOID't, .VAR_NAME't, .UNSIGNED't, .UNION't, .UNDERSCORE_BOOL't, .TYPEDEF_NAME't, .TYPEDEF't, .TILDE't, .STRUCT't, .STRING_LITERAL't, .STATIC't, .STAR't, .SIZEOF't, .SIGNED't, .SHORT't, .SEMICOLON't, .RPAREN't, .RESTRICT't, .REGISTER't, .RBRACK't, .PLUS't, .PACKED't, .NORETURN't, .MINUS't, .LPAREN't, .LONG't, .LBRACK't, .INT't, .INLINE't, .INC't, .GENERIC't, .FLOAT16't, .FLOAT't, .EXTERN't, .ENUM't, .DOUBLE't, .DEC't, .CONSTANT't, .CONST't, .COMMA't, .COLON't, .CHAR't, .BUILTIN_VA_ARG't, .BUILTIN_OFFSETOF't, .BANG't, .AUTO't, .ATTRIBUTE't, .AND't, .ALIGNOF't, .ALIGNAS't]

/-- Coq `lookahead_set_8`. -/
def lookahead_set_8 : List terminal := [.VOLATILE't, .VOID't, .VAR_NAME't, .UNSIGNED't, .UNION't, .UNDERSCORE_BOOL't, .TYPEDEF_NAME't, .TYPEDEF't, .STRUCT't, .STATIC't, .STAR't, .SIGNED't, .SHORT't, .SEMICOLON't, .RPAREN't, .RESTRICT't, .REGISTER't, .PACKED't, .NORETURN't, .LPAREN't, .LONG't, .LBRACK't, .INT't, .INLINE't, .FLOAT16't, .FLOAT't, .EXTERN't, .ENUM't, .DOUBLE't, .CONST't, .COMMA't, .COLON't, .CHAR't, .AUTO't, .ATTRIBUTE't, .ALIGNAS't]

/-- Coq `lookahead_set_9`. -/
def lookahead_set_9 : List terminal := [.VOLATILE't, .VOID't, .VAR_NAME't, .UNSIGNED't, .UNION't, .UNDERSCORE_BOOL't, .TYPEDEF_NAME't, .TYPEDEF't, .STRUCT't, .STATIC't, .STAR't, .SIGNED't, .SHORT't, .SEMICOLON't, .RPAREN't, .RESTRICT't, .REGISTER't, .PACKED't, .NORETURN't, .LPAREN't, .LONG't, .LBRACK't, .INT't, .INLINE't, .FLOAT16't, .FLOAT't, .EXTERN't, .ENUM't, .DOUBLE't, .CONST't, .COMMA't, .CHAR't, .AUTO't, .ATTRIBUTE't, .ALIGNAS't]

/-- Coq `lookahead_set_10`. -/
def lookahead_set_10 : List terminal := [.WHILE't, .VOLATILE't, .VOID't, .VAR_NAME't, .UNSIGNED't, .UNION't, .UNDERSCORE_BOOL't, .TYPEDEF_NAME't, .TYPEDEF't, .TILDE't, .SWITCH't, .STRUCT't, .STRING_LITERAL't, .STATIC_ASSERT't, .STATIC't, .STAR't, .SIZEOF't, .SIGNED't, .SHORT't, .SEMICOLON't, .RETURN't, .RESTRICT't, .REGISTER't, .RBRACE't, .PRAGMA't, .PLUS't, .PACKED't, .OTHER_NAME't, .NORETURN't, .MINUS't, .LPAREN't, .LONG't, .LBRACE't, .INT't, .INLINE't, .INC't, .IF_'t, .GOTO't, .GENERIC't, .FOR't, .FLOAT16't, .FLOAT't, .EXTERN't, .EOF't, .ENUM't, .DOUBLE't, .DO't, .DEFAULT't, .DEC't, .CONTINUE't, .CONSTANT't, .CONST't, .CHAR't, .CASE't, .BUILTIN_VA_ARG't, .BUILTIN_OFFSETOF't, .BREAK't, .BANG't, .AUTO't, .ATTRIBUTE't, .ASM't, .AND't, .ALIGNOF't, .ALIGNAS't]

/-- Coq `lookahead_set_11`. -/
def lookahead_set_11 : List terminal := [.QUESTION't, .HAT't, .COMMA't, .BARBAR't, .BAR't, .ANDAND't, .AND't]

/-- Coq `lookahead_set_12`. -/
def lookahead_set_12 : List terminal := [.RIGHT't, .QUESTION't, .PLUS't, .NEQ't, .MINUS't, .LT't, .LEQ't, .LEFT't, .HAT't, .GT't, .GEQ't, .EQEQ't, .COMMA't, .BARBAR't, .BAR't, .ANDAND't, .AND't]

/-- Coq `lookahead_set_13`. -/
def lookahead_set_13 : List terminal := [.STAR't, .SLASH't, .RIGHT't, .QUESTION't, .PLUS't, .PERCENT't, .NEQ't, .MINUS't, .LT't, .LEQ't, .LEFT't, .HAT't, .GT't, .GEQ't, .EQEQ't, .COMMA't, .BARBAR't, .BAR't, .ANDAND't, .AND't]

/-- Coq `lookahead_set_14`. -/
def lookahead_set_14 : List terminal := [.COMMA't]

/-- Coq `lookahead_set_15`. -/
def lookahead_set_15 : List terminal := [.QUESTION't, .NEQ't, .HAT't, .EQEQ't, .COMMA't, .BARBAR't, .BAR't, .ANDAND't, .AND't]

/-- Coq `lookahead_set_16`. -/
def lookahead_set_16 : List terminal := [.QUESTION't, .HAT't, .COMMA't, .BARBAR't, .BAR't, .ANDAND't]

/-- Coq `lookahead_set_17`. -/
def lookahead_set_17 : List terminal := [.STAR't, .SLASH't, .RIGHT't, .QUESTION't, .PTR't, .PLUS't, .PERCENT't, .NEQ't, .MINUS't, .LT't, .LPAREN't, .LEQ't, .LEFT't, .LBRACK't, .INC't, .HAT't, .GT't, .GEQ't, .EQEQ't, .DOT't, .DEC't, .COMMA't, .BARBAR't, .BAR't, .ANDAND't, .AND't]

/-- Coq `lookahead_set_18`. -/
def lookahead_set_18 : List terminal := [.QUESTION't, .COMMA't, .BARBAR't, .BAR't, .ANDAND't]

/-- Coq `lookahead_set_19`. -/
def lookahead_set_19 : List terminal := [.QUESTION't, .COMMA't, .BARBAR't, .ANDAND't]

/-- Coq `lookahead_set_20`. -/
def lookahead_set_20 : List terminal := [.QUESTION't, .COMMA't, .BARBAR't]

/-- Coq `lookahead_set_21`. -/
def lookahead_set_21 : List terminal := [.QUESTION't, .NEQ't, .LT't, .LEQ't, .HAT't, .GT't, .GEQ't, .EQEQ't, .COMMA't, .BARBAR't, .BAR't, .ANDAND't, .AND't]

/-- Coq `lookahead_set_22`. -/
def lookahead_set_22 : List terminal := [.RIGHT't, .QUESTION't, .NEQ't, .LT't, .LEQ't, .LEFT't, .HAT't, .GT't, .GEQ't, .EQEQ't, .COMMA't, .BARBAR't, .BAR't, .ANDAND't, .AND't]

/-- Coq `lookahead_set_23`. -/
def lookahead_set_23 : List terminal := [.VAR_NAME't, .TILDE't, .STRING_LITERAL't, .STAR't, .SIZEOF't, .PLUS't, .MINUS't, .LPAREN't, .INC't, .GENERIC't, .DEC't, .CONSTANT't, .BUILTIN_VA_ARG't, .BUILTIN_OFFSETOF't, .BANG't, .AND't, .ALIGNOF't]

/-- Coq `lookahead_set_24`. -/
def lookahead_set_24 : List terminal := [.XOR_ASSIGN't, .SUB_ASSIGN't, .STAR't, .SLASH't, .SEMICOLON't, .RPAREN't, .RIGHT_ASSIGN't, .RIGHT't, .RBRACK't, .RBRACE't, .QUESTION't, .PTR't, .PLUS't, .PERCENT't, .OR_ASSIGN't, .NEQ't, .MUL_ASSIGN't, .MOD_ASSIGN't, .MINUS't, .LT't, .LPAREN't, .LEQ't, .LEFT_ASSIGN't, .LEFT't, .LBRACK't, .INC't, .HAT't, .GT't, .GEQ't, .EQEQ't, .EQ't, .DOT't, .DIV_ASSIGN't, .DEC't, .COMMA't, .COLON't, .BARBAR't, .BAR't, .AND_ASSIGN't, .ANDAND't, .AND't, .ADD_ASSIGN't]

/-- Coq `lookahead_set_25`. -/
def lookahead_set_25 : List terminal := [.XOR_ASSIGN't, .SUB_ASSIGN't, .STAR't, .SLASH't, .SEMICOLON't, .RPAREN't, .RIGHT_ASSIGN't, .RIGHT't, .RBRACK't, .RBRACE't, .QUESTION't, .PLUS't, .PERCENT't, .OR_ASSIGN't, .NEQ't, .MUL_ASSIGN't, .MOD_ASSIGN't, .MINUS't, .LT't, .LEQ't, .LEFT_ASSIGN't, .LEFT't, .HAT't, .GT't, .GEQ't, .EQEQ't, .EQ't, .DIV_ASSIGN't, .COMMA't, .COLON't, .BARBAR't, .BAR't, .AND_ASSIGN't, .ANDAND't, .AND't, .ADD_ASSIGN't]

/-- Coq `lookahead_set_26`. -/
def lookahead_set_26 : List terminal := [.RPAREN't, .QUESTION't, .HAT't, .COMMA't, .BARBAR't, .BAR't, .ANDAND't, .AND't]

/-- Coq `lookahead_set_27`. -/
def lookahead_set_27 : List terminal := [.RPAREN't, .RIGHT't, .QUESTION't, .PLUS't, .NEQ't, .MINUS't, .LT't, .LEQ't, .LEFT't, .HAT't, .GT't, .GEQ't, .EQEQ't, .COMMA't, .BARBAR't, .BAR't, .ANDAND't, .AND't]

/-- Coq `lookahead_set_28`. -/
def lookahead_set_28 : List terminal := [.RPAREN't, .COMMA't]

/-- Coq `lookahead_set_29`. -/
def lookahead_set_29 : List terminal := [.VOLATILE't, .VOID't, .UNSIGNED't, .UNION't, .UNDERSCORE_BOOL't, .TYPEDEF_NAME't, .STRUCT't, .STAR't, .SIGNED't, .SHORT't, .RPAREN't, .RESTRICT't, .PACKED't, .LPAREN't, .LONG't, .LBRACK't, .INT't, .FLOAT16't, .FLOAT't, .ENUM't, .DOUBLE't, .CONST't, .CHAR't, .ATTRIBUTE't, .ALIGNAS't]

/-- Coq `lookahead_set_30`. -/
def lookahead_set_30 : List terminal := [.STAR't, .SLASH't, .RPAREN't, .RIGHT't, .QUESTION't, .PLUS't, .PERCENT't, .NEQ't, .MINUS't, .LT't, .LEQ't, .LEFT't, .HAT't, .GT't, .GEQ't, .EQEQ't, .COMMA't, .BARBAR't, .BAR't, .ANDAND't, .AND't]

/-- Coq `lookahead_set_31`. -/
def lookahead_set_31 : List terminal := [.RPAREN't, .QUESTION't, .NEQ't, .HAT't, .EQEQ't, .COMMA't, .BARBAR't, .BAR't, .ANDAND't, .AND't]

/-- Coq `lookahead_set_32`. -/
def lookahead_set_32 : List terminal := [.RPAREN't, .QUESTION't, .HAT't, .COMMA't, .BARBAR't, .BAR't, .ANDAND't]

/-- Coq `lookahead_set_33`. -/
def lookahead_set_33 : List terminal := [.XOR_ASSIGN't, .SUB_ASSIGN't, .STAR't, .SLASH't, .RPAREN't, .RIGHT_ASSIGN't, .RIGHT't, .QUESTION't, .PTR't, .PLUS't, .PERCENT't, .OR_ASSIGN't, .NEQ't, .MUL_ASSIGN't, .MOD_ASSIGN't, .MINUS't, .LT't, .LPAREN't, .LEQ't, .LEFT_ASSIGN't, .LEFT't, .LBRACK't, .INC't, .HAT't, .GT't, .GEQ't, .EQEQ't, .EQ't, .DOT't, .DIV_ASSIGN't, .DEC't, .COMMA't, .BARBAR't, .BAR't, .AND_ASSIGN't, .ANDAND't, .AND't, .ADD_ASSIGN't]

/-- Coq `lookahead_set_34`. -/
def lookahead_set_34 : List terminal := [.RPAREN't, .QUESTION't, .COMMA't, .BARBAR't, .BAR't, .ANDAND't]

/-- Coq `lookahead_set_35`. -/
def lookahead_set_35 : List terminal := [.RPAREN't, .QUESTION't, .COMMA't, .BARBAR't, .ANDAND't]

/-- Coq `lookahead_set_36`. -/
def lookahead_set_36 : List terminal := [.RPAREN't, .QUESTION't, .COMMA't, .BARBAR't]

/-- Coq `lookahead_set_37`. -/
def lookahead_set_37 : List terminal := [.RPAREN't, .QUESTION't, .NEQ't, .LT't, .LEQ't, .HAT't, .GT't, .GEQ't, .EQEQ't, .COMMA't, .BARBAR't, .BAR't, .ANDAND't, .AND't]

/-- Coq `lookahead_set_38`. -/
def lookahead_set_38 : List terminal := [.RPAREN't, .RIGHT't, .QUESTION't, .NEQ't, .LT't, .LEQ't, .LEFT't, .HAT't, .GT't, .GEQ't, .EQEQ't, .COMMA't, .BARBAR't, .BAR't, .ANDAND't, .AND't]

/-- Coq `lookahead_set_39`. -/
def lookahead_set_39 : List terminal := [.STAR't, .RPAREN't, .LPAREN't, .LBRACK't]

/-- Coq `lookahead_set_40`. -/
def lookahead_set_40 : List terminal := [.RPAREN't]

/-- Coq `lookahead_set_41`. -/
def lookahead_set_41 : List terminal := [.XOR_ASSIGN't, .SUB_ASSIGN't, .STAR't, .SLASH't, .RPAREN't, .RIGHT_ASSIGN't, .RIGHT't, .QUESTION't, .PLUS't, .PERCENT't, .OR_ASSIGN't, .NEQ't, .MUL_ASSIGN't, .MOD_ASSIGN't, .MINUS't, .LT't, .LEQ't, .LEFT_ASSIGN't, .LEFT't, .HAT't, .GT't, .GEQ't, .EQEQ't, .EQ't, .DIV_ASSIGN't, .COMMA't, .BARBAR't, .BAR't, .AND_ASSIGN't, .ANDAND't, .AND't, .ADD_ASSIGN't]

/-- Coq `lookahead_set_42`. -/
def lookahead_set_42 : List terminal := [.VOLATILE't, .VOID't, .VAR_NAME't, .UNSIGNED't, .UNION't, .UNDERSCORE_BOOL't, .TYPEDEF_NAME't, .TYPEDEF't, .TILDE't, .STRUCT't, .STRING_LITERAL't, .STATIC't, .STAR't, .SIZEOF't, .SIGNED't, .SHORT't, .SEMICOLON't, .RPAREN't, .RESTRICT't, .REGISTER't, .RBRACK't, .PLUS't, .PACKED't, .OTHER_NAME't, .NORETURN't, .MINUS't, .LPAREN't, .LONG't, .LBRACK't, .LBRACE't, .INT't, .INLINE't, .INC't, .GENERIC't, .FLOAT16't, .FLOAT't, .EXTERN't, .EQ't, .ENUM't, .DOUBLE't, .DEC't, .CONSTANT't, .CONST't, .COMMA't, .COLON't, .CHAR't, .BUILTIN_VA_ARG't, .BUILTIN_OFFSETOF't, .BANG't, .AUTO't, .ATTRIBUTE't, .AND't, .ALIGNOF't, .ALIGNAS't]

/-- Coq `lookahead_set_43`. -/
def lookahead_set_43 : List terminal := [.XOR_ASSIGN't, .SUB_ASSIGN't, .STAR't, .SLASH't, .RIGHT_ASSIGN't, .RIGHT't, .QUESTION't, .PTR't, .PLUS't, .PERCENT't, .OR_ASSIGN't, .NEQ't, .MUL_ASSIGN't, .MOD_ASSIGN't, .MINUS't, .LT't, .LPAREN't, .LEQ't, .LEFT_ASSIGN't, .LEFT't, .LBRACK't, .INC't, .HAT't, .GT't, .GEQ't, .EQEQ't, .EQ't, .DOT't, .DIV_ASSIGN't, .DEC't, .COMMA't, .BARBAR't, .BAR't, .AND_ASSIGN't, .ANDAND't, .AND't, .ADD_ASSIGN't]

/-- Coq `lookahead_set_44`. -/
def lookahead_set_44 : List terminal := [.XOR_ASSIGN't, .SUB_ASSIGN't, .STAR't, .SLASH't, .RIGHT_ASSIGN't, .RIGHT't, .QUESTION't, .PLUS't, .PERCENT't, .OR_ASSIGN't, .NEQ't, .MUL_ASSIGN't, .MOD_ASSIGN't, .MINUS't, .LT't, .LEQ't, .LEFT_ASSIGN't, .LEFT't, .HAT't, .GT't, .GEQ't, .EQEQ't, .EQ't, .DIV_ASSIGN't, .COMMA't, .BARBAR't, .BAR't, .AND_ASSIGN't, .ANDAND't, .AND't, .ADD_ASSIGN't]

/-- Coq `lookahead_set_45`. -/
def lookahead_set_45 : List terminal := [.VOLATILE't, .VOID't, .UNSIGNED't, .UNION't, .UNDERSCORE_BOOL't, .TYPEDEF_NAME't, .STRUCT't, .STAR't, .SIGNED't, .SHORT't, .RESTRICT't, .PACKED't, .LPAREN't, .LONG't, .LBRACK't, .INT't, .FLOAT16't, .FLOAT't, .ENUM't, .DOUBLE't, .CONST't, .COMMA't, .CHAR't, .ATTRIBUTE't, .ALIGNAS't]

/-- Coq `lookahead_set_46`. -/
def lookahead_set_46 : List terminal := [.STAR't, .LPAREN't, .LBRACK't, .COMMA't]

/-- Coq `lookahead_set_47`. -/
def lookahead_set_47 : List terminal := [.OTHER_NAME't, .LBRACE't]

/-- Coq `lookahead_set_48`. -/
def lookahead_set_48 : List terminal := [.RPAREN't, .LPAREN't, .COMMA't]

/-- Coq `lookahead_set_49`. -/
def lookahead_set_49 : List terminal := [.SEMICOLON't, .RPAREN't, .RBRACK't, .RBRACE't, .COMMA't, .COLON't]

/-- Coq `lookahead_set_50`. -/
def lookahead_set_50 : List terminal := [.STAR't, .SLASH't, .SEMICOLON't, .RPAREN't, .RIGHT't, .RBRACK't, .RBRACE't, .QUESTION't, .PLUS't, .PERCENT't, .NEQ't, .MINUS't, .LT't, .LEQ't, .LEFT't, .HAT't, .GT't, .GEQ't, .EQEQ't, .COMMA't, .COLON't, .BARBAR't, .BAR't, .ANDAND't, .AND't]

/-- Coq `lookahead_set_51`. -/
def lookahead_set_51 : List terminal := [.SEMICOLON't, .RPAREN't, .RBRACK't, .RBRACE't, .QUESTION't, .HAT't, .COMMA't, .COLON't, .BARBAR't, .BAR't, .ANDAND't, .AND't]

/-- Coq `lookahead_set_52`. -/
def lookahead_set_52 : List terminal := [.SEMICOLON't, .RPAREN't, .RIGHT't, .RBRACK't, .RBRACE't, .QUESTION't, .PLUS't, .NEQ't, .MINUS't, .LT't, .LEQ't, .LEFT't, .HAT't, .GT't, .GEQ't, .EQEQ't, .COMMA't, .COLON't, .BARBAR't, .BAR't, .ANDAND't, .AND't]

/-- Coq `lookahead_set_53`. -/
def lookahead_set_53 : List terminal := [.SEMICOLON't, .RPAREN't, .RBRACK't, .RBRACE't, .QUESTION't, .NEQ't, .HAT't, .EQEQ't, .COMMA't, .COLON't, .BARBAR't, .BAR't, .ANDAND't, .AND't]

/-- Coq `lookahead_set_54`. -/
def lookahead_set_54 : List terminal := [.SEMICOLON't, .RPAREN't, .RBRACK't, .RBRACE't, .QUESTION't, .HAT't, .COMMA't, .COLON't, .BARBAR't, .BAR't, .ANDAND't]

/-- Coq `lookahead_set_55`. -/
def lookahead_set_55 : List terminal := [.SEMICOLON't, .RPAREN't, .RBRACK't, .RBRACE't, .QUESTION't, .COMMA't, .COLON't, .BARBAR't, .BAR't, .ANDAND't]

/-- Coq `lookahead_set_56`. -/
def lookahead_set_56 : List terminal := [.SEMICOLON't, .RPAREN't, .RBRACK't, .RBRACE't, .QUESTION't, .COMMA't, .COLON't, .BARBAR't, .ANDAND't]

/-- Coq `lookahead_set_57`. -/
def lookahead_set_57 : List terminal := [.SEMICOLON't, .RPAREN't, .RBRACK't, .RBRACE't, .QUESTION't, .COMMA't, .COLON't, .BARBAR't]

/-- Coq `lookahead_set_58`. -/
def lookahead_set_58 : List terminal := [.SEMICOLON't, .RPAREN't, .RBRACK't, .RBRACE't, .QUESTION't, .NEQ't, .LT't, .LEQ't, .HAT't, .GT't, .GEQ't, .EQEQ't, .COMMA't, .COLON't, .BARBAR't, .BAR't, .ANDAND't, .AND't]

/-- Coq `lookahead_set_59`. -/
def lookahead_set_59 : List terminal := [.SEMICOLON't, .RPAREN't, .RIGHT't, .RBRACK't, .RBRACE't, .QUESTION't, .NEQ't, .LT't, .LEQ't, .LEFT't, .HAT't, .GT't, .GEQ't, .EQEQ't, .COMMA't, .COLON't, .BARBAR't, .BAR't, .ANDAND't, .AND't]

/-- Coq `lookahead_set_60`. -/
def lookahead_set_60 : List terminal := [.STAR't, .SLASH't, .SEMICOLON't, .RPAREN't, .RIGHT't, .RBRACK't, .RBRACE't, .QUESTION't, .PTR't, .PLUS't, .PERCENT't, .NEQ't, .MINUS't, .LT't, .LPAREN't, .LEQ't, .LEFT't, .LBRACK't, .INC't, .HAT't, .GT't, .GEQ't, .EQEQ't, .DOT't, .DEC't, .COMMA't, .COLON't, .BARBAR't, .BAR't, .ANDAND't, .AND't]

/-- Coq `lookahead_set_61`. -/
def lookahead_set_61 : List terminal := [.QUESTION't, .HAT't, .COMMA't, .COLON't, .BARBAR't, .BAR't, .ANDAND't, .AND't]

/-- Coq `lookahead_set_62`. -/
def lookahead_set_62 : List terminal := [.RIGHT't, .QUESTION't, .PLUS't, .NEQ't, .MINUS't, .LT't, .LEQ't, .LEFT't, .HAT't, .GT't, .GEQ't, .EQEQ't, .COMMA't, .COLON't, .BARBAR't, .BAR't, .ANDAND't, .AND't]

/-- Coq `lookahead_set_63`. -/
def lookahead_set_63 : List terminal := [.COMMA't, .COLON't]

/-- Coq `lookahead_set_64`. -/
def lookahead_set_64 : List terminal := [.STAR't, .SLASH't, .RIGHT't, .QUESTION't, .PLUS't, .PERCENT't, .NEQ't, .MINUS't, .LT't, .LEQ't, .LEFT't, .HAT't, .GT't, .GEQ't, .EQEQ't, .COMMA't, .COLON't, .BARBAR't, .BAR't, .ANDAND't, .AND't]

/-- Coq `lookahead_set_65`. -/
def lookahead_set_65 : List terminal := [.QUESTION't, .NEQ't, .HAT't, .EQEQ't, .COMMA't, .COLON't, .BARBAR't, .BAR't, .ANDAND't, .AND't]

/-- Coq `lookahead_set_66`. -/
def lookahead_set_66 : List terminal := [.QUESTION't, .HAT't, .COMMA't, .COLON't, .BARBAR't, .BAR't, .ANDAND't]

/-- Coq `lookahead_set_67`. -/
def lookahead_set_67 : List terminal := [.XOR_ASSIGN't, .SUB_ASSIGN't, .STAR't, .SLASH't, .RIGHT_ASSIGN't, .RIGHT't, .QUESTION't, .PTR't, .PLUS't, .PERCENT't, .OR_ASSIGN't, .NEQ't, .MUL_ASSIGN't, .MOD_ASSIGN't, .MINUS't, .LT't, .LPAREN't, .LEQ't, .LEFT_ASSIGN't, .LEFT't, .LBRACK't, .INC't, .HAT't, .GT't, .GEQ't, .EQEQ't, .EQ't, .DOT't, .DIV_ASSIGN't, .DEC't, .COMMA't, .COLON't, .BARBAR't, .BAR't, .AND_ASSIGN't, .ANDAND't, .AND't, .ADD_ASSIGN't]

/-- Coq `lookahead_set_68`. -/
def lookahead_set_68 : List terminal := [.QUESTION't, .COMMA't, .COLON't, .BARBAR't, .BAR't, .ANDAND't]

/-- Coq `lookahead_set_69`. -/
def lookahead_set_69 : List terminal := [.QUESTION't, .COMMA't, .COLON't, .BARBAR't, .ANDAND't]

/-- Coq `lookahead_set_70`. -/
def lookahead_set_70 : List terminal := [.QUESTION't, .COMMA't, .COLON't, .BARBAR't]

/-- Coq `lookahead_set_71`. -/
def lookahead_set_71 : List terminal := [.QUESTION't, .NEQ't, .LT't, .LEQ't, .HAT't, .GT't, .GEQ't, .EQEQ't, .COMMA't, .COLON't, .BARBAR't, .BAR't, .ANDAND't, .AND't]

/-- Coq `lookahead_set_72`. -/
def lookahead_set_72 : List terminal := [.RIGHT't, .QUESTION't, .NEQ't, .LT't, .LEQ't, .LEFT't, .HAT't, .GT't, .GEQ't, .EQEQ't, .COMMA't, .COLON't, .BARBAR't, .BAR't, .ANDAND't, .AND't]

/-- Coq `lookahead_set_73`. -/
def lookahead_set_73 : List terminal := [.XOR_ASSIGN't, .SUB_ASSIGN't, .STAR't, .SLASH't, .RIGHT_ASSIGN't, .RIGHT't, .QUESTION't, .PLUS't, .PERCENT't, .OR_ASSIGN't, .NEQ't, .MUL_ASSIGN't, .MOD_ASSIGN't, .MINUS't, .LT't, .LEQ't, .LEFT_ASSIGN't, .LEFT't, .HAT't, .GT't, .GEQ't, .EQEQ't, .EQ't, .DIV_ASSIGN't, .COMMA't, .COLON't, .BARBAR't, .BAR't, .AND_ASSIGN't, .ANDAND't, .AND't, .ADD_ASSIGN't]

/-- Coq `lookahead_set_74`. -/
def lookahead_set_74 : List terminal := [.SEMICOLON't, .RPAREN't, .RBRACK't, .QUESTION't, .HAT't, .COMMA't, .COLON't, .BARBAR't, .BAR't, .ANDAND't, .AND't]

/-- Coq `lookahead_set_75`. -/
def lookahead_set_75 : List terminal := [.SEMICOLON't, .RPAREN't, .RIGHT't, .RBRACK't, .QUESTION't, .PLUS't, .NEQ't, .MINUS't, .LT't, .LEQ't, .LEFT't, .HAT't, .GT't, .GEQ't, .EQEQ't, .COMMA't, .COLON't, .BARBAR't, .BAR't, .ANDAND't, .AND't]

/-- Coq `lookahead_set_76`. -/
def lookahead_set_76 : List terminal := [.SEMICOLON't, .RPAREN't, .RBRACK't, .COMMA't, .COLON't]

/-- Coq `lookahead_set_77`. -/
def lookahead_set_77 : List terminal := [.STAR't, .SLASH't, .SEMICOLON't, .RPAREN't, .RIGHT't, .RBRACK't, .QUESTION't, .PLUS't, .PERCENT't, .NEQ't, .MINUS't, .LT't, .LEQ't, .LEFT't, .HAT't, .GT't, .GEQ't, .EQEQ't, .COMMA't, .COLON't, .BARBAR't, .BAR't, .ANDAND't, .AND't]

/-- Coq `lookahead_set_78`. -/
def lookahead_set_78 : List terminal := [.SEMICOLON't, .RPAREN't, .RBRACK't, .QUESTION't, .NEQ't, .HAT't, .EQEQ't, .COMMA't, .COLON't, .BARBAR't, .BAR't, .ANDAND't, .AND't]

/-- Coq `lookahead_set_79`. -/
def lookahead_set_79 : List terminal := [.SEMICOLON't, .RPAREN't, .RBRACK't, .QUESTION't, .HAT't, .COMMA't, .COLON't, .BARBAR't, .BAR't, .ANDAND't]

/-- Coq `lookahead_set_80`. -/
def lookahead_set_80 : List terminal := [.XOR_ASSIGN't, .SUB_ASSIGN't, .STAR't, .SLASH't, .SEMICOLON't, .RPAREN't, .RIGHT_ASSIGN't, .RIGHT't, .RBRACK't, .QUESTION't, .PTR't, .PLUS't, .PERCENT't, .OR_ASSIGN't, .NEQ't, .MUL_ASSIGN't, .MOD_ASSIGN't, .MINUS't, .LT't, .LPAREN't, .LEQ't, .LEFT_ASSIGN't, .LEFT't, .LBRACK't, .INC't, .HAT't, .GT't, .GEQ't, .EQEQ't, .EQ't, .DOT't, .DIV_ASSIGN't, .DEC't, .COMMA't, .COLON't, .BARBAR't, .BAR't, .AND_ASSIGN't, .ANDAND't, .AND't, .ADD_ASSIGN't]

/-- Coq `lookahead_set_81`. -/
def lookahead_set_81 : List terminal := [.SEMICOLON't, .RPAREN't, .RBRACK't, .QUESTION't, .COMMA't, .COLON't, .BARBAR't, .BAR't, .ANDAND't]

/-- Coq `lookahead_set_82`. -/
def lookahead_set_82 : List terminal := [.SEMICOLON't, .RPAREN't, .RBRACK't, .QUESTION't, .COMMA't, .COLON't, .BARBAR't, .ANDAND't]

/-- Coq `lookahead_set_83`. -/
def lookahead_set_83 : List terminal := [.SEMICOLON't, .RPAREN't, .RBRACK't, .QUESTION't, .COMMA't, .COLON't, .BARBAR't]

/-- Coq `lookahead_set_84`. -/
def lookahead_set_84 : List terminal := [.SEMICOLON't, .RPAREN't, .RBRACK't, .QUESTION't, .NEQ't, .LT't, .LEQ't, .HAT't, .GT't, .GEQ't, .EQEQ't, .COMMA't, .COLON't, .BARBAR't, .BAR't, .ANDAND't, .AND't]

/-- Coq `lookahead_set_85`. -/
def lookahead_set_85 : List terminal := [.SEMICOLON't, .RPAREN't, .RIGHT't, .RBRACK't, .QUESTION't, .NEQ't, .LT't, .LEQ't, .LEFT't, .HAT't, .GT't, .GEQ't, .EQEQ't, .COMMA't, .COLON't, .BARBAR't, .BAR't, .ANDAND't, .AND't]

/-- Coq `lookahead_set_86`. -/
def lookahead_set_86 : List terminal := [.XOR_ASSIGN't, .SUB_ASSIGN't, .STAR't, .SLASH't, .SEMICOLON't, .RPAREN't, .RIGHT_ASSIGN't, .RIGHT't, .RBRACK't, .QUESTION't, .PLUS't, .PERCENT't, .OR_ASSIGN't, .NEQ't, .MUL_ASSIGN't, .MOD_ASSIGN't, .MINUS't, .LT't, .LEQ't, .LEFT_ASSIGN't, .LEFT't, .HAT't, .GT't, .GEQ't, .EQEQ't, .EQ't, .DIV_ASSIGN't, .COMMA't, .COLON't, .BARBAR't, .BAR't, .AND_ASSIGN't, .ANDAND't, .AND't, .ADD_ASSIGN't]

/-- Coq `lookahead_set_87`. -/
def lookahead_set_87 : List terminal := [.RBRACK't, .QUESTION't, .HAT't, .COMMA't, .BARBAR't, .BAR't, .ANDAND't, .AND't]

/-- Coq `lookahead_set_88`. -/
def lookahead_set_88 : List terminal := [.RIGHT't, .RBRACK't, .QUESTION't, .PLUS't, .NEQ't, .MINUS't, .LT't, .LEQ't, .LEFT't, .HAT't, .GT't, .GEQ't, .EQEQ't, .COMMA't, .BARBAR't, .BAR't, .ANDAND't, .AND't]

/-- Coq `lookahead_set_89`. -/
def lookahead_set_89 : List terminal := [.RBRACK't, .COMMA't]

/-- Coq `lookahead_set_90`. -/
def lookahead_set_90 : List terminal := [.STAR't, .SLASH't, .RIGHT't, .RBRACK't, .QUESTION't, .PLUS't, .PERCENT't, .NEQ't, .MINUS't, .LT't, .LEQ't, .LEFT't, .HAT't, .GT't, .GEQ't, .EQEQ't, .COMMA't, .BARBAR't, .BAR't, .ANDAND't, .AND't]

/-- Coq `lookahead_set_91`. -/
def lookahead_set_91 : List terminal := [.RBRACK't, .QUESTION't, .NEQ't, .HAT't, .EQEQ't, .COMMA't, .BARBAR't, .BAR't, .ANDAND't, .AND't]

/-- Coq `lookahead_set_92`. -/
def lookahead_set_92 : List terminal := [.RBRACK't, .QUESTION't, .HAT't, .COMMA't, .BARBAR't, .BAR't, .ANDAND't]

/-- Coq `lookahead_set_93`. -/
def lookahead_set_93 : List terminal := [.XOR_ASSIGN't, .SUB_ASSIGN't, .STAR't, .SLASH't, .RIGHT_ASSIGN't, .RIGHT't, .RBRACK't, .QUESTION't, .PTR't, .PLUS't, .PERCENT't, .OR_ASSIGN't, .NEQ't, .MUL_ASSIGN't, .MOD_ASSIGN't, .MINUS't, .LT't, .LPAREN't, .LEQ't, .LEFT_ASSIGN't, .LEFT't, .LBRACK't, .INC't, .HAT't, .GT't, .GEQ't, .EQEQ't, .EQ't, .DOT't, .DIV_ASSIGN't, .DEC't, .COMMA't, .BARBAR't, .BAR't, .AND_ASSIGN't, .ANDAND't, .AND't, .ADD_ASSIGN't]

/-- Coq `lookahead_set_94`. -/
def lookahead_set_94 : List terminal := [.RBRACK't, .QUESTION't, .COMMA't, .BARBAR't, .BAR't, .ANDAND't]

/-- Coq `lookahead_set_95`. -/
def lookahead_set_95 : List terminal := [.RBRACK't, .QUESTION't, .COMMA't, .BARBAR't, .ANDAND't]

/-- Coq `lookahead_set_96`. -/
def lookahead_set_96 : List terminal := [.RBRACK't, .QUESTION't, .COMMA't, .BARBAR't]

/-- Coq `lookahead_set_97`. -/
def lookahead_set_97 : List terminal := [.RBRACK't, .QUESTION't, .NEQ't, .LT't, .LEQ't, .HAT't, .GT't, .GEQ't, .EQEQ't, .COMMA't, .BARBAR't, .BAR't, .ANDAND't, .AND't]

/-- Coq `lookahead_set_98`. -/
def lookahead_set_98 : List terminal := [.RIGHT't, .RBRACK't, .QUESTION't, .NEQ't, .LT't, .LEQ't, .LEFT't, .HAT't, .GT't, .GEQ't, .EQEQ't, .COMMA't, .BARBAR't, .BAR't, .ANDAND't, .AND't]

/-- Coq `lookahead_set_99`. -/
def lookahead_set_99 : List terminal := [.XOR_ASSIGN't, .SUB_ASSIGN't, .STAR't, .SLASH't, .RIGHT_ASSIGN't, .RIGHT't, .RBRACK't, .QUESTION't, .PLUS't, .PERCENT't, .OR_ASSIGN't, .NEQ't, .MUL_ASSIGN't, .MOD_ASSIGN't, .MINUS't, .LT't, .LEQ't, .LEFT_ASSIGN't, .LEFT't, .HAT't, .GT't, .GEQ't, .EQEQ't, .EQ't, .DIV_ASSIGN't, .COMMA't, .BARBAR't, .BAR't, .AND_ASSIGN't, .ANDAND't, .AND't, .ADD_ASSIGN't]

/-- Coq `lookahead_set_100`. -/
def lookahead_set_100 : List terminal := [.VOLATILE't, .VOID't, .VAR_NAME't, .UNSIGNED't, .UNION't, .UNDERSCORE_BOOL't, .TYPEDEF_NAME't, .STRUCT't, .STAR't, .SIGNED't, .SHORT't, .SEMICOLON't, .RPAREN't, .RESTRICT't, .PACKED't, .LPAREN't, .LONG't, .LBRACK't, .INT't, .FLOAT16't, .FLOAT't, .ENUM't, .DOUBLE't, .CONST't, .COMMA't, .COLON't, .CHAR't, .ATTRIBUTE't, .ALIGNAS't]

/-- Coq `lookahead_set_101`. -/
def lookahead_set_101 : List terminal := [.VAR_NAME't, .STAR't, .SEMICOLON't, .RPAREN't, .LPAREN't, .LBRACK't, .COMMA't, .COLON't]

/-- Coq `lookahead_set_102`. -/
def lookahead_set_102 : List terminal := [.VOLATILE't, .VOID't, .UNSIGNED't, .UNION't, .UNDERSCORE_BOOL't, .TYPEDEF_NAME't, .STRUCT't, .STATIC_ASSERT't, .SIGNED't, .SHORT't, .RESTRICT't, .RBRACE't, .PACKED't, .LONG't, .INT't, .FLOAT16't, .FLOAT't, .ENUM't, .DOUBLE't, .CONST't, .CHAR't, .ATTRIBUTE't, .ALIGNAS't]

/-- Coq `lookahead_set_103`. -/
def lookahead_set_103 : List terminal := [.VOLATILE't, .VOID't, .VAR_NAME't, .UNSIGNED't, .UNION't, .UNDERSCORE_BOOL't, .TYPEDEF_NAME't, .STRUCT't, .STAR't, .SIGNED't, .SHORT't, .SEMICOLON't, .RESTRICT't, .PACKED't, .LPAREN't, .LONG't, .INT't, .FLOAT16't, .FLOAT't, .ENUM't, .DOUBLE't, .CONST't, .COLON't, .CHAR't, .ATTRIBUTE't, .ALIGNAS't]

/-- Coq `lookahead_set_104`. -/
def lookahead_set_104 : List terminal := [.VAR_NAME't, .STAR't, .SEMICOLON't, .LPAREN't, .COLON't]

/-- Coq `lookahead_set_105`. -/
def lookahead_set_105 : List terminal := [.SEMICOLON't, .COMMA't, .COLON't]

/-- Coq `lookahead_set_106`. -/
def lookahead_set_106 : List terminal := [.SEMICOLON't, .PACKED't, .COMMA't, .COLON't, .ATTRIBUTE't, .ALIGNAS't]

/-- Coq `lookahead_set_107`. -/
def lookahead_set_107 : List terminal := [.SEMICOLON't, .PACKED't, .LPAREN't, .LBRACK't, .COMMA't, .COLON't, .ATTRIBUTE't, .ALIGNAS't]

/-- Coq `lookahead_set_108`. -/
def lookahead_set_108 : List terminal := [.VAR_NAME't, .LPAREN't]

/-- Coq `lookahead_set_109`. -/
def lookahead_set_109 : List terminal := [.SEMICOLON't, .COMMA't]

/-- Coq `lookahead_set_110`. -/
def lookahead_set_110 : List terminal := [.VOLATILE't, .VOID't, .UNSIGNED't, .UNION't, .UNDERSCORE_BOOL't, .TYPEDEF_NAME't, .TYPEDEF't, .STRUCT't, .STATIC_ASSERT't, .STATIC't, .SIGNED't, .SHORT't, .SEMICOLON't, .RPAREN't, .RESTRICT't, .REGISTER't, .PACKED't, .NORETURN't, .LPAREN't, .LONG't, .LBRACK't, .LBRACE't, .INT't, .INLINE't, .FLOAT16't, .FLOAT't, .EXTERN't, .EQ't, .ENUM't, .DOUBLE't, .CONST't, .COMMA't, .COLON't, .CHAR't, .AUTO't, .ATTRIBUTE't, .ALIGNAS't]

/-- Coq `lookahead_set_111`. -/
def lookahead_set_111 : List terminal := [.VOLATILE't, .VAR_NAME't, .STAR't, .RPAREN't, .RESTRICT't, .PACKED't, .LPAREN't, .LBRACK't, .CONST't, .COMMA't, .COLON't, .ATTRIBUTE't, .ALIGNAS't]

/-- Coq `lookahead_set_112`. -/
def lookahead_set_112 : List terminal := [.VAR_NAME't, .RPAREN't, .LPAREN't, .LBRACK't, .COMMA't, .COLON't]

/-- Coq `lookahead_set_113`. -/
def lookahead_set_113 : List terminal := [.VOLATILE't, .VAR_NAME't, .TILDE't, .STRING_LITERAL't, .STATIC't, .STAR't, .SIZEOF't, .RPAREN't, .RESTRICT't, .RBRACK't, .PLUS't, .PACKED't, .MINUS't, .LPAREN't, .LBRACK't, .INC't, .GENERIC't, .DEC't, .CONSTANT't, .CONST't, .COMMA't, .COLON't, .BUILTIN_VA_ARG't, .BUILTIN_OFFSETOF't, .BANG't, .ATTRIBUTE't, .AND't, .ALIGNOF't, .ALIGNAS't]

/-- Coq `lookahead_set_114`. -/
def lookahead_set_114 : List terminal := [.RPAREN't, .PACKED't, .ATTRIBUTE't, .ALIGNAS't]

/-- Coq `lookahead_set_115`. -/
def lookahead_set_115 : List terminal := [.RPAREN't, .PACKED't, .LPAREN't, .LBRACK't, .ATTRIBUTE't, .ALIGNAS't]

/-- Coq `lookahead_set_116`. -/
def lookahead_set_116 : List terminal := [.VOLATILE't, .VOID't, .UNSIGNED't, .UNION't, .UNDERSCORE_BOOL't, .TYPEDEF_NAME't, .TYPEDEF't, .STRUCT't, .STATIC_ASSERT't, .STATIC't, .SIGNED't, .SHORT't, .SEMICOLON't, .RPAREN't, .RESTRICT't, .REGISTER't, .PACKED't, .NORETURN't, .LONG't, .LBRACE't, .INT't, .INLINE't, .FLOAT16't, .FLOAT't, .EXTERN't, .EQ't, .ENUM't, .DOUBLE't, .CONST't, .COMMA't, .COLON't, .CHAR't, .AUTO't, .ATTRIBUTE't, .ALIGNAS't]

/-- Coq `lookahead_set_117`. -/
def lookahead_set_117 : List terminal := [.VAR_NAME't, .STAR't, .RPAREN't, .LPAREN't, .LBRACK't, .COMMA't]

/-- Coq `lookahead_set_118`. -/
def lookahead_set_118 : List terminal := [.VOLATILE't, .VOID't, .VAR_NAME't, .UNSIGNED't, .UNION't, .UNDERSCORE_BOOL't, .TYPEDEF_NAME't, .TYPEDEF't, .STRUCT't, .STATIC't, .STAR't, .SIGNED't, .SHORT't, .RPAREN't, .RESTRICT't, .REGISTER't, .PACKED't, .NORETURN't, .LPAREN't, .LONG't, .LBRACK't, .INT't, .INLINE't, .FLOAT16't, .FLOAT't, .EXTERN't, .ENUM't, .DOUBLE't, .CONST't, .COMMA't, .CHAR't, .AUTO't, .ATTRIBUTE't, .ALIGNAS't]

/-- Coq `lookahead_set_119`. -/
def lookahead_set_119 : List terminal := [.VAR_NAME't, .STAR't, .SEMICOLON't, .RPAREN't, .LPAREN't, .LBRACK't, .COMMA't]

/-- Coq `lookahead_set_120`. -/
def lookahead_set_120 : List terminal := [.RPAREN't, .PACKED't, .COMMA't, .ATTRIBUTE't, .ALIGNAS't]

/-- Coq `lookahead_set_121`. -/
def lookahead_set_121 : List terminal := [.RPAREN't, .LPAREN't, .LBRACK't, .COMMA't]

/-- Coq `lookahead_set_122`. -/
def lookahead_set_122 : List terminal := [.RPAREN't, .PACKED't, .LPAREN't, .LBRACK't, .COMMA't, .ATTRIBUTE't, .ALIGNAS't]

/-- Coq `lookahead_set_123`. -/
def lookahead_set_123 : List terminal := [.VAR_NAME't, .RPAREN't, .LPAREN't, .LBRACK't, .COMMA't]

/-- Coq `lookahead_set_124`. -/
def lookahead_set_124 : List terminal := [.RPAREN't, .LPAREN't, .LBRACK't]

/-- Coq `lookahead_set_125`. -/
def lookahead_set_125 : List terminal := [.VAR_NAME't, .RPAREN't, .LPAREN't, .LBRACK't]

/-- Coq `lookahead_set_126`. -/
def lookahead_set_126 : List terminal := [.RPAREN't, .LPAREN't, .LBRACK't, .COMMA't, .COLON't]

/-- Coq `lookahead_set_127`. -/
def lookahead_set_127 : List terminal := [.RBRACK't, .QUESTION't, .HAT't, .BARBAR't, .BAR't, .ANDAND't, .AND't]

/-- Coq `lookahead_set_128`. -/
def lookahead_set_128 : List terminal := [.RIGHT't, .RBRACK't, .QUESTION't, .PLUS't, .NEQ't, .MINUS't, .LT't, .LEQ't, .LEFT't, .HAT't, .GT't, .GEQ't, .EQEQ't, .BARBAR't, .BAR't, .ANDAND't, .AND't]

/-- Coq `lookahead_set_129`. -/
def lookahead_set_129 : List terminal := [.RBRACK't]

/-- Coq `lookahead_set_130`. -/
def lookahead_set_130 : List terminal := [.VOLATILE't, .VAR_NAME't, .TILDE't, .STRING_LITERAL't, .STATIC't, .STAR't, .SIZEOF't, .RESTRICT't, .RBRACK't, .PLUS't, .PACKED't, .MINUS't, .LPAREN't, .INC't, .GENERIC't, .DEC't, .CONSTANT't, .CONST't, .BUILTIN_VA_ARG't, .BUILTIN_OFFSETOF't, .BANG't, .ATTRIBUTE't, .AND't, .ALIGNOF't, .ALIGNAS't]

/-- Coq `lookahead_set_131`. -/
def lookahead_set_131 : List terminal := [.STAR't, .SLASH't, .RIGHT't, .RBRACK't, .QUESTION't, .PLUS't, .PERCENT't, .NEQ't, .MINUS't, .LT't, .LEQ't, .LEFT't, .HAT't, .GT't, .GEQ't, .EQEQ't, .BARBAR't, .BAR't, .ANDAND't, .AND't]

/-- Coq `lookahead_set_132`. -/
def lookahead_set_132 : List terminal := [.RBRACK't, .QUESTION't, .NEQ't, .HAT't, .EQEQ't, .BARBAR't, .BAR't, .ANDAND't, .AND't]

/-- Coq `lookahead_set_133`. -/
def lookahead_set_133 : List terminal := [.RBRACK't, .QUESTION't, .HAT't, .BARBAR't, .BAR't, .ANDAND't]

/-- Coq `lookahead_set_134`. -/
def lookahead_set_134 : List terminal := [.XOR_ASSIGN't, .SUB_ASSIGN't, .STAR't, .SLASH't, .RIGHT_ASSIGN't, .RIGHT't, .RBRACK't, .QUESTION't, .PTR't, .PLUS't, .PERCENT't, .OR_ASSIGN't, .NEQ't, .MUL_ASSIGN't, .MOD_ASSIGN't, .MINUS't, .LT't, .LPAREN't, .LEQ't, .LEFT_ASSIGN't, .LEFT't, .LBRACK't, .INC't, .HAT't, .GT't, .GEQ't, .EQEQ't, .EQ't, .DOT't, .DIV_ASSIGN't, .DEC't, .BARBAR't, .BAR't, .AND_ASSIGN't, .ANDAND't, .AND't, .ADD_ASSIGN't]

/-- Coq `lookahead_set_135`. -/
def lookahead_set_135 : List terminal := [.RBRACK't, .QUESTION't, .BARBAR't, .BAR't, .ANDAND't]

/-- Coq `lookahead_set_136`. -/
def lookahead_set_136 : List terminal := [.RBRACK't, .QUESTION't, .BARBAR't, .ANDAND't]

/-- Coq `lookahead_set_137`. -/
def lookahead_set_137 : List terminal := [.RBRACK't, .QUESTION't, .BARBAR't]

/-- Coq `lookahead_set_138`. -/
def lookahead_set_138 : List terminal := [.RBRACK't, .QUESTION't, .NEQ't, .LT't, .LEQ't, .HAT't, .GT't, .GEQ't, .EQEQ't, .BARBAR't, .BAR't, .ANDAND't, .AND't]

/-- Coq `lookahead_set_139`. -/
def lookahead_set_139 : List terminal := [.RIGHT't, .RBRACK't, .QUESTION't, .NEQ't, .LT't, .LEQ't, .LEFT't, .HAT't, .GT't, .GEQ't, .EQEQ't, .BARBAR't, .BAR't, .ANDAND't, .AND't]

/-- Coq `lookahead_set_140`. -/
def lookahead_set_140 : List terminal := [.XOR_ASSIGN't, .SUB_ASSIGN't, .STAR't, .SLASH't, .RIGHT_ASSIGN't, .RIGHT't, .RBRACK't, .QUESTION't, .PLUS't, .PERCENT't, .OR_ASSIGN't, .NEQ't, .MUL_ASSIGN't, .MOD_ASSIGN't, .MINUS't, .LT't, .LEQ't, .LEFT_ASSIGN't, .LEFT't, .HAT't, .GT't, .GEQ't, .EQEQ't, .EQ't, .DIV_ASSIGN't, .BARBAR't, .BAR't, .AND_ASSIGN't, .ANDAND't, .AND't, .ADD_ASSIGN't]

/-- Coq `lookahead_set_141`. -/
def lookahead_set_141 : List terminal := [.VOLATILE't, .VAR_NAME't, .TILDE't, .STRING_LITERAL't, .STAR't, .SIZEOF't, .RESTRICT't, .PLUS't, .PACKED't, .MINUS't, .LPAREN't, .INC't, .GENERIC't, .DEC't, .CONSTANT't, .CONST't, .BUILTIN_VA_ARG't, .BUILTIN_OFFSETOF't, .BANG't, .ATTRIBUTE't, .AND't, .ALIGNOF't, .ALIGNAS't]

/-- Coq `lookahead_set_142`. -/
def lookahead_set_142 : List terminal := [.RPAREN't, .COMMA't, .COLON't]

/-- Coq `lookahead_set_143`. -/
def lookahead_set_143 : List terminal := [.SEMICOLON't, .RPAREN't, .PACKED't, .EQ't, .COMMA't, .COLON't, .ATTRIBUTE't, .ALIGNAS't]

/-- Coq `lookahead_set_144`. -/
def lookahead_set_144 : List terminal := [.SEMICOLON't, .RPAREN't, .EQ't, .COMMA't, .COLON't]

/-- Coq `lookahead_set_145`. -/
def lookahead_set_145 : List terminal := [.SEMICOLON't, .RPAREN't, .LBRACE't, .EQ't, .COMMA't, .COLON't]

/-- Coq `lookahead_set_146`. -/
def lookahead_set_146 : List terminal := [.SEMICOLON't, .RPAREN't, .PACKED't, .OTHER_NAME't, .LBRACE't, .EQ't, .COMMA't, .COLON't, .ATTRIBUTE't, .ALIGNAS't]

/-- Coq `lookahead_set_147`. -/
def lookahead_set_147 : List terminal := [.SEMICOLON't, .RPAREN't, .OTHER_NAME't, .LBRACE't, .EQ't, .COMMA't, .COLON't]

/-- Coq `lookahead_set_148`. -/
def lookahead_set_148 : List terminal := [.SEMICOLON't, .QUESTION't, .HAT't, .COMMA't, .BARBAR't, .BAR't, .ANDAND't, .AND't]

/-- Coq `lookahead_set_149`. -/
def lookahead_set_149 : List terminal := [.SEMICOLON't, .RIGHT't, .QUESTION't, .PLUS't, .NEQ't, .MINUS't, .LT't, .LEQ't, .LEFT't, .HAT't, .GT't, .GEQ't, .EQEQ't, .COMMA't, .BARBAR't, .BAR't, .ANDAND't, .AND't]

/-- Coq `lookahead_set_150`. -/
def lookahead_set_150 : List terminal := [.STAR't, .SLASH't, .SEMICOLON't, .RIGHT't, .QUESTION't, .PLUS't, .PERCENT't, .NEQ't, .MINUS't, .LT't, .LEQ't, .LEFT't, .HAT't, .GT't, .GEQ't, .EQEQ't, .COMMA't, .BARBAR't, .BAR't, .ANDAND't, .AND't]

/-- Coq `lookahead_set_151`. -/
def lookahead_set_151 : List terminal := [.SEMICOLON't, .QUESTION't, .NEQ't, .HAT't, .EQEQ't, .COMMA't, .BARBAR't, .BAR't, .ANDAND't, .AND't]

/-- Coq `lookahead_set_152`. -/
def lookahead_set_152 : List terminal := [.SEMICOLON't, .QUESTION't, .HAT't, .COMMA't, .BARBAR't, .BAR't, .ANDAND't]

/-- Coq `lookahead_set_153`. -/
def lookahead_set_153 : List terminal := [.STAR't, .SLASH't, .SEMICOLON't, .RIGHT't, .QUESTION't, .PTR't, .PLUS't, .PERCENT't, .NEQ't, .MINUS't, .LT't, .LPAREN't, .LEQ't, .LEFT't, .LBRACK't, .INC't, .HAT't, .GT't, .GEQ't, .EQEQ't, .DOT't, .DEC't, .COMMA't, .BARBAR't, .BAR't, .ANDAND't, .AND't]

/-- Coq `lookahead_set_154`. -/
def lookahead_set_154 : List terminal := [.SEMICOLON't, .QUESTION't, .COMMA't, .BARBAR't, .BAR't, .ANDAND't]

/-- Coq `lookahead_set_155`. -/
def lookahead_set_155 : List terminal := [.SEMICOLON't, .QUESTION't, .COMMA't, .BARBAR't, .ANDAND't]

/-- Coq `lookahead_set_156`. -/
def lookahead_set_156 : List terminal := [.SEMICOLON't, .QUESTION't, .COMMA't, .BARBAR't]

/-- Coq `lookahead_set_157`. -/
def lookahead_set_157 : List terminal := [.SEMICOLON't, .QUESTION't, .NEQ't, .LT't, .LEQ't, .HAT't, .GT't, .GEQ't, .EQEQ't, .COMMA't, .BARBAR't, .BAR't, .ANDAND't, .AND't]

/-- Coq `lookahead_set_158`. -/
def lookahead_set_158 : List terminal := [.SEMICOLON't, .RIGHT't, .QUESTION't, .NEQ't, .LT't, .LEQ't, .LEFT't, .HAT't, .GT't, .GEQ't, .EQEQ't, .COMMA't, .BARBAR't, .BAR't, .ANDAND't, .AND't]

/-- Coq `lookahead_set_159`. -/
def lookahead_set_159 : List terminal := [.SEMICOLON't, .RBRACK't, .RBRACE't, .COMMA't, .COLON't]

/-- Coq `lookahead_set_160`. -/
def lookahead_set_160 : List terminal := [.RBRACE't, .EQ't, .COMMA't]

/-- Coq `lookahead_set_161`. -/
def lookahead_set_161 : List terminal := [.RBRACE't, .COMMA't]

/-- Coq `lookahead_set_162`. -/
def lookahead_set_162 : List terminal := [.RBRACE't, .QUESTION't, .HAT't, .COMMA't, .BARBAR't, .BAR't, .ANDAND't, .AND't]

/-- Coq `lookahead_set_163`. -/
def lookahead_set_163 : List terminal := [.RIGHT't, .RBRACE't, .QUESTION't, .PLUS't, .NEQ't, .MINUS't, .LT't, .LEQ't, .LEFT't, .HAT't, .GT't, .GEQ't, .EQEQ't, .COMMA't, .BARBAR't, .BAR't, .ANDAND't, .AND't]

/-- Coq `lookahead_set_164`. -/
def lookahead_set_164 : List terminal := [.STAR't, .SLASH't, .RIGHT't, .RBRACE't, .QUESTION't, .PLUS't, .PERCENT't, .NEQ't, .MINUS't, .LT't, .LEQ't, .LEFT't, .HAT't, .GT't, .GEQ't, .EQEQ't, .COMMA't, .BARBAR't, .BAR't, .ANDAND't, .AND't]

/-- Coq `lookahead_set_165`. -/
def lookahead_set_165 : List terminal := [.RBRACE't, .QUESTION't, .NEQ't, .HAT't, .EQEQ't, .COMMA't, .BARBAR't, .BAR't, .ANDAND't, .AND't]

/-- Coq `lookahead_set_166`. -/
def lookahead_set_166 : List terminal := [.RBRACE't, .QUESTION't, .HAT't, .COMMA't, .BARBAR't, .BAR't, .ANDAND't]

/-- Coq `lookahead_set_167`. -/
def lookahead_set_167 : List terminal := [.STAR't, .SLASH't, .RIGHT't, .RBRACE't, .QUESTION't, .PTR't, .PLUS't, .PERCENT't, .NEQ't, .MINUS't, .LT't, .LPAREN't, .LEQ't, .LEFT't, .LBRACK't, .INC't, .HAT't, .GT't, .GEQ't, .EQEQ't, .DOT't, .DEC't, .COMMA't, .BARBAR't, .BAR't, .ANDAND't, .AND't]

/-- Coq `lookahead_set_168`. -/
def lookahead_set_168 : List terminal := [.RBRACE't, .QUESTION't, .COMMA't, .BARBAR't, .BAR't, .ANDAND't]

/-- Coq `lookahead_set_169`. -/
def lookahead_set_169 : List terminal := [.RBRACE't, .QUESTION't, .COMMA't, .BARBAR't, .ANDAND't]

/-- Coq `lookahead_set_170`. -/
def lookahead_set_170 : List terminal := [.RBRACE't, .QUESTION't, .COMMA't, .BARBAR't]

/-- Coq `lookahead_set_171`. -/
def lookahead_set_171 : List terminal := [.RBRACE't, .QUESTION't, .NEQ't, .LT't, .LEQ't, .HAT't, .GT't, .GEQ't, .EQEQ't, .COMMA't, .BARBAR't, .BAR't, .ANDAND't, .AND't]

/-- Coq `lookahead_set_172`. -/
def lookahead_set_172 : List terminal := [.RIGHT't, .RBRACE't, .QUESTION't, .NEQ't, .LT't, .LEQ't, .LEFT't, .HAT't, .GT't, .GEQ't, .EQEQ't, .COMMA't, .BARBAR't, .BAR't, .ANDAND't, .AND't]

/-- Coq `lookahead_set_173`. -/
def lookahead_set_173 : List terminal := [.RPAREN't, .LBRACK't, .DOT't]

/-- Coq `lookahead_set_174`. -/
def lookahead_set_174 : List terminal := [.RPAREN't, .LBRACK't, .EQ't, .DOT't]

/-- Coq `lookahead_set_175`. -/
def lookahead_set_175 : List terminal := [.STAR't, .SLASH't, .RIGHT't, .RBRACK't, .QUESTION't, .PTR't, .PLUS't, .PERCENT't, .NEQ't, .MINUS't, .LT't, .LPAREN't, .LEQ't, .LEFT't, .LBRACK't, .INC't, .HAT't, .GT't, .GEQ't, .EQEQ't, .DOT't, .DEC't, .BARBAR't, .BAR't, .ANDAND't, .AND't]

/-- Coq `lookahead_set_176`. -/
def lookahead_set_176 : List terminal := [.VOLATILE't, .VOID't, .UNSIGNED't, .UNION't, .UNDERSCORE_BOOL't, .TYPEDEF_NAME't, .STRUCT't, .STAR't, .SIGNED't, .SHORT't, .RESTRICT't, .PACKED't, .LPAREN't, .LONG't, .LBRACK't, .INT't, .FLOAT16't, .FLOAT't, .ENUM't, .DOUBLE't, .CONST't, .COLON't, .CHAR't, .ATTRIBUTE't, .ALIGNAS't]

/-- Coq `lookahead_set_177`. -/
def lookahead_set_177 : List terminal := [.STAR't, .LPAREN't, .LBRACK't, .COLON't]

/-- Coq `lookahead_set_178`. -/
def lookahead_set_178 : List terminal := [.COLON't]

/-- Coq `lookahead_set_179`. -/
def lookahead_set_179 : List terminal := [.VAR_NAME't, .TILDE't, .STRING_LITERAL't, .STAR't, .SIZEOF't, .PLUS't, .MINUS't, .LPAREN't, .LBRACE't, .INC't, .GENERIC't, .DEC't, .CONSTANT't, .BUILTIN_VA_ARG't, .BUILTIN_OFFSETOF't, .BANG't, .AND't, .ALIGNOF't]

/-- Coq `lookahead_set_180`. -/
def lookahead_set_180 : List terminal := [.LBRACK't, .EQ't, .DOT't]

/-- Coq `lookahead_set_181`. -/
def lookahead_set_181 : List terminal := [.XOR_ASSIGN't, .SUB_ASSIGN't, .STAR't, .SLASH't, .RIGHT_ASSIGN't, .RIGHT't, .RBRACE't, .QUESTION't, .PTR't, .PLUS't, .PERCENT't, .OR_ASSIGN't, .NEQ't, .MUL_ASSIGN't, .MOD_ASSIGN't, .MINUS't, .LT't, .LPAREN't, .LEQ't, .LEFT_ASSIGN't, .LEFT't, .LBRACK't, .INC't, .HAT't, .GT't, .GEQ't, .EQEQ't, .EQ't, .DOT't, .DIV_ASSIGN't, .DEC't, .COMMA't, .BARBAR't, .BAR't, .AND_ASSIGN't, .ANDAND't, .AND't, .ADD_ASSIGN't]

/-- Coq `lookahead_set_182`. -/
def lookahead_set_182 : List terminal := [.XOR_ASSIGN't, .SUB_ASSIGN't, .STAR't, .SLASH't, .RIGHT_ASSIGN't, .RIGHT't, .RBRACE't, .QUESTION't, .PLUS't, .PERCENT't, .OR_ASSIGN't, .NEQ't, .MUL_ASSIGN't, .MOD_ASSIGN't, .MINUS't, .LT't, .LEQ't, .LEFT_ASSIGN't, .LEFT't, .HAT't, .GT't, .GEQ't, .EQEQ't, .EQ't, .DIV_ASSIGN't, .COMMA't, .BARBAR't, .BAR't, .AND_ASSIGN't, .ANDAND't, .AND't, .ADD_ASSIGN't]

/-- Coq `lookahead_set_183`. -/
def lookahead_set_183 : List terminal := [.SEMICOLON't, .RBRACE't, .COMMA't]

/-- Coq `lookahead_set_184`. -/
def lookahead_set_184 : List terminal := [.SEMICOLON't, .LBRACE't, .EQ't, .COMMA't]

/-- Coq `lookahead_set_185`. -/
def lookahead_set_185 : List terminal := [.VOLATILE't, .VOID't, .UNSIGNED't, .UNION't, .UNDERSCORE_BOOL't, .TYPEDEF_NAME't, .TYPEDEF't, .STRUCT't, .STATIC_ASSERT't, .STATIC't, .SIGNED't, .SHORT't, .SEMICOLON't, .RESTRICT't, .REGISTER't, .PACKED't, .NORETURN't, .LONG't, .LBRACE't, .INT't, .INLINE't, .FLOAT16't, .FLOAT't, .EXTERN't, .EQ't, .ENUM't, .DOUBLE't, .CONST't, .COMMA't, .CHAR't, .AUTO't, .ATTRIBUTE't, .ALIGNAS't]

/-- Coq `lookahead_set_186`. -/
def lookahead_set_186 : List terminal := [.VOLATILE't, .VOID't, .UNSIGNED't, .UNION't, .UNDERSCORE_BOOL't, .TYPEDEF_NAME't, .TYPEDEF't, .STRUCT't, .STATIC_ASSERT't, .STATIC't, .SIGNED't, .SHORT't, .SEMICOLON't, .RESTRICT't, .REGISTER't, .PACKED't, .NORETURN't, .LPAREN't, .LONG't, .LBRACK't, .LBRACE't, .INT't, .INLINE't, .FLOAT16't, .FLOAT't, .EXTERN't, .EQ't, .ENUM't, .DOUBLE't, .CONST't, .COMMA't, .CHAR't, .AUTO't, .ATTRIBUTE't, .ALIGNAS't]

/-- Coq `lookahead_set_187`. -/
def lookahead_set_187 : List terminal := [.SEMICOLON't, .EQ't, .COMMA't]

/-- Coq `lookahead_set_188`. -/
def lookahead_set_188 : List terminal := [.SEMICOLON't, .PACKED't, .EQ't, .COMMA't, .ATTRIBUTE't, .ALIGNAS't]

/-- Coq `lookahead_set_189`. -/
def lookahead_set_189 : List terminal := [.SEMICOLON't, .PACKED't, .LPAREN't, .LBRACK't, .EQ't, .COMMA't, .ATTRIBUTE't, .ALIGNAS't]

/-- Coq `lookahead_set_190`. -/
def lookahead_set_190 : List terminal := [.XOR_ASSIGN't, .SUB_ASSIGN't, .STAR't, .SLASH't, .SEMICOLON't, .RIGHT_ASSIGN't, .RIGHT't, .QUESTION't, .PTR't, .PLUS't, .PERCENT't, .OR_ASSIGN't, .NEQ't, .MUL_ASSIGN't, .MOD_ASSIGN't, .MINUS't, .LT't, .LPAREN't, .LEQ't, .LEFT_ASSIGN't, .LEFT't, .LBRACK't, .INC't, .HAT't, .GT't, .GEQ't, .EQEQ't, .EQ't, .DOT't, .DIV_ASSIGN't, .DEC't, .COMMA't, .BARBAR't, .BAR't, .AND_ASSIGN't, .ANDAND't, .AND't, .ADD_ASSIGN't]

/-- Coq `lookahead_set_191`. -/
def lookahead_set_191 : List terminal := [.XOR_ASSIGN't, .SUB_ASSIGN't, .STAR't, .SLASH't, .SEMICOLON't, .RIGHT_ASSIGN't, .RIGHT't, .QUESTION't, .PLUS't, .PERCENT't, .OR_ASSIGN't, .NEQ't, .MUL_ASSIGN't, .MOD_ASSIGN't, .MINUS't, .LT't, .LEQ't, .LEFT_ASSIGN't, .LEFT't, .HAT't, .GT't, .GEQ't, .EQEQ't, .EQ't, .DIV_ASSIGN't, .COMMA't, .BARBAR't, .BAR't, .AND_ASSIGN't, .ANDAND't, .AND't, .ADD_ASSIGN't]

/-- Coq `lookahead_set_192`. -/
def lookahead_set_192 : List terminal := [.VOLATILE't, .VOID't, .UNSIGNED't, .UNION't, .UNDERSCORE_BOOL't, .TYPEDEF_NAME't, .TYPEDEF't, .STRUCT't, .STATIC't, .SIGNED't, .SHORT't, .SEMICOLON't, .RESTRICT't, .REGISTER't, .PACKED't, .NORETURN't, .LONG't, .LBRACE't, .INT't, .INLINE't, .FLOAT16't, .FLOAT't, .EXTERN't, .EQ't, .ENUM't, .DOUBLE't, .CONST't, .COMMA't, .CHAR't, .AUTO't, .ATTRIBUTE't, .ALIGNAS't]

/-- Coq `lookahead_set_193`. -/
def lookahead_set_193 : List terminal := [.VOLATILE't, .VOID't, .UNSIGNED't, .UNION't, .UNDERSCORE_BOOL't, .TYPEDEF_NAME't, .TYPEDEF't, .STRUCT't, .STATIC_ASSERT't, .STATIC't, .SIGNED't, .SHORT't, .RESTRICT't, .REGISTER't, .PACKED't, .NORETURN't, .LONG't, .LBRACE't, .INT't, .INLINE't, .FLOAT16't, .FLOAT't, .EXTERN't, .ENUM't, .DOUBLE't, .CONST't, .CHAR't, .AUTO't, .ATTRIBUTE't, .ALIGNAS't]

/-- Coq `lookahead_set_194`. -/
def lookahead_set_194 : List terminal := [.WHILE't, .VOLATILE't, .VOID't, .VAR_NAME't, .UNSIGNED't, .UNION't, .UNDERSCORE_BOOL't, .TYPEDEF_NAME't, .TYPEDEF't, .TILDE't, .SWITCH't, .STRUCT't, .STRING_LITERAL't, .STATIC_ASSERT't, .STATIC't, .STAR't, .SIZEOF't, .SIGNED't, .SHORT't, .SEMICOLON't, .RETURN't, .RESTRICT't, .REGISTER't, .RBRACE't, .PRAGMA't, .PLUS't, .PACKED't, .OTHER_NAME't, .NORETURN't, .MINUS't, .LPAREN't, .LONG't, .LBRACE't, .INT't, .INLINE't, .INC't, .IF_'t, .GOTO't, .GENERIC't, .FOR't, .FLOAT16't, .FLOAT't, .EXTERN't, .ENUM't, .DOUBLE't, .DO't, .DEFAULT't, .DEC't, .CONTINUE't, .CONSTANT't, .CONST't, .CHAR't, .CASE't, .BUILTIN_VA_ARG't, .BUILTIN_OFFSETOF't, .BREAK't, .BANG't, .AUTO't, .ATTRIBUTE't, .ASM't, .AND't, .ALIGNOF't, .ALIGNAS't]

/-- Coq `lookahead_set_195`. -/
def lookahead_set_195 : List terminal := [.WHILE't, .VOLATILE't, .VOID't, .VAR_NAME't, .UNSIGNED't, .UNION't, .UNDERSCORE_BOOL't, .TYPEDEF_NAME't, .TYPEDEF't, .TILDE't, .SWITCH't, .STRUCT't, .STRING_LITERAL't, .STATIC_ASSERT't, .STATIC't, .STAR't, .SIZEOF't, .SIGNED't, .SHORT't, .SEMICOLON't, .RETURN't, .RESTRICT't, .REGISTER't, .RBRACE't, .PRAGMA't, .PLUS't, .PACKED't, .OTHER_NAME't, .NORETURN't, .MINUS't, .LPAREN't, .LONG't, .LBRACE't, .INT't, .INLINE't, .INC't, .IF_'t, .GOTO't, .GENERIC't, .FOR't, .FLOAT16't, .FLOAT't, .EXTERN't, .EOF't, .ENUM't, .ELSE't, .DOUBLE't, .DO't, .DEFAULT't, .DEC't, .CONTINUE't, .CONSTANT't, .CONST't, .CHAR't, .CASE't, .BUILTIN_VA_ARG't, .BUILTIN_OFFSETOF't, .BREAK't, .BANG't, .AUTO't, .ATTRIBUTE't, .ASM't, .AND't, .ALIGNOF't, .ALIGNAS't]

/-- Coq `lookahead_set_196`. -/
def lookahead_set_196 : List terminal := [.WHILE't, .VOLATILE't, .VOID't, .VAR_NAME't, .UNSIGNED't, .UNION't, .UNDERSCORE_BOOL't, .TYPEDEF_NAME't, .TYPEDEF't, .TILDE't, .SWITCH't, .STRUCT't, .STRING_LITERAL't, .STATIC_ASSERT't, .STATIC't, .STAR't, .SIZEOF't, .SIGNED't, .SHORT't, .SEMICOLON't, .RETURN't, .RESTRICT't, .REGISTER't, .RBRACE't, .PRAGMA't, .PLUS't, .PACKED't, .OTHER_NAME't, .NORETURN't, .MINUS't, .LPAREN't, .LONG't, .LBRACE't, .INT't, .INLINE't, .INC't, .IF_'t, .GOTO't, .GENERIC't, .FOR't, .FLOAT16't, .FLOAT't, .EXTERN't, .ENUM't, .ELSE't, .DOUBLE't, .DO't, .DEFAULT't, .DEC't, .CONTINUE't, .CONSTANT't, .CONST't, .CHAR't, .CASE't, .BUILTIN_VA_ARG't, .BUILTIN_OFFSETOF't, .BREAK't, .BANG't, .AUTO't, .ATTRIBUTE't, .ASM't, .AND't, .ALIGNOF't, .ALIGNAS't]

/-- Coq `lookahead_set_197`. -/
def lookahead_set_197 : List terminal := [.ELSE't]

/-- Coq `lookahead_set_198`. -/
def lookahead_set_198 : List terminal := [.VAR_NAME't, .TILDE't, .STRING_LITERAL't, .STAR't, .SIZEOF't, .SEMICOLON't, .PLUS't, .MINUS't, .LPAREN't, .INC't, .GENERIC't, .DEC't, .CONSTANT't, .BUILTIN_VA_ARG't, .BUILTIN_OFFSETOF't, .BANG't, .AND't, .ALIGNOF't]

/-- Coq `lookahead_set_199`. -/
def lookahead_set_199 : List terminal := [.WHILE't]

/-- Coq `lookahead_set_200`. -/
def lookahead_set_200 : List terminal := [.QUESTION't, .HAT't, .COLON't, .BARBAR't, .BAR't, .ANDAND't, .AND't]

/-- Coq `lookahead_set_201`. -/
def lookahead_set_201 : List terminal := [.RIGHT't, .QUESTION't, .PLUS't, .NEQ't, .MINUS't, .LT't, .LEQ't, .LEFT't, .HAT't, .GT't, .GEQ't, .EQEQ't, .COLON't, .BARBAR't, .BAR't, .ANDAND't, .AND't]

/-- Coq `lookahead_set_202`. -/
def lookahead_set_202 : List terminal := [.STAR't, .SLASH't, .RIGHT't, .QUESTION't, .PLUS't, .PERCENT't, .NEQ't, .MINUS't, .LT't, .LEQ't, .LEFT't, .HAT't, .GT't, .GEQ't, .EQEQ't, .COLON't, .BARBAR't, .BAR't, .ANDAND't, .AND't]

/-- Coq `lookahead_set_203`. -/
def lookahead_set_203 : List terminal := [.QUESTION't, .NEQ't, .HAT't, .EQEQ't, .COLON't, .BARBAR't, .BAR't, .ANDAND't, .AND't]

/-- Coq `lookahead_set_204`. -/
def lookahead_set_204 : List terminal := [.QUESTION't, .HAT't, .COLON't, .BARBAR't, .BAR't, .ANDAND't]

/-- Coq `lookahead_set_205`. -/
def lookahead_set_205 : List terminal := [.STAR't, .SLASH't, .RIGHT't, .QUESTION't, .PTR't, .PLUS't, .PERCENT't, .NEQ't, .MINUS't, .LT't, .LPAREN't, .LEQ't, .LEFT't, .LBRACK't, .INC't, .HAT't, .GT't, .GEQ't, .EQEQ't, .DOT't, .DEC't, .COLON't, .BARBAR't, .BAR't, .ANDAND't, .AND't]

/-- Coq `lookahead_set_206`. -/
def lookahead_set_206 : List terminal := [.QUESTION't, .COLON't, .BARBAR't, .BAR't, .ANDAND't]

/-- Coq `lookahead_set_207`. -/
def lookahead_set_207 : List terminal := [.QUESTION't, .COLON't, .BARBAR't, .ANDAND't]

/-- Coq `lookahead_set_208`. -/
def lookahead_set_208 : List terminal := [.QUESTION't, .COLON't, .BARBAR't]

/-- Coq `lookahead_set_209`. -/
def lookahead_set_209 : List terminal := [.QUESTION't, .NEQ't, .LT't, .LEQ't, .HAT't, .GT't, .GEQ't, .EQEQ't, .COLON't, .BARBAR't, .BAR't, .ANDAND't, .AND't]

/-- Coq `lookahead_set_210`. -/
def lookahead_set_210 : List terminal := [.RIGHT't, .QUESTION't, .NEQ't, .LT't, .LEQ't, .LEFT't, .HAT't, .GT't, .GEQ't, .EQEQ't, .COLON't, .BARBAR't, .BAR't, .ANDAND't, .AND't]

/-- Coq `lookahead_set_211`. -/
def lookahead_set_211 : List terminal := [.LPAREN't]

/-- Coq `lookahead_set_212`. -/
def lookahead_set_212 : List terminal := [.STRING_LITERAL't]

/-- Coq `lookahead_set_213`. -/
def lookahead_set_213 : List terminal := [.RPAREN't, .COLON't]

/-- Coq `items_of_state_0`. -/
def items_of_state_0 : List (Item grammar) :=
  [⟨.Prod'attribute_specifier'0, 0, lookahead_set_1⟩,
   ⟨.Prod'attribute_specifier'1, 0, lookahead_set_1⟩,
   ⟨.Prod'attribute_specifier'2, 0, lookahead_set_1⟩,
   ⟨.Prod'attribute_specifier'3, 0, lookahead_set_1⟩,
   ⟨.Prod'declaration'0, 0, lookahead_set_2⟩,
   ⟨.Prod'declaration'1, 0, lookahead_set_2⟩,
   ⟨.Prod'declaration'2, 0, lookahead_set_2⟩,
   ⟨.Prod'declaration_specifiers'0, 0, lookahead_set_3⟩,
   ⟨.Prod'declaration_specifiers'1, 0, lookahead_set_3⟩,
   ⟨.Prod'declaration_specifiers'2, 0, lookahead_set_3⟩,
   ⟨.Prod'declaration_specifiers'3, 0, lookahead_set_3⟩,
   ⟨.Prod'declaration_specifiers'4, 0, lookahead_set_3⟩,
   ⟨.Prod'enum_specifier'0, 0, lookahead_set_4⟩,
   ⟨.Prod'enum_specifier'1, 0, lookahead_set_4⟩,
   ⟨.Prod'enum_specifier'2, 0, lookahead_set_4⟩,
   ⟨.Prod'enum_specifier'3, 0, lookahead_set_4⟩,
   ⟨.Prod'enum_specifier'4, 0, lookahead_set_4⟩,
   ⟨.Prod'external_declaration'0, 0, lookahead_set_2⟩,
   ⟨.Prod'external_declaration'1, 0, lookahead_set_2⟩,
   ⟨.Prod'external_declaration'2, 0, lookahead_set_2⟩,
   ⟨.Prod'function_definition'0, 0, lookahead_set_2⟩,
   ⟨.Prod'function_definition'1, 0, lookahead_set_2⟩,
   ⟨.Prod'function_specifier'0, 0, lookahead_set_1⟩,
   ⟨.Prod'function_specifier'1, 0, lookahead_set_1⟩,
   ⟨.Prod'static_assert_declaration'0, 0, lookahead_set_2⟩,
   ⟨.Prod'storage_class_specifier'0, 0, lookahead_set_1⟩,
   ⟨.Prod'storage_class_specifier'1, 0, lookahead_set_1⟩,
   ⟨.Prod'storage_class_specifier'2, 0, lookahead_set_1⟩,
   ⟨.Prod'storage_class_specifier'3, 0, lookahead_set_1⟩,
   ⟨.Prod'storage_class_specifier'4, 0, lookahead_set_1⟩,
   ⟨.Prod'struct_or_union'0, 0, lookahead_set_5⟩,
   ⟨.Prod'struct_or_union'1, 0, lookahead_set_5⟩,
   ⟨.Prod'struct_or_union_specifier'0, 0, lookahead_set_4⟩,
   ⟨.Prod'struct_or_union_specifier'1, 0, lookahead_set_4⟩,
   ⟨.Prod'struct_or_union_specifier'2, 0, lookahead_set_4⟩,
   ⟨.Prod'translation_unit'0, 0, lookahead_set_2⟩,
   ⟨.Prod'translation_unit'1, 0, lookahead_set_2⟩,
   ⟨.Prod'translation_unit'2, 0, lookahead_set_2⟩,
   ⟨.Prod'translation_unit'3, 0, lookahead_set_2⟩,
   ⟨.Prod'translation_unit_file'0, 0, lookahead_set_6⟩,
   ⟨.Prod'translation_unit_file'1, 0, lookahead_set_6⟩,
   ⟨.Prod'type_qualifier_noattr'0, 0, lookahead_set_1⟩,
   ⟨.Prod'type_qualifier_noattr'1, 0, lookahead_set_1⟩,
   ⟨.Prod'type_qualifier_noattr'2, 0, lookahead_set_1⟩,
   ⟨.Prod'type_specifier'0, 0, lookahead_set_4⟩,
   ⟨.Prod'type_specifier'1, 0, lookahead_set_4⟩,
   ⟨.Prod'type_specifier'2, 0, lookahead_set_4⟩,
   ⟨.Prod'type_specifier'3, 0, lookahead_set_4⟩,
   ⟨.Prod'type_specifier'4, 0, lookahead_set_4⟩,
   ⟨.Prod'type_specifier'5, 0, lookahead_set_4⟩,
   ⟨.Prod'type_specifier'6, 0, lookahead_set_4⟩,
   ⟨.Prod'type_specifier'7, 0, lookahead_set_4⟩,
   ⟨.Prod'type_specifier'8, 0, lookahead_set_4⟩,
   ⟨.Prod'type_specifier'9, 0, lookahead_set_4⟩,
   ⟨.Prod'type_specifier'10, 0, lookahead_set_4⟩,
   ⟨.Prod'type_specifier'11, 0, lookahead_set_4⟩,
   ⟨.Prod'type_specifier'12, 0, lookahead_set_4⟩,
   ⟨.Prod'type_specifier'13, 0, lookahead_set_4⟩]

/-- Coq `items_of_state_1`. -/
def items_of_state_1 : List (Item grammar) :=
  [⟨.Prod'type_qualifier_noattr'2, 1, lookahead_set_7⟩]

/-- Coq `items_of_state_2`. -/
def items_of_state_2 : List (Item grammar) :=
  [⟨.Prod'type_specifier'0, 1, lookahead_set_8⟩]

/-- Coq `items_of_state_3`. -/
def items_of_state_3 : List (Item grammar) :=
  [⟨.Prod'type_specifier'9, 1, lookahead_set_8⟩]

/-- Coq `items_of_state_4`. -/
def items_of_state_4 : List (Item grammar) :=
  [⟨.Prod'struct_or_union'1, 1, lookahead_set_5⟩]

/-- Coq `items_of_state_5`. -/
def items_of_state_5 : List (Item grammar) :=
  [⟨.Prod'type_specifier'10, 1, lookahead_set_8⟩]

/-- Coq `items_of_state_6`. -/
def items_of_state_6 : List (Item grammar) :=
  [⟨.Prod'type_specifier'13, 1, lookahead_set_8⟩]

/-- Coq `items_of_state_7`. -/
def items_of_state_7 : List (Item grammar) :=
  [⟨.Prod'storage_class_specifier'0, 1, lookahead_set_9⟩]

/-- Coq `items_of_state_8`. -/
def items_of_state_8 : List (Item grammar) :=
  [⟨.Prod'struct_or_union'0, 1, lookahead_set_5⟩]

/-- Coq `items_of_state_9`. -/
def items_of_state_9 : List (Item grammar) :=
  [⟨.Prod'static_assert_declaration'0, 1, lookahead_set_10⟩]

/-- Coq `items_of_state_10`. -/
def items_of_state_10 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_11⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_11⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_12⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_12⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_12⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_13⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_13⟩,
   ⟨.Prod'conditional_expression'0, 0, lookahead_set_14⟩,
   ⟨.Prod'conditional_expression'1, 0, lookahead_set_14⟩,
   ⟨.Prod'constant_expression'0, 0, lookahead_set_14⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_15⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_15⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_15⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_16⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_16⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_17⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_18⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_18⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_19⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_19⟩,
   ⟨.Prod'logical_OR_expression'0, 0, lookahead_set_20⟩,
   ⟨.Prod'logical_OR_expression'1, 0, lookahead_set_20⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_13⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_13⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_13⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_13⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_17⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_17⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_17⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_17⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_17⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_17⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_17⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_17⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_17⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_17⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_17⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_17⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_17⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_17⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_17⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_17⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_17⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_17⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_21⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_21⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_21⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_21⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_21⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_22⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_22⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_22⟩,
   ⟨.Prod'static_assert_declaration'0, 2, lookahead_set_10⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_13⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_13⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_13⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_13⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_13⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_13⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_13⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_11`. -/
def items_of_state_11 : List (Item grammar) :=
  [⟨.Prod'primary_expression'0, 1, lookahead_set_24⟩]

/-- Coq `items_of_state_12`. -/
def items_of_state_12 : List (Item grammar) :=
  [⟨.Prod'unary_operator'4, 1, lookahead_set_23⟩]

/-- Coq `items_of_state_13`. -/
def items_of_state_13 : List (Item grammar) :=
  [⟨.Prod'primary_expression'2, 1, lookahead_set_24⟩]

/-- Coq `items_of_state_14`. -/
def items_of_state_14 : List (Item grammar) :=
  [⟨.Prod'unary_operator'1, 1, lookahead_set_23⟩]

/-- Coq `items_of_state_15`. -/
def items_of_state_15 : List (Item grammar) :=
  [⟨.Prod'generic_selection'0, 0, lookahead_set_24⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_24⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_24⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_24⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_24⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_24⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_24⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_24⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_24⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_24⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_24⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_24⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_24⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_24⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_24⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_24⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_24⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_24⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_24⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_25⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_25⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_25⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_25⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_25⟩,
   ⟨.Prod'unary_expression'4, 1, lookahead_set_25⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_25⟩,
   ⟨.Prod'unary_expression'5, 1, lookahead_set_25⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_25⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_16`. -/
def items_of_state_16 : List (Item grammar) :=
  [⟨.Prod'unary_operator'2, 1, lookahead_set_23⟩]

/-- Coq `items_of_state_17`. -/
def items_of_state_17 : List (Item grammar) :=
  [⟨.Prod'unary_operator'3, 1, lookahead_set_23⟩]

/-- Coq `items_of_state_18`. -/
def items_of_state_18 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_26⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_26⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_27⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_27⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_27⟩,
   ⟨.Prod'assignment_expression'0, 0, lookahead_set_28⟩,
   ⟨.Prod'assignment_expression'1, 0, lookahead_set_28⟩,
   ⟨.Prod'attribute_specifier'0, 0, lookahead_set_29⟩,
   ⟨.Prod'attribute_specifier'1, 0, lookahead_set_29⟩,
   ⟨.Prod'attribute_specifier'2, 0, lookahead_set_29⟩,
   ⟨.Prod'attribute_specifier'3, 0, lookahead_set_29⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_30⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_30⟩,
   ⟨.Prod'conditional_expression'0, 0, lookahead_set_28⟩,
   ⟨.Prod'conditional_expression'1, 0, lookahead_set_28⟩,
   ⟨.Prod'enum_specifier'0, 0, lookahead_set_29⟩,
   ⟨.Prod'enum_specifier'1, 0, lookahead_set_29⟩,
   ⟨.Prod'enum_specifier'2, 0, lookahead_set_29⟩,
   ⟨.Prod'enum_specifier'3, 0, lookahead_set_29⟩,
   ⟨.Prod'enum_specifier'4, 0, lookahead_set_29⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_31⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_31⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_31⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_32⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_32⟩,
   ⟨.Prod'expression'0, 0, lookahead_set_28⟩,
   ⟨.Prod'expression'1, 0, lookahead_set_28⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_33⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_34⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_34⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_35⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_35⟩,
   ⟨.Prod'logical_OR_expression'0, 0, lookahead_set_36⟩,
   ⟨.Prod'logical_OR_expression'1, 0, lookahead_set_36⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_30⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_30⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_30⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_30⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'9, 1, lookahead_set_24⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'10, 1, lookahead_set_24⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'3, 1, lookahead_set_24⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_33⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_37⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_38⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_38⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_38⟩,
   ⟨.Prod'specifier_qualifier_list'0, 0, lookahead_set_39⟩,
   ⟨.Prod'specifier_qualifier_list'1, 0, lookahead_set_39⟩,
   ⟨.Prod'specifier_qualifier_list'2, 0, lookahead_set_39⟩,
   ⟨.Prod'specifier_qualifier_list'3, 0, lookahead_set_39⟩,
   ⟨.Prod'struct_or_union'0, 0, lookahead_set_5⟩,
   ⟨.Prod'struct_or_union'1, 0, lookahead_set_5⟩,
   ⟨.Prod'struct_or_union_specifier'0, 0, lookahead_set_29⟩,
   ⟨.Prod'struct_or_union_specifier'1, 0, lookahead_set_29⟩,
   ⟨.Prod'struct_or_union_specifier'2, 0, lookahead_set_29⟩,
   ⟨.Prod'type_name'0, 0, lookahead_set_40⟩,
   ⟨.Prod'type_name'1, 0, lookahead_set_40⟩,
   ⟨.Prod'type_qualifier'0, 0, lookahead_set_29⟩,
   ⟨.Prod'type_qualifier'1, 0, lookahead_set_29⟩,
   ⟨.Prod'type_qualifier_noattr'0, 0, lookahead_set_29⟩,
   ⟨.Prod'type_qualifier_noattr'1, 0, lookahead_set_29⟩,
   ⟨.Prod'type_qualifier_noattr'2, 0, lookahead_set_29⟩,
   ⟨.Prod'type_specifier'0, 0, lookahead_set_29⟩,
   ⟨.Prod'type_specifier'1, 0, lookahead_set_29⟩,
   ⟨.Prod'type_specifier'2, 0, lookahead_set_29⟩,
   ⟨.Prod'type_specifier'3, 0, lookahead_set_29⟩,
   ⟨.Prod'type_specifier'4, 0, lookahead_set_29⟩,
   ⟨.Prod'type_specifier'5, 0, lookahead_set_29⟩,
   ⟨.Prod'type_specifier'6, 0, lookahead_set_29⟩,
   ⟨.Prod'type_specifier'7, 0, lookahead_set_29⟩,
   ⟨.Prod'type_specifier'8, 0, lookahead_set_29⟩,
   ⟨.Prod'type_specifier'9, 0, lookahead_set_29⟩,
   ⟨.Prod'type_specifier'10, 0, lookahead_set_29⟩,
   ⟨.Prod'type_specifier'11, 0, lookahead_set_29⟩,
   ⟨.Prod'type_specifier'12, 0, lookahead_set_29⟩,
   ⟨.Prod'type_specifier'13, 0, lookahead_set_29⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'5, 2, lookahead_set_25⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_19`. -/
def items_of_state_19 : List (Item grammar) :=
  [⟨.Prod'type_specifier'8, 1, lookahead_set_8⟩]

/-- Coq `items_of_state_20`. -/
def items_of_state_20 : List (Item grammar) :=
  [⟨.Prod'type_specifier'2, 1, lookahead_set_8⟩]

/-- Coq `items_of_state_21`. -/
def items_of_state_21 : List (Item grammar) :=
  [⟨.Prod'type_qualifier_noattr'1, 1, lookahead_set_7⟩]

/-- Coq `items_of_state_22`. -/
def items_of_state_22 : List (Item grammar) :=
  [⟨.Prod'attribute_specifier'1, 1, lookahead_set_42⟩]

/-- Coq `items_of_state_23`. -/
def items_of_state_23 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_26⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_26⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_27⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_27⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_27⟩,
   ⟨.Prod'argument_expression_list'0, 0, lookahead_set_28⟩,
   ⟨.Prod'argument_expression_list'1, 0, lookahead_set_28⟩,
   ⟨.Prod'assignment_expression'0, 0, lookahead_set_28⟩,
   ⟨.Prod'assignment_expression'1, 0, lookahead_set_28⟩,
   ⟨.Prod'attribute_specifier'1, 2, lookahead_set_42⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_30⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_30⟩,
   ⟨.Prod'conditional_expression'0, 0, lookahead_set_28⟩,
   ⟨.Prod'conditional_expression'1, 0, lookahead_set_28⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_31⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_31⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_31⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_32⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_32⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_33⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_34⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_34⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_35⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_35⟩,
   ⟨.Prod'logical_OR_expression'0, 0, lookahead_set_36⟩,
   ⟨.Prod'logical_OR_expression'1, 0, lookahead_set_36⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_30⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_30⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_30⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_30⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_33⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_37⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_38⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_38⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_38⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_24`. -/
def items_of_state_24 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_26⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_26⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_27⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_27⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_27⟩,
   ⟨.Prod'assignment_expression'0, 0, lookahead_set_28⟩,
   ⟨.Prod'assignment_expression'1, 0, lookahead_set_28⟩,
   ⟨.Prod'attribute_specifier'0, 0, lookahead_set_29⟩,
   ⟨.Prod'attribute_specifier'1, 0, lookahead_set_29⟩,
   ⟨.Prod'attribute_specifier'2, 0, lookahead_set_29⟩,
   ⟨.Prod'attribute_specifier'3, 0, lookahead_set_29⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_30⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_30⟩,
   ⟨.Prod'cast_expression'1, 1, lookahead_set_25⟩,
   ⟨.Prod'conditional_expression'0, 0, lookahead_set_28⟩,
   ⟨.Prod'conditional_expression'1, 0, lookahead_set_28⟩,
   ⟨.Prod'enum_specifier'0, 0, lookahead_set_29⟩,
   ⟨.Prod'enum_specifier'1, 0, lookahead_set_29⟩,
   ⟨.Prod'enum_specifier'2, 0, lookahead_set_29⟩,
   ⟨.Prod'enum_specifier'3, 0, lookahead_set_29⟩,
   ⟨.Prod'enum_specifier'4, 0, lookahead_set_29⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_31⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_31⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_31⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_32⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_32⟩,
   ⟨.Prod'expression'0, 0, lookahead_set_28⟩,
   ⟨.Prod'expression'1, 0, lookahead_set_28⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_33⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_34⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_34⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_35⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_35⟩,
   ⟨.Prod'logical_OR_expression'0, 0, lookahead_set_36⟩,
   ⟨.Prod'logical_OR_expression'1, 0, lookahead_set_36⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_30⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_30⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_30⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_30⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'9, 1, lookahead_set_24⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'10, 1, lookahead_set_24⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'3, 1, lookahead_set_24⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_33⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_37⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_38⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_38⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_38⟩,
   ⟨.Prod'specifier_qualifier_list'0, 0, lookahead_set_39⟩,
   ⟨.Prod'specifier_qualifier_list'1, 0, lookahead_set_39⟩,
   ⟨.Prod'specifier_qualifier_list'2, 0, lookahead_set_39⟩,
   ⟨.Prod'specifier_qualifier_list'3, 0, lookahead_set_39⟩,
   ⟨.Prod'struct_or_union'0, 0, lookahead_set_5⟩,
   ⟨.Prod'struct_or_union'1, 0, lookahead_set_5⟩,
   ⟨.Prod'struct_or_union_specifier'0, 0, lookahead_set_29⟩,
   ⟨.Prod'struct_or_union_specifier'1, 0, lookahead_set_29⟩,
   ⟨.Prod'struct_or_union_specifier'2, 0, lookahead_set_29⟩,
   ⟨.Prod'type_name'0, 0, lookahead_set_40⟩,
   ⟨.Prod'type_name'1, 0, lookahead_set_40⟩,
   ⟨.Prod'type_qualifier'0, 0, lookahead_set_29⟩,
   ⟨.Prod'type_qualifier'1, 0, lookahead_set_29⟩,
   ⟨.Prod'type_qualifier_noattr'0, 0, lookahead_set_29⟩,
   ⟨.Prod'type_qualifier_noattr'1, 0, lookahead_set_29⟩,
   ⟨.Prod'type_qualifier_noattr'2, 0, lookahead_set_29⟩,
   ⟨.Prod'type_specifier'0, 0, lookahead_set_29⟩,
   ⟨.Prod'type_specifier'1, 0, lookahead_set_29⟩,
   ⟨.Prod'type_specifier'2, 0, lookahead_set_29⟩,
   ⟨.Prod'type_specifier'3, 0, lookahead_set_29⟩,
   ⟨.Prod'type_specifier'4, 0, lookahead_set_29⟩,
   ⟨.Prod'type_specifier'5, 0, lookahead_set_29⟩,
   ⟨.Prod'type_specifier'6, 0, lookahead_set_29⟩,
   ⟨.Prod'type_specifier'7, 0, lookahead_set_29⟩,
   ⟨.Prod'type_specifier'8, 0, lookahead_set_29⟩,
   ⟨.Prod'type_specifier'9, 0, lookahead_set_29⟩,
   ⟨.Prod'type_specifier'10, 0, lookahead_set_29⟩,
   ⟨.Prod'type_specifier'11, 0, lookahead_set_29⟩,
   ⟨.Prod'type_specifier'12, 0, lookahead_set_29⟩,
   ⟨.Prod'type_specifier'13, 0, lookahead_set_29⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_25`. -/
def items_of_state_25 : List (Item grammar) :=
  [⟨.Prod'type_specifier'4, 1, lookahead_set_8⟩]

/-- Coq `items_of_state_26`. -/
def items_of_state_26 : List (Item grammar) :=
  [⟨.Prod'type_specifier'3, 1, lookahead_set_8⟩]

/-- Coq `items_of_state_27`. -/
def items_of_state_27 : List (Item grammar) :=
  [⟨.Prod'generic_selection'0, 0, lookahead_set_24⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_24⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_24⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_24⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_24⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_24⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_24⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_24⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_24⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_24⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_24⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_24⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_24⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_24⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_24⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_24⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_24⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_24⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_24⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_25⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_25⟩,
   ⟨.Prod'unary_expression'1, 1, lookahead_set_25⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_25⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_25⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_25⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_25⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_25⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_28`. -/
def items_of_state_28 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_26⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_26⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_27⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_27⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_27⟩,
   ⟨.Prod'assignment_expression'0, 0, lookahead_set_28⟩,
   ⟨.Prod'assignment_expression'1, 0, lookahead_set_28⟩,
   ⟨.Prod'attribute_specifier'0, 0, lookahead_set_29⟩,
   ⟨.Prod'attribute_specifier'1, 0, lookahead_set_29⟩,
   ⟨.Prod'attribute_specifier'2, 0, lookahead_set_29⟩,
   ⟨.Prod'attribute_specifier'3, 0, lookahead_set_29⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_30⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_30⟩,
   ⟨.Prod'conditional_expression'0, 0, lookahead_set_28⟩,
   ⟨.Prod'conditional_expression'1, 0, lookahead_set_28⟩,
   ⟨.Prod'enum_specifier'0, 0, lookahead_set_29⟩,
   ⟨.Prod'enum_specifier'1, 0, lookahead_set_29⟩,
   ⟨.Prod'enum_specifier'2, 0, lookahead_set_29⟩,
   ⟨.Prod'enum_specifier'3, 0, lookahead_set_29⟩,
   ⟨.Prod'enum_specifier'4, 0, lookahead_set_29⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_31⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_31⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_31⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_32⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_32⟩,
   ⟨.Prod'expression'0, 0, lookahead_set_28⟩,
   ⟨.Prod'expression'1, 0, lookahead_set_28⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_33⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_34⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_34⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_35⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_35⟩,
   ⟨.Prod'logical_OR_expression'0, 0, lookahead_set_36⟩,
   ⟨.Prod'logical_OR_expression'1, 0, lookahead_set_36⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_30⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_30⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_30⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_30⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'9, 1, lookahead_set_24⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'10, 1, lookahead_set_24⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'3, 1, lookahead_set_24⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_33⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_37⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_38⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_38⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_38⟩,
   ⟨.Prod'specifier_qualifier_list'0, 0, lookahead_set_39⟩,
   ⟨.Prod'specifier_qualifier_list'1, 0, lookahead_set_39⟩,
   ⟨.Prod'specifier_qualifier_list'2, 0, lookahead_set_39⟩,
   ⟨.Prod'specifier_qualifier_list'3, 0, lookahead_set_39⟩,
   ⟨.Prod'struct_or_union'0, 0, lookahead_set_5⟩,
   ⟨.Prod'struct_or_union'1, 0, lookahead_set_5⟩,
   ⟨.Prod'struct_or_union_specifier'0, 0, lookahead_set_29⟩,
   ⟨.Prod'struct_or_union_specifier'1, 0, lookahead_set_29⟩,
   ⟨.Prod'struct_or_union_specifier'2, 0, lookahead_set_29⟩,
   ⟨.Prod'type_name'0, 0, lookahead_set_40⟩,
   ⟨.Prod'type_name'1, 0, lookahead_set_40⟩,
   ⟨.Prod'type_qualifier'0, 0, lookahead_set_29⟩,
   ⟨.Prod'type_qualifier'1, 0, lookahead_set_29⟩,
   ⟨.Prod'type_qualifier_noattr'0, 0, lookahead_set_29⟩,
   ⟨.Prod'type_qualifier_noattr'1, 0, lookahead_set_29⟩,
   ⟨.Prod'type_qualifier_noattr'2, 0, lookahead_set_29⟩,
   ⟨.Prod'type_specifier'0, 0, lookahead_set_29⟩,
   ⟨.Prod'type_specifier'1, 0, lookahead_set_29⟩,
   ⟨.Prod'type_specifier'2, 0, lookahead_set_29⟩,
   ⟨.Prod'type_specifier'3, 0, lookahead_set_29⟩,
   ⟨.Prod'type_specifier'4, 0, lookahead_set_29⟩,
   ⟨.Prod'type_specifier'5, 0, lookahead_set_29⟩,
   ⟨.Prod'type_specifier'6, 0, lookahead_set_29⟩,
   ⟨.Prod'type_specifier'7, 0, lookahead_set_29⟩,
   ⟨.Prod'type_specifier'8, 0, lookahead_set_29⟩,
   ⟨.Prod'type_specifier'9, 0, lookahead_set_29⟩,
   ⟨.Prod'type_specifier'10, 0, lookahead_set_29⟩,
   ⟨.Prod'type_specifier'11, 0, lookahead_set_29⟩,
   ⟨.Prod'type_specifier'12, 0, lookahead_set_29⟩,
   ⟨.Prod'type_specifier'13, 0, lookahead_set_29⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_29`. -/
def items_of_state_29 : List (Item grammar) :=
  [⟨.Prod'generic_selection'0, 1, lookahead_set_24⟩]

/-- Coq `items_of_state_30`. -/
def items_of_state_30 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_11⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_11⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_12⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_12⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_12⟩,
   ⟨.Prod'assignment_expression'0, 0, lookahead_set_14⟩,
   ⟨.Prod'assignment_expression'1, 0, lookahead_set_14⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_13⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_13⟩,
   ⟨.Prod'conditional_expression'0, 0, lookahead_set_14⟩,
   ⟨.Prod'conditional_expression'1, 0, lookahead_set_14⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_15⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_15⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_15⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_16⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_16⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_43⟩,
   ⟨.Prod'generic_selection'0, 2, lookahead_set_24⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_18⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_18⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_19⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_19⟩,
   ⟨.Prod'logical_OR_expression'0, 0, lookahead_set_20⟩,
   ⟨.Prod'logical_OR_expression'1, 0, lookahead_set_20⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_13⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_13⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_13⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_13⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_43⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_43⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_43⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_43⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_43⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_43⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_43⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_43⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_43⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_43⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_43⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_43⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_43⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_43⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_43⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_43⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_43⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_43⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_21⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_21⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_21⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_21⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_21⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_22⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_22⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_22⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_44⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_44⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_44⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_44⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_44⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_44⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_44⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_31`. -/
def items_of_state_31 : List (Item grammar) :=
  [⟨.Prod'generic_selection'0, 0, lookahead_set_24⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_24⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_24⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_24⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_24⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_24⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_24⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_24⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_24⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_24⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_24⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_24⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_24⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_24⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_24⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_24⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_24⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_24⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_24⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_25⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_25⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_25⟩,
   ⟨.Prod'unary_expression'2, 1, lookahead_set_25⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_25⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_25⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_25⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_25⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_32`. -/
def items_of_state_32 : List (Item grammar) :=
  [⟨.Prod'primary_expression'1, 1, lookahead_set_24⟩]

/-- Coq `items_of_state_33`. -/
def items_of_state_33 : List (Item grammar) :=
  [⟨.Prod'postfix_expression'4, 1, lookahead_set_24⟩]

/-- Coq `items_of_state_34`. -/
def items_of_state_34 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_11⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_11⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_12⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_12⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_12⟩,
   ⟨.Prod'assignment_expression'0, 0, lookahead_set_14⟩,
   ⟨.Prod'assignment_expression'1, 0, lookahead_set_14⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_13⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_13⟩,
   ⟨.Prod'conditional_expression'0, 0, lookahead_set_14⟩,
   ⟨.Prod'conditional_expression'1, 0, lookahead_set_14⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_15⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_15⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_15⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_16⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_16⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_43⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_18⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_18⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_19⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_19⟩,
   ⟨.Prod'logical_OR_expression'0, 0, lookahead_set_20⟩,
   ⟨.Prod'logical_OR_expression'1, 0, lookahead_set_20⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_13⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_13⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_13⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_13⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_43⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_43⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_43⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_43⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_43⟩,
   ⟨.Prod'postfix_expression'4, 2, lookahead_set_24⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_43⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_43⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_43⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_43⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_43⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_43⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_43⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_43⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_43⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_43⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_43⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_43⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_43⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_21⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_21⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_21⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_21⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_21⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_22⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_22⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_22⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_44⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_44⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_44⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_44⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_44⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_44⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_44⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_35`. -/
def items_of_state_35 : List (Item grammar) :=
  [⟨.Prod'postfix_expression'11, 1, lookahead_set_24⟩,
   ⟨.Prod'postfix_expression'12, 1, lookahead_set_24⟩]

/-- Coq `items_of_state_36`. -/
def items_of_state_36 : List (Item grammar) :=
  [⟨.Prod'attribute_specifier'0, 0, lookahead_set_45⟩,
   ⟨.Prod'attribute_specifier'1, 0, lookahead_set_45⟩,
   ⟨.Prod'attribute_specifier'2, 0, lookahead_set_45⟩,
   ⟨.Prod'attribute_specifier'3, 0, lookahead_set_45⟩,
   ⟨.Prod'enum_specifier'0, 0, lookahead_set_45⟩,
   ⟨.Prod'enum_specifier'1, 0, lookahead_set_45⟩,
   ⟨.Prod'enum_specifier'2, 0, lookahead_set_45⟩,
   ⟨.Prod'enum_specifier'3, 0, lookahead_set_45⟩,
   ⟨.Prod'enum_specifier'4, 0, lookahead_set_45⟩,
   ⟨.Prod'postfix_expression'11, 2, lookahead_set_24⟩,
   ⟨.Prod'postfix_expression'12, 2, lookahead_set_24⟩,
   ⟨.Prod'specifier_qualifier_list'0, 0, lookahead_set_46⟩,
   ⟨.Prod'specifier_qualifier_list'1, 0, lookahead_set_46⟩,
   ⟨.Prod'specifier_qualifier_list'2, 0, lookahead_set_46⟩,
   ⟨.Prod'specifier_qualifier_list'3, 0, lookahead_set_46⟩,
   ⟨.Prod'struct_or_union'0, 0, lookahead_set_5⟩,
   ⟨.Prod'struct_or_union'1, 0, lookahead_set_5⟩,
   ⟨.Prod'struct_or_union_specifier'0, 0, lookahead_set_45⟩,
   ⟨.Prod'struct_or_union_specifier'1, 0, lookahead_set_45⟩,
   ⟨.Prod'struct_or_union_specifier'2, 0, lookahead_set_45⟩,
   ⟨.Prod'type_name'0, 0, lookahead_set_14⟩,
   ⟨.Prod'type_name'1, 0, lookahead_set_14⟩,
   ⟨.Prod'type_qualifier'0, 0, lookahead_set_45⟩,
   ⟨.Prod'type_qualifier'1, 0, lookahead_set_45⟩,
   ⟨.Prod'type_qualifier_noattr'0, 0, lookahead_set_45⟩,
   ⟨.Prod'type_qualifier_noattr'1, 0, lookahead_set_45⟩,
   ⟨.Prod'type_qualifier_noattr'2, 0, lookahead_set_45⟩,
   ⟨.Prod'type_specifier'0, 0, lookahead_set_45⟩,
   ⟨.Prod'type_specifier'1, 0, lookahead_set_45⟩,
   ⟨.Prod'type_specifier'2, 0, lookahead_set_45⟩,
   ⟨.Prod'type_specifier'3, 0, lookahead_set_45⟩,
   ⟨.Prod'type_specifier'4, 0, lookahead_set_45⟩,
   ⟨.Prod'type_specifier'5, 0, lookahead_set_45⟩,
   ⟨.Prod'type_specifier'6, 0, lookahead_set_45⟩,
   ⟨.Prod'type_specifier'7, 0, lookahead_set_45⟩,
   ⟨.Prod'type_specifier'8, 0, lookahead_set_45⟩,
   ⟨.Prod'type_specifier'9, 0, lookahead_set_45⟩,
   ⟨.Prod'type_specifier'10, 0, lookahead_set_45⟩,
   ⟨.Prod'type_specifier'11, 0, lookahead_set_45⟩,
   ⟨.Prod'type_specifier'12, 0, lookahead_set_45⟩,
   ⟨.Prod'type_specifier'13, 0, lookahead_set_45⟩]

/-- Coq `items_of_state_37`. -/
def items_of_state_37 : List (Item grammar) :=
  [⟨.Prod'type_specifier'6, 1, lookahead_set_8⟩]

/-- Coq `items_of_state_38`. -/
def items_of_state_38 : List (Item grammar) :=
  [⟨.Prod'type_specifier'5, 1, lookahead_set_8⟩]

/-- Coq `items_of_state_39`. -/
def items_of_state_39 : List (Item grammar) :=
  [⟨.Prod'attribute_specifier'0, 0, lookahead_set_5⟩,
   ⟨.Prod'attribute_specifier'1, 0, lookahead_set_5⟩,
   ⟨.Prod'attribute_specifier'2, 0, lookahead_set_5⟩,
   ⟨.Prod'attribute_specifier'3, 0, lookahead_set_5⟩,
   ⟨.Prod'attribute_specifier_list'0, 0, lookahead_set_47⟩,
   ⟨.Prod'attribute_specifier_list'1, 0, lookahead_set_47⟩,
   ⟨.Prod'enum_specifier'0, 1, lookahead_set_8⟩,
   ⟨.Prod'enum_specifier'1, 1, lookahead_set_8⟩,
   ⟨.Prod'enum_specifier'2, 1, lookahead_set_8⟩,
   ⟨.Prod'enum_specifier'3, 1, lookahead_set_8⟩,
   ⟨.Prod'enum_specifier'4, 1, lookahead_set_8⟩]

/-- Coq `items_of_state_40`. -/
def items_of_state_40 : List (Item grammar) :=
  [⟨.Prod'attribute_specifier'0, 1, lookahead_set_42⟩]

/-- Coq `items_of_state_41`. -/
def items_of_state_41 : List (Item grammar) :=
  [⟨.Prod'attribute_specifier'0, 2, lookahead_set_42⟩]

/-- Coq `items_of_state_42`. -/
def items_of_state_42 : List (Item grammar) :=
  [⟨.Prod'attribute_specifier'0, 3, lookahead_set_42⟩,
   ⟨.Prod'gcc_attribute'0, 0, lookahead_set_28⟩,
   ⟨.Prod'gcc_attribute'1, 0, lookahead_set_28⟩,
   ⟨.Prod'gcc_attribute'2, 0, lookahead_set_28⟩,
   ⟨.Prod'gcc_attribute'3, 0, lookahead_set_28⟩,
   ⟨.Prod'gcc_attribute_list'0, 0, lookahead_set_28⟩,
   ⟨.Prod'gcc_attribute_list'1, 0, lookahead_set_28⟩,
   ⟨.Prod'gcc_attribute_word'0, 0, lookahead_set_48⟩,
   ⟨.Prod'gcc_attribute_word'1, 0, lookahead_set_48⟩,
   ⟨.Prod'gcc_attribute_word'2, 0, lookahead_set_48⟩]

/-- Coq `items_of_state_43`. -/
def items_of_state_43 : List (Item grammar) :=
  [⟨.Prod'gcc_attribute_word'2, 1, lookahead_set_48⟩]

/-- Coq `items_of_state_44`. -/
def items_of_state_44 : List (Item grammar) :=
  [⟨.Prod'gcc_attribute_word'0, 1, lookahead_set_48⟩]

/-- Coq `items_of_state_45`. -/
def items_of_state_45 : List (Item grammar) :=
  [⟨.Prod'gcc_attribute_word'1, 1, lookahead_set_48⟩]

/-- Coq `items_of_state_46`. -/
def items_of_state_46 : List (Item grammar) :=
  [⟨.Prod'gcc_attribute'1, 1, lookahead_set_28⟩,
   ⟨.Prod'gcc_attribute'2, 1, lookahead_set_28⟩,
   ⟨.Prod'gcc_attribute'3, 1, lookahead_set_28⟩]

/-- Coq `items_of_state_47`. -/
def items_of_state_47 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_26⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_26⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_27⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_27⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_27⟩,
   ⟨.Prod'argument_expression_list'0, 0, lookahead_set_28⟩,
   ⟨.Prod'argument_expression_list'1, 0, lookahead_set_28⟩,
   ⟨.Prod'assignment_expression'0, 0, lookahead_set_28⟩,
   ⟨.Prod'assignment_expression'1, 0, lookahead_set_28⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_30⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_30⟩,
   ⟨.Prod'conditional_expression'0, 0, lookahead_set_28⟩,
   ⟨.Prod'conditional_expression'1, 0, lookahead_set_28⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_31⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_31⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_31⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_32⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_32⟩,
   ⟨.Prod'gcc_attribute'2, 2, lookahead_set_28⟩,
   ⟨.Prod'gcc_attribute'3, 2, lookahead_set_28⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_33⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_34⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_34⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_35⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_35⟩,
   ⟨.Prod'logical_OR_expression'0, 0, lookahead_set_36⟩,
   ⟨.Prod'logical_OR_expression'1, 0, lookahead_set_36⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_30⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_30⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_30⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_30⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_33⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_37⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_38⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_38⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_38⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_48`. -/
def items_of_state_48 : List (Item grammar) :=
  [⟨.Prod'gcc_attribute'2, 3, lookahead_set_28⟩]

/-- Coq `items_of_state_49`. -/
def items_of_state_49 : List (Item grammar) :=
  [⟨.Prod'unary_operator'5, 1, lookahead_set_23⟩]

/-- Coq `items_of_state_50`. -/
def items_of_state_50 : List (Item grammar) :=
  [⟨.Prod'unary_operator'0, 1, lookahead_set_23⟩]

/-- Coq `items_of_state_51`. -/
def items_of_state_51 : List (Item grammar) :=
  [⟨.Prod'unary_expression'6, 1, lookahead_set_25⟩]

/-- Coq `items_of_state_52`. -/
def items_of_state_52 : List (Item grammar) :=
  [⟨.Prod'attribute_specifier'0, 0, lookahead_set_29⟩,
   ⟨.Prod'attribute_specifier'1, 0, lookahead_set_29⟩,
   ⟨.Prod'attribute_specifier'2, 0, lookahead_set_29⟩,
   ⟨.Prod'attribute_specifier'3, 0, lookahead_set_29⟩,
   ⟨.Prod'enum_specifier'0, 0, lookahead_set_29⟩,
   ⟨.Prod'enum_specifier'1, 0, lookahead_set_29⟩,
   ⟨.Prod'enum_specifier'2, 0, lookahead_set_29⟩,
   ⟨.Prod'enum_specifier'3, 0, lookahead_set_29⟩,
   ⟨.Prod'enum_specifier'4, 0, lookahead_set_29⟩,
   ⟨.Prod'specifier_qualifier_list'0, 0, lookahead_set_39⟩,
   ⟨.Prod'specifier_qualifier_list'1, 0, lookahead_set_39⟩,
   ⟨.Prod'specifier_qualifier_list'2, 0, lookahead_set_39⟩,
   ⟨.Prod'specifier_qualifier_list'3, 0, lookahead_set_39⟩,
   ⟨.Prod'struct_or_union'0, 0, lookahead_set_5⟩,
   ⟨.Prod'struct_or_union'1, 0, lookahead_set_5⟩,
   ⟨.Prod'struct_or_union_specifier'0, 0, lookahead_set_29⟩,
   ⟨.Prod'struct_or_union_specifier'1, 0, lookahead_set_29⟩,
   ⟨.Prod'struct_or_union_specifier'2, 0, lookahead_set_29⟩,
   ⟨.Prod'type_name'0, 0, lookahead_set_40⟩,
   ⟨.Prod'type_name'1, 0, lookahead_set_40⟩,
   ⟨.Prod'type_qualifier'0, 0, lookahead_set_29⟩,
   ⟨.Prod'type_qualifier'1, 0, lookahead_set_29⟩,
   ⟨.Prod'type_qualifier_noattr'0, 0, lookahead_set_29⟩,
   ⟨.Prod'type_qualifier_noattr'1, 0, lookahead_set_29⟩,
   ⟨.Prod'type_qualifier_noattr'2, 0, lookahead_set_29⟩,
   ⟨.Prod'type_specifier'0, 0, lookahead_set_29⟩,
   ⟨.Prod'type_specifier'1, 0, lookahead_set_29⟩,
   ⟨.Prod'type_specifier'2, 0, lookahead_set_29⟩,
   ⟨.Prod'type_specifier'3, 0, lookahead_set_29⟩,
   ⟨.Prod'type_specifier'4, 0, lookahead_set_29⟩,
   ⟨.Prod'type_specifier'5, 0, lookahead_set_29⟩,
   ⟨.Prod'type_specifier'6, 0, lookahead_set_29⟩,
   ⟨.Prod'type_specifier'7, 0, lookahead_set_29⟩,
   ⟨.Prod'type_specifier'8, 0, lookahead_set_29⟩,
   ⟨.Prod'type_specifier'9, 0, lookahead_set_29⟩,
   ⟨.Prod'type_specifier'10, 0, lookahead_set_29⟩,
   ⟨.Prod'type_specifier'11, 0, lookahead_set_29⟩,
   ⟨.Prod'type_specifier'12, 0, lookahead_set_29⟩,
   ⟨.Prod'type_specifier'13, 0, lookahead_set_29⟩,
   ⟨.Prod'unary_expression'6, 2, lookahead_set_25⟩]

/-- Coq `items_of_state_53`. -/
def items_of_state_53 : List (Item grammar) :=
  [⟨.Prod'type_specifier'7, 1, lookahead_set_8⟩]

/-- Coq `items_of_state_54`. -/
def items_of_state_54 : List (Item grammar) :=
  [⟨.Prod'type_qualifier_noattr'0, 1, lookahead_set_7⟩]

/-- Coq `items_of_state_55`. -/
def items_of_state_55 : List (Item grammar) :=
  [⟨.Prod'type_specifier'1, 1, lookahead_set_8⟩]

/-- Coq `items_of_state_56`. -/
def items_of_state_56 : List (Item grammar) :=
  [⟨.Prod'attribute_specifier'2, 1, lookahead_set_42⟩,
   ⟨.Prod'attribute_specifier'3, 1, lookahead_set_42⟩]

/-- Coq `items_of_state_57`. -/
def items_of_state_57 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_26⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_26⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_27⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_27⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_27⟩,
   ⟨.Prod'argument_expression_list'0, 0, lookahead_set_28⟩,
   ⟨.Prod'argument_expression_list'1, 0, lookahead_set_28⟩,
   ⟨.Prod'assignment_expression'0, 0, lookahead_set_28⟩,
   ⟨.Prod'assignment_expression'1, 0, lookahead_set_28⟩,
   ⟨.Prod'attribute_specifier'0, 0, lookahead_set_29⟩,
   ⟨.Prod'attribute_specifier'1, 0, lookahead_set_29⟩,
   ⟨.Prod'attribute_specifier'2, 0, lookahead_set_29⟩,
   ⟨.Prod'attribute_specifier'2, 2, lookahead_set_42⟩,
   ⟨.Prod'attribute_specifier'3, 0, lookahead_set_29⟩,
   ⟨.Prod'attribute_specifier'3, 2, lookahead_set_42⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_30⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_30⟩,
   ⟨.Prod'conditional_expression'0, 0, lookahead_set_28⟩,
   ⟨.Prod'conditional_expression'1, 0, lookahead_set_28⟩,
   ⟨.Prod'enum_specifier'0, 0, lookahead_set_29⟩,
   ⟨.Prod'enum_specifier'1, 0, lookahead_set_29⟩,
   ⟨.Prod'enum_specifier'2, 0, lookahead_set_29⟩,
   ⟨.Prod'enum_specifier'3, 0, lookahead_set_29⟩,
   ⟨.Prod'enum_specifier'4, 0, lookahead_set_29⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_31⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_31⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_31⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_32⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_32⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_33⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_34⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_34⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_35⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_35⟩,
   ⟨.Prod'logical_OR_expression'0, 0, lookahead_set_36⟩,
   ⟨.Prod'logical_OR_expression'1, 0, lookahead_set_36⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_30⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_30⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_30⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_30⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_33⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_37⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_38⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_38⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_38⟩,
   ⟨.Prod'specifier_qualifier_list'0, 0, lookahead_set_39⟩,
   ⟨.Prod'specifier_qualifier_list'1, 0, lookahead_set_39⟩,
   ⟨.Prod'specifier_qualifier_list'2, 0, lookahead_set_39⟩,
   ⟨.Prod'specifier_qualifier_list'3, 0, lookahead_set_39⟩,
   ⟨.Prod'struct_or_union'0, 0, lookahead_set_5⟩,
   ⟨.Prod'struct_or_union'1, 0, lookahead_set_5⟩,
   ⟨.Prod'struct_or_union_specifier'0, 0, lookahead_set_29⟩,
   ⟨.Prod'struct_or_union_specifier'1, 0, lookahead_set_29⟩,
   ⟨.Prod'struct_or_union_specifier'2, 0, lookahead_set_29⟩,
   ⟨.Prod'type_name'0, 0, lookahead_set_40⟩,
   ⟨.Prod'type_name'1, 0, lookahead_set_40⟩,
   ⟨.Prod'type_qualifier'0, 0, lookahead_set_29⟩,
   ⟨.Prod'type_qualifier'1, 0, lookahead_set_29⟩,
   ⟨.Prod'type_qualifier_noattr'0, 0, lookahead_set_29⟩,
   ⟨.Prod'type_qualifier_noattr'1, 0, lookahead_set_29⟩,
   ⟨.Prod'type_qualifier_noattr'2, 0, lookahead_set_29⟩,
   ⟨.Prod'type_specifier'0, 0, lookahead_set_29⟩,
   ⟨.Prod'type_specifier'1, 0, lookahead_set_29⟩,
   ⟨.Prod'type_specifier'2, 0, lookahead_set_29⟩,
   ⟨.Prod'type_specifier'3, 0, lookahead_set_29⟩,
   ⟨.Prod'type_specifier'4, 0, lookahead_set_29⟩,
   ⟨.Prod'type_specifier'5, 0, lookahead_set_29⟩,
   ⟨.Prod'type_specifier'6, 0, lookahead_set_29⟩,
   ⟨.Prod'type_specifier'7, 0, lookahead_set_29⟩,
   ⟨.Prod'type_specifier'8, 0, lookahead_set_29⟩,
   ⟨.Prod'type_specifier'9, 0, lookahead_set_29⟩,
   ⟨.Prod'type_specifier'10, 0, lookahead_set_29⟩,
   ⟨.Prod'type_specifier'11, 0, lookahead_set_29⟩,
   ⟨.Prod'type_specifier'12, 0, lookahead_set_29⟩,
   ⟨.Prod'type_specifier'13, 0, lookahead_set_29⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_58`. -/
def items_of_state_58 : List (Item grammar) :=
  [⟨.Prod'cast_expression'0, 0, lookahead_set_25⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_25⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_24⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_24⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_24⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_24⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_24⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_24⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_24⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_24⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_24⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_24⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_24⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_24⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_24⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_24⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_24⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_24⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_24⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_24⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_24⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_25⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_25⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_25⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_25⟩,
   ⟨.Prod'unary_expression'3, 1, lookahead_set_25⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_25⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_25⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_25⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_59`. -/
def items_of_state_59 : List (Item grammar) :=
  [⟨.Prod'cast_expression'0, 1, lookahead_set_25⟩]

/-- Coq `items_of_state_60`. -/
def items_of_state_60 : List (Item grammar) :=
  [⟨.Prod'postfix_expression'0, 1, lookahead_set_24⟩]

/-- Coq `items_of_state_61`. -/
def items_of_state_61 : List (Item grammar) :=
  [⟨.Prod'postfix_expression'1, 1, lookahead_set_24⟩,
   ⟨.Prod'postfix_expression'2, 1, lookahead_set_24⟩,
   ⟨.Prod'postfix_expression'3, 1, lookahead_set_24⟩,
   ⟨.Prod'postfix_expression'5, 1, lookahead_set_24⟩,
   ⟨.Prod'postfix_expression'6, 1, lookahead_set_24⟩,
   ⟨.Prod'postfix_expression'7, 1, lookahead_set_24⟩,
   ⟨.Prod'postfix_expression'8, 1, lookahead_set_24⟩,
   ⟨.Prod'unary_expression'0, 1, lookahead_set_25⟩]

/-- Coq `items_of_state_62`. -/
def items_of_state_62 : List (Item grammar) :=
  [⟨.Prod'postfix_expression'6, 2, lookahead_set_24⟩]

/-- Coq `items_of_state_63`. -/
def items_of_state_63 : List (Item grammar) :=
  [⟨.Prod'postfix_expression'6, 3, lookahead_set_24⟩]

/-- Coq `items_of_state_64`. -/
def items_of_state_64 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_26⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_26⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_27⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_27⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_27⟩,
   ⟨.Prod'argument_expression_list'0, 0, lookahead_set_28⟩,
   ⟨.Prod'argument_expression_list'1, 0, lookahead_set_28⟩,
   ⟨.Prod'assignment_expression'0, 0, lookahead_set_28⟩,
   ⟨.Prod'assignment_expression'1, 0, lookahead_set_28⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_30⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_30⟩,
   ⟨.Prod'conditional_expression'0, 0, lookahead_set_28⟩,
   ⟨.Prod'conditional_expression'1, 0, lookahead_set_28⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_31⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_31⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_31⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_32⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_32⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_33⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_34⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_34⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_35⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_35⟩,
   ⟨.Prod'logical_OR_expression'0, 0, lookahead_set_36⟩,
   ⟨.Prod'logical_OR_expression'1, 0, lookahead_set_36⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_30⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_30⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_30⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_30⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'2, 2, lookahead_set_24⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'3, 2, lookahead_set_24⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_33⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_37⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_38⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_38⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_38⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_65`. -/
def items_of_state_65 : List (Item grammar) :=
  [⟨.Prod'postfix_expression'3, 3, lookahead_set_24⟩]

/-- Coq `items_of_state_66`. -/
def items_of_state_66 : List (Item grammar) :=
  [⟨.Prod'assignment_expression'1, 1, lookahead_set_49⟩,
   ⟨.Prod'assignment_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'assignment_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'assignment_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'assignment_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'assignment_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'assignment_operator'5, 0, lookahead_set_23⟩,
   ⟨.Prod'assignment_operator'6, 0, lookahead_set_23⟩,
   ⟨.Prod'assignment_operator'7, 0, lookahead_set_23⟩,
   ⟨.Prod'assignment_operator'8, 0, lookahead_set_23⟩,
   ⟨.Prod'assignment_operator'9, 0, lookahead_set_23⟩,
   ⟨.Prod'assignment_operator'10, 0, lookahead_set_23⟩,
   ⟨.Prod'cast_expression'0, 1, lookahead_set_50⟩]

/-- Coq `items_of_state_67`. -/
def items_of_state_67 : List (Item grammar) :=
  [⟨.Prod'assignment_operator'8, 1, lookahead_set_23⟩]

/-- Coq `items_of_state_68`. -/
def items_of_state_68 : List (Item grammar) :=
  [⟨.Prod'assignment_operator'5, 1, lookahead_set_23⟩]

/-- Coq `items_of_state_69`. -/
def items_of_state_69 : List (Item grammar) :=
  [⟨.Prod'assignment_operator'7, 1, lookahead_set_23⟩]

/-- Coq `items_of_state_70`. -/
def items_of_state_70 : List (Item grammar) :=
  [⟨.Prod'assignment_operator'9, 1, lookahead_set_23⟩]

/-- Coq `items_of_state_71`. -/
def items_of_state_71 : List (Item grammar) :=
  [⟨.Prod'assignment_operator'1, 1, lookahead_set_23⟩]

/-- Coq `items_of_state_72`. -/
def items_of_state_72 : List (Item grammar) :=
  [⟨.Prod'assignment_operator'3, 1, lookahead_set_23⟩]

/-- Coq `items_of_state_73`. -/
def items_of_state_73 : List (Item grammar) :=
  [⟨.Prod'assignment_operator'6, 1, lookahead_set_23⟩]

/-- Coq `items_of_state_74`. -/
def items_of_state_74 : List (Item grammar) :=
  [⟨.Prod'assignment_operator'0, 1, lookahead_set_23⟩]

/-- Coq `items_of_state_75`. -/
def items_of_state_75 : List (Item grammar) :=
  [⟨.Prod'assignment_operator'2, 1, lookahead_set_23⟩]

/-- Coq `items_of_state_76`. -/
def items_of_state_76 : List (Item grammar) :=
  [⟨.Prod'assignment_operator'10, 1, lookahead_set_23⟩]

/-- Coq `items_of_state_77`. -/
def items_of_state_77 : List (Item grammar) :=
  [⟨.Prod'assignment_operator'4, 1, lookahead_set_23⟩]

/-- Coq `items_of_state_78`. -/
def items_of_state_78 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_51⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_51⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_52⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_52⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_52⟩,
   ⟨.Prod'assignment_expression'0, 0, lookahead_set_49⟩,
   ⟨.Prod'assignment_expression'1, 0, lookahead_set_49⟩,
   ⟨.Prod'assignment_expression'1, 2, lookahead_set_49⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_50⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_50⟩,
   ⟨.Prod'conditional_expression'0, 0, lookahead_set_49⟩,
   ⟨.Prod'conditional_expression'1, 0, lookahead_set_49⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_53⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_53⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_53⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_54⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_54⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_24⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_55⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_55⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_56⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_56⟩,
   ⟨.Prod'logical_OR_expression'0, 0, lookahead_set_57⟩,
   ⟨.Prod'logical_OR_expression'1, 0, lookahead_set_57⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_50⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_50⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_50⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_50⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_24⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_24⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_24⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_24⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_24⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_24⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_24⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_24⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_24⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_24⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_24⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_24⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_24⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_24⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_24⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_24⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_24⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_24⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_58⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_58⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_58⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_58⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_58⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_59⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_59⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_59⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_25⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_25⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_25⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_25⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_25⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_25⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_25⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_79`. -/
def items_of_state_79 : List (Item grammar) :=
  [⟨.Prod'relational_expression'0, 1, lookahead_set_58⟩,
   ⟨.Prod'shift_expression'1, 1, lookahead_set_59⟩,
   ⟨.Prod'shift_expression'2, 1, lookahead_set_59⟩]

/-- Coq `items_of_state_80`. -/
def items_of_state_80 : List (Item grammar) :=
  [⟨.Prod'additive_expression'0, 0, lookahead_set_52⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_52⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_52⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_50⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_50⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_60⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_50⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_50⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_50⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_50⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_60⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_60⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_60⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_60⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_60⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_60⟩,
   ⟨.Prod'shift_expression'2, 2, lookahead_set_59⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_81`. -/
def items_of_state_81 : List (Item grammar) :=
  [⟨.Prod'additive_expression'0, 1, lookahead_set_52⟩,
   ⟨.Prod'multiplicative_expression'1, 1, lookahead_set_50⟩,
   ⟨.Prod'multiplicative_expression'2, 1, lookahead_set_50⟩,
   ⟨.Prod'multiplicative_expression'3, 1, lookahead_set_50⟩]

/-- Coq `items_of_state_82`. -/
def items_of_state_82 : List (Item grammar) :=
  [⟨.Prod'cast_expression'0, 0, lookahead_set_50⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_50⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_60⟩,
   ⟨.Prod'multiplicative_expression'1, 2, lookahead_set_50⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_60⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_60⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_60⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_60⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_60⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_60⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_83`. -/
def items_of_state_83 : List (Item grammar) :=
  [⟨.Prod'primary_expression'4, 1, lookahead_set_24⟩]

/-- Coq `items_of_state_84`. -/
def items_of_state_84 : List (Item grammar) :=
  [⟨.Prod'multiplicative_expression'1, 3, lookahead_set_50⟩]

/-- Coq `items_of_state_85`. -/
def items_of_state_85 : List (Item grammar) :=
  [⟨.Prod'cast_expression'0, 0, lookahead_set_50⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_50⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_60⟩,
   ⟨.Prod'multiplicative_expression'2, 2, lookahead_set_50⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_60⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_60⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_60⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_60⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_60⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_60⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_86`. -/
def items_of_state_86 : List (Item grammar) :=
  [⟨.Prod'multiplicative_expression'2, 3, lookahead_set_50⟩]

/-- Coq `items_of_state_87`. -/
def items_of_state_87 : List (Item grammar) :=
  [⟨.Prod'cast_expression'0, 0, lookahead_set_50⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_50⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_60⟩,
   ⟨.Prod'multiplicative_expression'3, 2, lookahead_set_50⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_60⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_60⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_60⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_60⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_60⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_60⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_88`. -/
def items_of_state_88 : List (Item grammar) :=
  [⟨.Prod'multiplicative_expression'3, 3, lookahead_set_50⟩]

/-- Coq `items_of_state_89`. -/
def items_of_state_89 : List (Item grammar) :=
  [⟨.Prod'multiplicative_expression'0, 1, lookahead_set_50⟩]

/-- Coq `items_of_state_90`. -/
def items_of_state_90 : List (Item grammar) :=
  [⟨.Prod'additive_expression'1, 1, lookahead_set_52⟩,
   ⟨.Prod'additive_expression'2, 1, lookahead_set_52⟩,
   ⟨.Prod'shift_expression'2, 3, lookahead_set_59⟩]

/-- Coq `items_of_state_91`. -/
def items_of_state_91 : List (Item grammar) :=
  [⟨.Prod'additive_expression'1, 2, lookahead_set_52⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_50⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_50⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_60⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_50⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_50⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_50⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_50⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_60⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_60⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_60⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_60⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_60⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_60⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_92`. -/
def items_of_state_92 : List (Item grammar) :=
  [⟨.Prod'additive_expression'1, 3, lookahead_set_52⟩,
   ⟨.Prod'multiplicative_expression'1, 1, lookahead_set_50⟩,
   ⟨.Prod'multiplicative_expression'2, 1, lookahead_set_50⟩,
   ⟨.Prod'multiplicative_expression'3, 1, lookahead_set_50⟩]

/-- Coq `items_of_state_93`. -/
def items_of_state_93 : List (Item grammar) :=
  [⟨.Prod'additive_expression'2, 2, lookahead_set_52⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_50⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_50⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_60⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_50⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_50⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_50⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_50⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_60⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_60⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_60⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_60⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_60⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_60⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_94`. -/
def items_of_state_94 : List (Item grammar) :=
  [⟨.Prod'additive_expression'2, 3, lookahead_set_52⟩,
   ⟨.Prod'multiplicative_expression'1, 1, lookahead_set_50⟩,
   ⟨.Prod'multiplicative_expression'2, 1, lookahead_set_50⟩,
   ⟨.Prod'multiplicative_expression'3, 1, lookahead_set_50⟩]

/-- Coq `items_of_state_95`. -/
def items_of_state_95 : List (Item grammar) :=
  [⟨.Prod'additive_expression'0, 0, lookahead_set_52⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_52⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_52⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_50⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_50⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_60⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_50⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_50⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_50⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_50⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_60⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_60⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_60⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_60⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_60⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_60⟩,
   ⟨.Prod'shift_expression'1, 2, lookahead_set_59⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_96`. -/
def items_of_state_96 : List (Item grammar) :=
  [⟨.Prod'additive_expression'1, 1, lookahead_set_52⟩,
   ⟨.Prod'additive_expression'2, 1, lookahead_set_52⟩,
   ⟨.Prod'shift_expression'1, 3, lookahead_set_59⟩]

/-- Coq `items_of_state_97`. -/
def items_of_state_97 : List (Item grammar) :=
  [⟨.Prod'equality_expression'0, 1, lookahead_set_53⟩,
   ⟨.Prod'relational_expression'1, 1, lookahead_set_58⟩,
   ⟨.Prod'relational_expression'2, 1, lookahead_set_58⟩,
   ⟨.Prod'relational_expression'3, 1, lookahead_set_58⟩,
   ⟨.Prod'relational_expression'4, 1, lookahead_set_58⟩]

/-- Coq `items_of_state_98`. -/
def items_of_state_98 : List (Item grammar) :=
  [⟨.Prod'additive_expression'0, 0, lookahead_set_52⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_52⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_52⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_50⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_50⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_60⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_50⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_50⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_50⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_50⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_60⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_60⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_60⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_60⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_60⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_60⟩,
   ⟨.Prod'relational_expression'1, 2, lookahead_set_58⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_59⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_59⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_59⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_99`. -/
def items_of_state_99 : List (Item grammar) :=
  [⟨.Prod'relational_expression'1, 3, lookahead_set_58⟩,
   ⟨.Prod'shift_expression'1, 1, lookahead_set_59⟩,
   ⟨.Prod'shift_expression'2, 1, lookahead_set_59⟩]

/-- Coq `items_of_state_100`. -/
def items_of_state_100 : List (Item grammar) :=
  [⟨.Prod'additive_expression'1, 1, lookahead_set_52⟩,
   ⟨.Prod'additive_expression'2, 1, lookahead_set_52⟩,
   ⟨.Prod'shift_expression'0, 1, lookahead_set_59⟩]

/-- Coq `items_of_state_101`. -/
def items_of_state_101 : List (Item grammar) :=
  [⟨.Prod'additive_expression'0, 0, lookahead_set_52⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_52⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_52⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_50⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_50⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_60⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_50⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_50⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_50⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_50⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_60⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_60⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_60⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_60⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_60⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_60⟩,
   ⟨.Prod'relational_expression'3, 2, lookahead_set_58⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_59⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_59⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_59⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_102`. -/
def items_of_state_102 : List (Item grammar) :=
  [⟨.Prod'relational_expression'3, 3, lookahead_set_58⟩,
   ⟨.Prod'shift_expression'1, 1, lookahead_set_59⟩,
   ⟨.Prod'shift_expression'2, 1, lookahead_set_59⟩]

/-- Coq `items_of_state_103`. -/
def items_of_state_103 : List (Item grammar) :=
  [⟨.Prod'additive_expression'0, 0, lookahead_set_52⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_52⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_52⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_50⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_50⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_60⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_50⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_50⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_50⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_50⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_60⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_60⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_60⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_60⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_60⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_60⟩,
   ⟨.Prod'relational_expression'2, 2, lookahead_set_58⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_59⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_59⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_59⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_104`. -/
def items_of_state_104 : List (Item grammar) :=
  [⟨.Prod'relational_expression'2, 3, lookahead_set_58⟩,
   ⟨.Prod'shift_expression'1, 1, lookahead_set_59⟩,
   ⟨.Prod'shift_expression'2, 1, lookahead_set_59⟩]

/-- Coq `items_of_state_105`. -/
def items_of_state_105 : List (Item grammar) :=
  [⟨.Prod'additive_expression'0, 0, lookahead_set_52⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_52⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_52⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_50⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_50⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_60⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_50⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_50⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_50⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_50⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_60⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_60⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_60⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_60⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_60⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_60⟩,
   ⟨.Prod'relational_expression'4, 2, lookahead_set_58⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_59⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_59⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_59⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_106`. -/
def items_of_state_106 : List (Item grammar) :=
  [⟨.Prod'relational_expression'4, 3, lookahead_set_58⟩,
   ⟨.Prod'shift_expression'1, 1, lookahead_set_59⟩,
   ⟨.Prod'shift_expression'2, 1, lookahead_set_59⟩]

/-- Coq `items_of_state_107`. -/
def items_of_state_107 : List (Item grammar) :=
  [⟨.Prod'conditional_expression'0, 1, lookahead_set_49⟩,
   ⟨.Prod'conditional_expression'1, 1, lookahead_set_49⟩,
   ⟨.Prod'logical_OR_expression'1, 1, lookahead_set_57⟩]

/-- Coq `items_of_state_108`. -/
def items_of_state_108 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_61⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_61⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_62⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_62⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_62⟩,
   ⟨.Prod'assignment_expression'0, 0, lookahead_set_63⟩,
   ⟨.Prod'assignment_expression'1, 0, lookahead_set_63⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_64⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_64⟩,
   ⟨.Prod'conditional_expression'0, 0, lookahead_set_63⟩,
   ⟨.Prod'conditional_expression'1, 0, lookahead_set_63⟩,
   ⟨.Prod'conditional_expression'1, 2, lookahead_set_49⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_65⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_65⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_65⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_66⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_66⟩,
   ⟨.Prod'expression'0, 0, lookahead_set_63⟩,
   ⟨.Prod'expression'1, 0, lookahead_set_63⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_67⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_68⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_68⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_69⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_69⟩,
   ⟨.Prod'logical_OR_expression'0, 0, lookahead_set_70⟩,
   ⟨.Prod'logical_OR_expression'1, 0, lookahead_set_70⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_64⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_64⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_64⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_64⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_67⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_67⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_67⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_67⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_67⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_67⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_67⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_67⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_67⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_67⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_67⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_67⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_67⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_67⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_67⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_67⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_67⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_67⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_71⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_71⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_71⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_71⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_71⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_72⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_72⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_72⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_73⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_73⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_73⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_73⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_73⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_73⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_73⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_109`. -/
def items_of_state_109 : List (Item grammar) :=
  [⟨.Prod'logical_AND_expression'1, 1, lookahead_set_56⟩,
   ⟨.Prod'logical_OR_expression'0, 1, lookahead_set_57⟩]

/-- Coq `items_of_state_110`. -/
def items_of_state_110 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_51⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_51⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_52⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_52⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_52⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_50⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_50⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_53⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_53⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_53⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_54⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_54⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_60⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_55⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_55⟩,
   ⟨.Prod'logical_AND_expression'1, 2, lookahead_set_56⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_50⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_50⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_50⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_50⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_60⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_60⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_60⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_60⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_60⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_60⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_58⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_58⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_58⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_58⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_58⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_59⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_59⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_59⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_111`. -/
def items_of_state_111 : List (Item grammar) :=
  [⟨.Prod'inclusive_OR_expression'1, 1, lookahead_set_55⟩,
   ⟨.Prod'logical_AND_expression'1, 3, lookahead_set_56⟩]

/-- Coq `items_of_state_112`. -/
def items_of_state_112 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_51⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_51⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_52⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_52⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_52⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_50⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_50⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_53⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_53⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_53⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_54⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_54⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_60⟩,
   ⟨.Prod'inclusive_OR_expression'1, 2, lookahead_set_55⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_50⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_50⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_50⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_50⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_60⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_60⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_60⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_60⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_60⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_60⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_58⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_58⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_58⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_58⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_58⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_59⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_59⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_59⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_113`. -/
def items_of_state_113 : List (Item grammar) :=
  [⟨.Prod'exclusive_OR_expression'1, 1, lookahead_set_54⟩,
   ⟨.Prod'inclusive_OR_expression'1, 3, lookahead_set_55⟩]

/-- Coq `items_of_state_114`. -/
def items_of_state_114 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_51⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_51⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_52⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_52⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_52⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_50⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_50⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_53⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_53⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_53⟩,
   ⟨.Prod'exclusive_OR_expression'1, 2, lookahead_set_54⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_60⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_50⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_50⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_50⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_50⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_60⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_60⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_60⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_60⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_60⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_60⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_58⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_58⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_58⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_58⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_58⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_59⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_59⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_59⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_115`. -/
def items_of_state_115 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 1, lookahead_set_51⟩,
   ⟨.Prod'equality_expression'1, 1, lookahead_set_53⟩,
   ⟨.Prod'equality_expression'2, 1, lookahead_set_53⟩]

/-- Coq `items_of_state_116`. -/
def items_of_state_116 : List (Item grammar) :=
  [⟨.Prod'additive_expression'0, 0, lookahead_set_52⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_52⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_52⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_50⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_50⟩,
   ⟨.Prod'equality_expression'2, 2, lookahead_set_53⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_60⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_50⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_50⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_50⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_50⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_60⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_60⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_60⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_60⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_60⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_60⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_58⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_58⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_58⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_58⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_58⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_59⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_59⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_59⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_117`. -/
def items_of_state_117 : List (Item grammar) :=
  [⟨.Prod'equality_expression'2, 3, lookahead_set_53⟩,
   ⟨.Prod'relational_expression'1, 1, lookahead_set_58⟩,
   ⟨.Prod'relational_expression'2, 1, lookahead_set_58⟩,
   ⟨.Prod'relational_expression'3, 1, lookahead_set_58⟩,
   ⟨.Prod'relational_expression'4, 1, lookahead_set_58⟩]

/-- Coq `items_of_state_118`. -/
def items_of_state_118 : List (Item grammar) :=
  [⟨.Prod'additive_expression'0, 0, lookahead_set_52⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_52⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_52⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_50⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_50⟩,
   ⟨.Prod'equality_expression'1, 2, lookahead_set_53⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_60⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_50⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_50⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_50⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_50⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_60⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_60⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_60⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_60⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_60⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_60⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_58⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_58⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_58⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_58⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_58⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_59⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_59⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_59⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_119`. -/
def items_of_state_119 : List (Item grammar) :=
  [⟨.Prod'equality_expression'1, 3, lookahead_set_53⟩,
   ⟨.Prod'relational_expression'1, 1, lookahead_set_58⟩,
   ⟨.Prod'relational_expression'2, 1, lookahead_set_58⟩,
   ⟨.Prod'relational_expression'3, 1, lookahead_set_58⟩,
   ⟨.Prod'relational_expression'4, 1, lookahead_set_58⟩]

/-- Coq `items_of_state_120`. -/
def items_of_state_120 : List (Item grammar) :=
  [⟨.Prod'AND_expression'1, 1, lookahead_set_51⟩,
   ⟨.Prod'exclusive_OR_expression'1, 3, lookahead_set_54⟩]

/-- Coq `items_of_state_121`. -/
def items_of_state_121 : List (Item grammar) :=
  [⟨.Prod'AND_expression'1, 2, lookahead_set_51⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_52⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_52⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_52⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_50⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_50⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_53⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_53⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_53⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_60⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_50⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_50⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_50⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_50⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_60⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_60⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_60⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_60⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_60⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_60⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_58⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_58⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_58⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_58⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_58⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_59⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_59⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_59⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_122`. -/
def items_of_state_122 : List (Item grammar) :=
  [⟨.Prod'AND_expression'1, 3, lookahead_set_51⟩,
   ⟨.Prod'equality_expression'1, 1, lookahead_set_53⟩,
   ⟨.Prod'equality_expression'2, 1, lookahead_set_53⟩]

/-- Coq `items_of_state_123`. -/
def items_of_state_123 : List (Item grammar) :=
  [⟨.Prod'AND_expression'1, 1, lookahead_set_51⟩,
   ⟨.Prod'exclusive_OR_expression'0, 1, lookahead_set_54⟩]

/-- Coq `items_of_state_124`. -/
def items_of_state_124 : List (Item grammar) :=
  [⟨.Prod'exclusive_OR_expression'1, 1, lookahead_set_54⟩,
   ⟨.Prod'inclusive_OR_expression'0, 1, lookahead_set_55⟩]

/-- Coq `items_of_state_125`. -/
def items_of_state_125 : List (Item grammar) :=
  [⟨.Prod'inclusive_OR_expression'1, 1, lookahead_set_55⟩,
   ⟨.Prod'logical_AND_expression'0, 1, lookahead_set_56⟩]

/-- Coq `items_of_state_126`. -/
def items_of_state_126 : List (Item grammar) :=
  [⟨.Prod'conditional_expression'1, 3, lookahead_set_49⟩,
   ⟨.Prod'expression'1, 1, lookahead_set_63⟩]

/-- Coq `items_of_state_127`. -/
def items_of_state_127 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_74⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_74⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_75⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_75⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_75⟩,
   ⟨.Prod'assignment_expression'0, 0, lookahead_set_76⟩,
   ⟨.Prod'assignment_expression'1, 0, lookahead_set_76⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_77⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_77⟩,
   ⟨.Prod'conditional_expression'0, 0, lookahead_set_76⟩,
   ⟨.Prod'conditional_expression'1, 0, lookahead_set_76⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_78⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_78⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_78⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_79⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_79⟩,
   ⟨.Prod'expression'1, 2, lookahead_set_76⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_80⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_81⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_81⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_82⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_82⟩,
   ⟨.Prod'logical_OR_expression'0, 0, lookahead_set_83⟩,
   ⟨.Prod'logical_OR_expression'1, 0, lookahead_set_83⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_77⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_77⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_77⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_77⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_80⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_80⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_80⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_80⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_80⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_80⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_80⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_80⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_80⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_80⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_80⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_80⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_80⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_80⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_80⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_80⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_80⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_80⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_84⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_84⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_84⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_84⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_84⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_85⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_85⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_85⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_86⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_86⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_86⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_86⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_86⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_86⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_86⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_128`. -/
def items_of_state_128 : List (Item grammar) :=
  [⟨.Prod'assignment_expression'0, 1, lookahead_set_49⟩]

/-- Coq `items_of_state_129`. -/
def items_of_state_129 : List (Item grammar) :=
  [⟨.Prod'expression'1, 3, lookahead_set_76⟩]

/-- Coq `items_of_state_130`. -/
def items_of_state_130 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_51⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_51⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_52⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_52⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_52⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_50⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_50⟩,
   ⟨.Prod'conditional_expression'0, 0, lookahead_set_49⟩,
   ⟨.Prod'conditional_expression'1, 0, lookahead_set_49⟩,
   ⟨.Prod'conditional_expression'1, 4, lookahead_set_49⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_53⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_53⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_53⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_54⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_54⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_60⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_55⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_55⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_56⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_56⟩,
   ⟨.Prod'logical_OR_expression'0, 0, lookahead_set_57⟩,
   ⟨.Prod'logical_OR_expression'1, 0, lookahead_set_57⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_50⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_50⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_50⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_50⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_60⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_60⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_60⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_60⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_60⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_60⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_58⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_58⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_58⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_58⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_58⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_59⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_59⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_59⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_131`. -/
def items_of_state_131 : List (Item grammar) :=
  [⟨.Prod'conditional_expression'1, 5, lookahead_set_49⟩]

/-- Coq `items_of_state_132`. -/
def items_of_state_132 : List (Item grammar) :=
  [⟨.Prod'expression'0, 1, lookahead_set_76⟩]

/-- Coq `items_of_state_133`. -/
def items_of_state_133 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_51⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_51⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_52⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_52⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_52⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_50⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_50⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_53⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_53⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_53⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_54⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_54⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_60⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_55⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_55⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_56⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_56⟩,
   ⟨.Prod'logical_OR_expression'1, 2, lookahead_set_57⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_50⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_50⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_50⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_50⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_60⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_60⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_60⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_60⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_60⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_60⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_60⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_58⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_58⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_58⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_58⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_58⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_59⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_59⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_59⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_50⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_134`. -/
def items_of_state_134 : List (Item grammar) :=
  [⟨.Prod'logical_AND_expression'1, 1, lookahead_set_56⟩,
   ⟨.Prod'logical_OR_expression'1, 3, lookahead_set_57⟩]

/-- Coq `items_of_state_135`. -/
def items_of_state_135 : List (Item grammar) :=
  [⟨.Prod'assignment_expression'1, 3, lookahead_set_49⟩]

/-- Coq `items_of_state_136`. -/
def items_of_state_136 : List (Item grammar) :=
  [⟨.Prod'argument_expression_list'0, 1, lookahead_set_28⟩]

/-- Coq `items_of_state_137`. -/
def items_of_state_137 : List (Item grammar) :=
  [⟨.Prod'argument_expression_list'1, 1, lookahead_set_28⟩,
   ⟨.Prod'postfix_expression'2, 3, lookahead_set_24⟩]

/-- Coq `items_of_state_138`. -/
def items_of_state_138 : List (Item grammar) :=
  [⟨.Prod'postfix_expression'2, 4, lookahead_set_24⟩]

/-- Coq `items_of_state_139`. -/
def items_of_state_139 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_26⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_26⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_27⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_27⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_27⟩,
   ⟨.Prod'argument_expression_list'1, 2, lookahead_set_28⟩,
   ⟨.Prod'assignment_expression'0, 0, lookahead_set_28⟩,
   ⟨.Prod'assignment_expression'1, 0, lookahead_set_28⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_30⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_30⟩,
   ⟨.Prod'conditional_expression'0, 0, lookahead_set_28⟩,
   ⟨.Prod'conditional_expression'1, 0, lookahead_set_28⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_31⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_31⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_31⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_32⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_32⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_33⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_34⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_34⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_35⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_35⟩,
   ⟨.Prod'logical_OR_expression'0, 0, lookahead_set_36⟩,
   ⟨.Prod'logical_OR_expression'1, 0, lookahead_set_36⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_30⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_30⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_30⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_30⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_33⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_37⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_38⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_38⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_38⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_140`. -/
def items_of_state_140 : List (Item grammar) :=
  [⟨.Prod'argument_expression_list'1, 3, lookahead_set_28⟩]

/-- Coq `items_of_state_141`. -/
def items_of_state_141 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_87⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_87⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_88⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_88⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_88⟩,
   ⟨.Prod'assignment_expression'0, 0, lookahead_set_89⟩,
   ⟨.Prod'assignment_expression'1, 0, lookahead_set_89⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_90⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_90⟩,
   ⟨.Prod'conditional_expression'0, 0, lookahead_set_89⟩,
   ⟨.Prod'conditional_expression'1, 0, lookahead_set_89⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_91⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_91⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_91⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_92⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_92⟩,
   ⟨.Prod'expression'0, 0, lookahead_set_89⟩,
   ⟨.Prod'expression'1, 0, lookahead_set_89⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_93⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_94⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_94⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_95⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_95⟩,
   ⟨.Prod'logical_OR_expression'0, 0, lookahead_set_96⟩,
   ⟨.Prod'logical_OR_expression'1, 0, lookahead_set_96⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_90⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_90⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_90⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_90⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_93⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_93⟩,
   ⟨.Prod'postfix_expression'1, 2, lookahead_set_24⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_93⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_93⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_93⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_93⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_93⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_93⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_93⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_93⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_93⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_93⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_93⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_93⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_93⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_93⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_93⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_93⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_97⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_97⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_97⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_97⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_97⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_98⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_98⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_98⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_99⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_99⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_99⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_99⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_99⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_99⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_99⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_142`. -/
def items_of_state_142 : List (Item grammar) :=
  [⟨.Prod'expression'1, 1, lookahead_set_89⟩,
   ⟨.Prod'postfix_expression'1, 3, lookahead_set_24⟩]

/-- Coq `items_of_state_143`. -/
def items_of_state_143 : List (Item grammar) :=
  [⟨.Prod'postfix_expression'1, 4, lookahead_set_24⟩]

/-- Coq `items_of_state_144`. -/
def items_of_state_144 : List (Item grammar) :=
  [⟨.Prod'postfix_expression'7, 2, lookahead_set_24⟩]

/-- Coq `items_of_state_145`. -/
def items_of_state_145 : List (Item grammar) :=
  [⟨.Prod'postfix_expression'5, 2, lookahead_set_24⟩]

/-- Coq `items_of_state_146`. -/
def items_of_state_146 : List (Item grammar) :=
  [⟨.Prod'postfix_expression'5, 3, lookahead_set_24⟩]

/-- Coq `items_of_state_147`. -/
def items_of_state_147 : List (Item grammar) :=
  [⟨.Prod'postfix_expression'8, 2, lookahead_set_24⟩]

/-- Coq `items_of_state_148`. -/
def items_of_state_148 : List (Item grammar) :=
  [⟨.Prod'unary_expression'3, 2, lookahead_set_25⟩]

/-- Coq `items_of_state_149`. -/
def items_of_state_149 : List (Item grammar) :=
  [⟨.Prod'attribute_specifier'0, 0, lookahead_set_100⟩,
   ⟨.Prod'attribute_specifier'1, 0, lookahead_set_100⟩,
   ⟨.Prod'attribute_specifier'2, 0, lookahead_set_100⟩,
   ⟨.Prod'attribute_specifier'3, 0, lookahead_set_100⟩,
   ⟨.Prod'enum_specifier'0, 0, lookahead_set_100⟩,
   ⟨.Prod'enum_specifier'1, 0, lookahead_set_100⟩,
   ⟨.Prod'enum_specifier'2, 0, lookahead_set_100⟩,
   ⟨.Prod'enum_specifier'3, 0, lookahead_set_100⟩,
   ⟨.Prod'enum_specifier'4, 0, lookahead_set_100⟩,
   ⟨.Prod'specifier_qualifier_list'0, 0, lookahead_set_101⟩,
   ⟨.Prod'specifier_qualifier_list'0, 1, lookahead_set_101⟩,
   ⟨.Prod'specifier_qualifier_list'1, 0, lookahead_set_101⟩,
   ⟨.Prod'specifier_qualifier_list'1, 1, lookahead_set_101⟩,
   ⟨.Prod'specifier_qualifier_list'2, 0, lookahead_set_101⟩,
   ⟨.Prod'specifier_qualifier_list'3, 0, lookahead_set_101⟩,
   ⟨.Prod'struct_or_union'0, 0, lookahead_set_5⟩,
   ⟨.Prod'struct_or_union'1, 0, lookahead_set_5⟩,
   ⟨.Prod'struct_or_union_specifier'0, 0, lookahead_set_100⟩,
   ⟨.Prod'struct_or_union_specifier'1, 0, lookahead_set_100⟩,
   ⟨.Prod'struct_or_union_specifier'2, 0, lookahead_set_100⟩,
   ⟨.Prod'type_qualifier'0, 0, lookahead_set_100⟩,
   ⟨.Prod'type_qualifier'1, 0, lookahead_set_100⟩,
   ⟨.Prod'type_qualifier_noattr'0, 0, lookahead_set_100⟩,
   ⟨.Prod'type_qualifier_noattr'1, 0, lookahead_set_100⟩,
   ⟨.Prod'type_qualifier_noattr'2, 0, lookahead_set_100⟩,
   ⟨.Prod'type_specifier'0, 0, lookahead_set_100⟩,
   ⟨.Prod'type_specifier'1, 0, lookahead_set_100⟩,
   ⟨.Prod'type_specifier'2, 0, lookahead_set_100⟩,
   ⟨.Prod'type_specifier'3, 0, lookahead_set_100⟩,
   ⟨.Prod'type_specifier'4, 0, lookahead_set_100⟩,
   ⟨.Prod'type_specifier'5, 0, lookahead_set_100⟩,
   ⟨.Prod'type_specifier'6, 0, lookahead_set_100⟩,
   ⟨.Prod'type_specifier'7, 0, lookahead_set_100⟩,
   ⟨.Prod'type_specifier'8, 0, lookahead_set_100⟩,
   ⟨.Prod'type_specifier'9, 0, lookahead_set_100⟩,
   ⟨.Prod'type_specifier'10, 0, lookahead_set_100⟩,
   ⟨.Prod'type_specifier'11, 0, lookahead_set_100⟩,
   ⟨.Prod'type_specifier'12, 0, lookahead_set_100⟩,
   ⟨.Prod'type_specifier'13, 0, lookahead_set_100⟩]

/-- Coq `items_of_state_150`. -/
def items_of_state_150 : List (Item grammar) :=
  [⟨.Prod'type_qualifier'0, 1, lookahead_set_7⟩]

/-- Coq `items_of_state_151`. -/
def items_of_state_151 : List (Item grammar) :=
  [⟨.Prod'attribute_specifier'0, 0, lookahead_set_100⟩,
   ⟨.Prod'attribute_specifier'1, 0, lookahead_set_100⟩,
   ⟨.Prod'attribute_specifier'2, 0, lookahead_set_100⟩,
   ⟨.Prod'attribute_specifier'3, 0, lookahead_set_100⟩,
   ⟨.Prod'enum_specifier'0, 0, lookahead_set_100⟩,
   ⟨.Prod'enum_specifier'1, 0, lookahead_set_100⟩,
   ⟨.Prod'enum_specifier'2, 0, lookahead_set_100⟩,
   ⟨.Prod'enum_specifier'3, 0, lookahead_set_100⟩,
   ⟨.Prod'enum_specifier'4, 0, lookahead_set_100⟩,
   ⟨.Prod'specifier_qualifier_list'0, 0, lookahead_set_101⟩,
   ⟨.Prod'specifier_qualifier_list'1, 0, lookahead_set_101⟩,
   ⟨.Prod'specifier_qualifier_list'2, 0, lookahead_set_101⟩,
   ⟨.Prod'specifier_qualifier_list'2, 1, lookahead_set_101⟩,
   ⟨.Prod'specifier_qualifier_list'3, 0, lookahead_set_101⟩,
   ⟨.Prod'specifier_qualifier_list'3, 1, lookahead_set_101⟩,
   ⟨.Prod'struct_or_union'0, 0, lookahead_set_5⟩,
   ⟨.Prod'struct_or_union'1, 0, lookahead_set_5⟩,
   ⟨.Prod'struct_or_union_specifier'0, 0, lookahead_set_100⟩,
   ⟨.Prod'struct_or_union_specifier'1, 0, lookahead_set_100⟩,
   ⟨.Prod'struct_or_union_specifier'2, 0, lookahead_set_100⟩,
   ⟨.Prod'type_qualifier'0, 0, lookahead_set_100⟩,
   ⟨.Prod'type_qualifier'1, 0, lookahead_set_100⟩,
   ⟨.Prod'type_qualifier_noattr'0, 0, lookahead_set_100⟩,
   ⟨.Prod'type_qualifier_noattr'1, 0, lookahead_set_100⟩,
   ⟨.Prod'type_qualifier_noattr'2, 0, lookahead_set_100⟩,
   ⟨.Prod'type_specifier'0, 0, lookahead_set_100⟩,
   ⟨.Prod'type_specifier'1, 0, lookahead_set_100⟩,
   ⟨.Prod'type_specifier'2, 0, lookahead_set_100⟩,
   ⟨.Prod'type_specifier'3, 0, lookahead_set_100⟩,
   ⟨.Prod'type_specifier'4, 0, lookahead_set_100⟩,
   ⟨.Prod'type_specifier'5, 0, lookahead_set_100⟩,
   ⟨.Prod'type_specifier'6, 0, lookahead_set_100⟩,
   ⟨.Prod'type_specifier'7, 0, lookahead_set_100⟩,
   ⟨.Prod'type_specifier'8, 0, lookahead_set_100⟩,
   ⟨.Prod'type_specifier'9, 0, lookahead_set_100⟩,
   ⟨.Prod'type_specifier'10, 0, lookahead_set_100⟩,
   ⟨.Prod'type_specifier'11, 0, lookahead_set_100⟩,
   ⟨.Prod'type_specifier'12, 0, lookahead_set_100⟩,
   ⟨.Prod'type_specifier'13, 0, lookahead_set_100⟩]

/-- Coq `items_of_state_152`. -/
def items_of_state_152 : List (Item grammar) :=
  [⟨.Prod'type_specifier'11, 1, lookahead_set_8⟩]

/-- Coq `items_of_state_153`. -/
def items_of_state_153 : List (Item grammar) :=
  [⟨.Prod'attribute_specifier'0, 0, lookahead_set_5⟩,
   ⟨.Prod'attribute_specifier'1, 0, lookahead_set_5⟩,
   ⟨.Prod'attribute_specifier'2, 0, lookahead_set_5⟩,
   ⟨.Prod'attribute_specifier'3, 0, lookahead_set_5⟩,
   ⟨.Prod'attribute_specifier_list'0, 0, lookahead_set_47⟩,
   ⟨.Prod'attribute_specifier_list'1, 0, lookahead_set_47⟩,
   ⟨.Prod'struct_or_union_specifier'0, 1, lookahead_set_8⟩,
   ⟨.Prod'struct_or_union_specifier'1, 1, lookahead_set_8⟩,
   ⟨.Prod'struct_or_union_specifier'2, 1, lookahead_set_8⟩]

/-- Coq `items_of_state_154`. -/
def items_of_state_154 : List (Item grammar) :=
  [⟨.Prod'struct_or_union_specifier'0, 2, lookahead_set_8⟩,
   ⟨.Prod'struct_or_union_specifier'1, 2, lookahead_set_8⟩,
   ⟨.Prod'struct_or_union_specifier'2, 2, lookahead_set_8⟩]

/-- Coq `items_of_state_155`. -/
def items_of_state_155 : List (Item grammar) :=
  [⟨.Prod'struct_or_union_specifier'0, 3, lookahead_set_8⟩,
   ⟨.Prod'struct_or_union_specifier'2, 3, lookahead_set_8⟩]

/-- Coq `items_of_state_156`. -/
def items_of_state_156 : List (Item grammar) :=
  [⟨.Prod'struct_declaration_list'0, 0, lookahead_set_102⟩,
   ⟨.Prod'struct_declaration_list'1, 0, lookahead_set_102⟩,
   ⟨.Prod'struct_or_union_specifier'0, 4, lookahead_set_8⟩]

/-- Coq `items_of_state_157`. -/
def items_of_state_157 : List (Item grammar) :=
  [⟨.Prod'attribute_specifier'0, 0, lookahead_set_103⟩,
   ⟨.Prod'attribute_specifier'1, 0, lookahead_set_103⟩,
   ⟨.Prod'attribute_specifier'2, 0, lookahead_set_103⟩,
   ⟨.Prod'attribute_specifier'3, 0, lookahead_set_103⟩,
   ⟨.Prod'enum_specifier'0, 0, lookahead_set_103⟩,
   ⟨.Prod'enum_specifier'1, 0, lookahead_set_103⟩,
   ⟨.Prod'enum_specifier'2, 0, lookahead_set_103⟩,
   ⟨.Prod'enum_specifier'3, 0, lookahead_set_103⟩,
   ⟨.Prod'enum_specifier'4, 0, lookahead_set_103⟩,
   ⟨.Prod'specifier_qualifier_list'0, 0, lookahead_set_104⟩,
   ⟨.Prod'specifier_qualifier_list'1, 0, lookahead_set_104⟩,
   ⟨.Prod'specifier_qualifier_list'2, 0, lookahead_set_104⟩,
   ⟨.Prod'specifier_qualifier_list'3, 0, lookahead_set_104⟩,
   ⟨.Prod'static_assert_declaration'0, 0, lookahead_set_102⟩,
   ⟨.Prod'struct_declaration'0, 0, lookahead_set_102⟩,
   ⟨.Prod'struct_declaration'1, 0, lookahead_set_102⟩,
   ⟨.Prod'struct_declaration'2, 0, lookahead_set_102⟩,
   ⟨.Prod'struct_declaration_list'1, 1, lookahead_set_102⟩,
   ⟨.Prod'struct_or_union'0, 0, lookahead_set_5⟩,
   ⟨.Prod'struct_or_union'1, 0, lookahead_set_5⟩,
   ⟨.Prod'struct_or_union_specifier'0, 0, lookahead_set_103⟩,
   ⟨.Prod'struct_or_union_specifier'0, 5, lookahead_set_8⟩,
   ⟨.Prod'struct_or_union_specifier'1, 0, lookahead_set_103⟩,
   ⟨.Prod'struct_or_union_specifier'2, 0, lookahead_set_103⟩,
   ⟨.Prod'type_qualifier'0, 0, lookahead_set_103⟩,
   ⟨.Prod'type_qualifier'1, 0, lookahead_set_103⟩,
   ⟨.Prod'type_qualifier_noattr'0, 0, lookahead_set_103⟩,
   ⟨.Prod'type_qualifier_noattr'1, 0, lookahead_set_103⟩,
   ⟨.Prod'type_qualifier_noattr'2, 0, lookahead_set_103⟩,
   ⟨.Prod'type_specifier'0, 0, lookahead_set_103⟩,
   ⟨.Prod'type_specifier'1, 0, lookahead_set_103⟩,
   ⟨.Prod'type_specifier'2, 0, lookahead_set_103⟩,
   ⟨.Prod'type_specifier'3, 0, lookahead_set_103⟩,
   ⟨.Prod'type_specifier'4, 0, lookahead_set_103⟩,
   ⟨.Prod'type_specifier'5, 0, lookahead_set_103⟩,
   ⟨.Prod'type_specifier'6, 0, lookahead_set_103⟩,
   ⟨.Prod'type_specifier'7, 0, lookahead_set_103⟩,
   ⟨.Prod'type_specifier'8, 0, lookahead_set_103⟩,
   ⟨.Prod'type_specifier'9, 0, lookahead_set_103⟩,
   ⟨.Prod'type_specifier'10, 0, lookahead_set_103⟩,
   ⟨.Prod'type_specifier'11, 0, lookahead_set_103⟩,
   ⟨.Prod'type_specifier'12, 0, lookahead_set_103⟩,
   ⟨.Prod'type_specifier'13, 0, lookahead_set_103⟩]

/-- Coq `items_of_state_158`. -/
def items_of_state_158 : List (Item grammar) :=
  [⟨.Prod'struct_or_union_specifier'0, 6, lookahead_set_8⟩]

/-- Coq `items_of_state_159`. -/
def items_of_state_159 : List (Item grammar) :=
  [⟨.Prod'struct_declaration_list'1, 2, lookahead_set_102⟩]

/-- Coq `items_of_state_160`. -/
def items_of_state_160 : List (Item grammar) :=
  [⟨.Prod'struct_declaration'2, 1, lookahead_set_102⟩]

/-- Coq `items_of_state_161`. -/
def items_of_state_161 : List (Item grammar) :=
  [⟨.Prod'declarator'0, 0, lookahead_set_105⟩,
   ⟨.Prod'declarator_noattrend'0, 0, lookahead_set_106⟩,
   ⟨.Prod'declarator_noattrend'1, 0, lookahead_set_106⟩,
   ⟨.Prod'direct_declarator'0, 0, lookahead_set_107⟩,
   ⟨.Prod'direct_declarator'1, 0, lookahead_set_107⟩,
   ⟨.Prod'direct_declarator'2, 0, lookahead_set_107⟩,
   ⟨.Prod'direct_declarator'3, 0, lookahead_set_107⟩,
   ⟨.Prod'direct_declarator'4, 0, lookahead_set_107⟩,
   ⟨.Prod'direct_declarator'5, 0, lookahead_set_107⟩,
   ⟨.Prod'direct_declarator'6, 0, lookahead_set_107⟩,
   ⟨.Prod'direct_declarator'7, 0, lookahead_set_107⟩,
   ⟨.Prod'direct_declarator'8, 0, lookahead_set_107⟩,
   ⟨.Prod'direct_declarator'9, 0, lookahead_set_107⟩,
   ⟨.Prod'direct_declarator'10, 0, lookahead_set_107⟩,
   ⟨.Prod'direct_declarator'11, 0, lookahead_set_107⟩,
   ⟨.Prod'pointer'0, 0, lookahead_set_108⟩,
   ⟨.Prod'pointer'1, 0, lookahead_set_108⟩,
   ⟨.Prod'pointer'2, 0, lookahead_set_108⟩,
   ⟨.Prod'pointer'3, 0, lookahead_set_108⟩,
   ⟨.Prod'struct_declaration'0, 1, lookahead_set_102⟩,
   ⟨.Prod'struct_declaration'1, 1, lookahead_set_102⟩,
   ⟨.Prod'struct_declarator'0, 0, lookahead_set_109⟩,
   ⟨.Prod'struct_declarator'1, 0, lookahead_set_109⟩,
   ⟨.Prod'struct_declarator'2, 0, lookahead_set_109⟩,
   ⟨.Prod'struct_declarator_list'0, 0, lookahead_set_109⟩,
   ⟨.Prod'struct_declarator_list'1, 0, lookahead_set_109⟩]

/-- Coq `items_of_state_162`. -/
def items_of_state_162 : List (Item grammar) :=
  [⟨.Prod'direct_declarator'0, 1, lookahead_set_110⟩]

/-- Coq `items_of_state_163`. -/
def items_of_state_163 : List (Item grammar) :=
  [⟨.Prod'attribute_specifier'0, 0, lookahead_set_111⟩,
   ⟨.Prod'attribute_specifier'1, 0, lookahead_set_111⟩,
   ⟨.Prod'attribute_specifier'2, 0, lookahead_set_111⟩,
   ⟨.Prod'attribute_specifier'3, 0, lookahead_set_111⟩,
   ⟨.Prod'pointer'0, 0, lookahead_set_112⟩,
   ⟨.Prod'pointer'0, 1, lookahead_set_112⟩,
   ⟨.Prod'pointer'1, 0, lookahead_set_112⟩,
   ⟨.Prod'pointer'1, 1, lookahead_set_112⟩,
   ⟨.Prod'pointer'2, 0, lookahead_set_112⟩,
   ⟨.Prod'pointer'2, 1, lookahead_set_112⟩,
   ⟨.Prod'pointer'3, 0, lookahead_set_112⟩,
   ⟨.Prod'pointer'3, 1, lookahead_set_112⟩,
   ⟨.Prod'type_qualifier'0, 0, lookahead_set_111⟩,
   ⟨.Prod'type_qualifier'1, 0, lookahead_set_111⟩,
   ⟨.Prod'type_qualifier_list'0, 0, lookahead_set_111⟩,
   ⟨.Prod'type_qualifier_list'1, 0, lookahead_set_111⟩,
   ⟨.Prod'type_qualifier_noattr'0, 0, lookahead_set_111⟩,
   ⟨.Prod'type_qualifier_noattr'1, 0, lookahead_set_111⟩,
   ⟨.Prod'type_qualifier_noattr'2, 0, lookahead_set_111⟩]

/-- Coq `items_of_state_164`. -/
def items_of_state_164 : List (Item grammar) :=
  [⟨.Prod'attribute_specifier'0, 0, lookahead_set_111⟩,
   ⟨.Prod'attribute_specifier'1, 0, lookahead_set_111⟩,
   ⟨.Prod'attribute_specifier'2, 0, lookahead_set_111⟩,
   ⟨.Prod'attribute_specifier'3, 0, lookahead_set_111⟩,
   ⟨.Prod'pointer'0, 0, lookahead_set_112⟩,
   ⟨.Prod'pointer'1, 0, lookahead_set_112⟩,
   ⟨.Prod'pointer'1, 2, lookahead_set_112⟩,
   ⟨.Prod'pointer'2, 0, lookahead_set_112⟩,
   ⟨.Prod'pointer'3, 0, lookahead_set_112⟩,
   ⟨.Prod'pointer'3, 2, lookahead_set_112⟩,
   ⟨.Prod'type_qualifier'0, 0, lookahead_set_111⟩,
   ⟨.Prod'type_qualifier'1, 0, lookahead_set_111⟩,
   ⟨.Prod'type_qualifier_list'1, 1, lookahead_set_111⟩,
   ⟨.Prod'type_qualifier_noattr'0, 0, lookahead_set_111⟩,
   ⟨.Prod'type_qualifier_noattr'1, 0, lookahead_set_111⟩,
   ⟨.Prod'type_qualifier_noattr'2, 0, lookahead_set_111⟩]

/-- Coq `items_of_state_165`. -/
def items_of_state_165 : List (Item grammar) :=
  [⟨.Prod'type_qualifier_list'1, 2, lookahead_set_113⟩]

/-- Coq `items_of_state_166`. -/
def items_of_state_166 : List (Item grammar) :=
  [⟨.Prod'pointer'3, 3, lookahead_set_112⟩]

/-- Coq `items_of_state_167`. -/
def items_of_state_167 : List (Item grammar) :=
  [⟨.Prod'type_qualifier'1, 1, lookahead_set_7⟩]

/-- Coq `items_of_state_168`. -/
def items_of_state_168 : List (Item grammar) :=
  [⟨.Prod'type_qualifier_list'0, 1, lookahead_set_113⟩]

/-- Coq `items_of_state_169`. -/
def items_of_state_169 : List (Item grammar) :=
  [⟨.Prod'pointer'2, 2, lookahead_set_112⟩]

/-- Coq `items_of_state_170`. -/
def items_of_state_170 : List (Item grammar) :=
  [⟨.Prod'struct_declaration'1, 2, lookahead_set_102⟩]

/-- Coq `items_of_state_171`. -/
def items_of_state_171 : List (Item grammar) :=
  [⟨.Prod'declarator'0, 0, lookahead_set_40⟩,
   ⟨.Prod'declarator_noattrend'0, 0, lookahead_set_114⟩,
   ⟨.Prod'declarator_noattrend'1, 0, lookahead_set_114⟩,
   ⟨.Prod'direct_declarator'0, 0, lookahead_set_115⟩,
   ⟨.Prod'direct_declarator'1, 0, lookahead_set_115⟩,
   ⟨.Prod'direct_declarator'1, 1, lookahead_set_110⟩,
   ⟨.Prod'direct_declarator'2, 0, lookahead_set_115⟩,
   ⟨.Prod'direct_declarator'3, 0, lookahead_set_115⟩,
   ⟨.Prod'direct_declarator'4, 0, lookahead_set_115⟩,
   ⟨.Prod'direct_declarator'5, 0, lookahead_set_115⟩,
   ⟨.Prod'direct_declarator'6, 0, lookahead_set_115⟩,
   ⟨.Prod'direct_declarator'7, 0, lookahead_set_115⟩,
   ⟨.Prod'direct_declarator'8, 0, lookahead_set_115⟩,
   ⟨.Prod'direct_declarator'9, 0, lookahead_set_115⟩,
   ⟨.Prod'direct_declarator'10, 0, lookahead_set_115⟩,
   ⟨.Prod'direct_declarator'11, 0, lookahead_set_115⟩,
   ⟨.Prod'pointer'0, 0, lookahead_set_108⟩,
   ⟨.Prod'pointer'1, 0, lookahead_set_108⟩,
   ⟨.Prod'pointer'2, 0, lookahead_set_108⟩,
   ⟨.Prod'pointer'3, 0, lookahead_set_108⟩]

/-- Coq `items_of_state_172`. -/
def items_of_state_172 : List (Item grammar) :=
  [⟨.Prod'declarator_noattrend'1, 1, lookahead_set_116⟩,
   ⟨.Prod'direct_declarator'0, 0, lookahead_set_110⟩,
   ⟨.Prod'direct_declarator'1, 0, lookahead_set_110⟩,
   ⟨.Prod'direct_declarator'2, 0, lookahead_set_110⟩,
   ⟨.Prod'direct_declarator'3, 0, lookahead_set_110⟩,
   ⟨.Prod'direct_declarator'4, 0, lookahead_set_110⟩,
   ⟨.Prod'direct_declarator'5, 0, lookahead_set_110⟩,
   ⟨.Prod'direct_declarator'6, 0, lookahead_set_110⟩,
   ⟨.Prod'direct_declarator'7, 0, lookahead_set_110⟩,
   ⟨.Prod'direct_declarator'8, 0, lookahead_set_110⟩,
   ⟨.Prod'direct_declarator'9, 0, lookahead_set_110⟩,
   ⟨.Prod'direct_declarator'10, 0, lookahead_set_110⟩,
   ⟨.Prod'direct_declarator'11, 0, lookahead_set_110⟩]

/-- Coq `items_of_state_173`. -/
def items_of_state_173 : List (Item grammar) :=
  [⟨.Prod'declarator_noattrend'1, 2, lookahead_set_116⟩,
   ⟨.Prod'direct_declarator'2, 1, lookahead_set_110⟩,
   ⟨.Prod'direct_declarator'3, 1, lookahead_set_110⟩,
   ⟨.Prod'direct_declarator'4, 1, lookahead_set_110⟩,
   ⟨.Prod'direct_declarator'5, 1, lookahead_set_110⟩,
   ⟨.Prod'direct_declarator'6, 1, lookahead_set_110⟩,
   ⟨.Prod'direct_declarator'7, 1, lookahead_set_110⟩,
   ⟨.Prod'direct_declarator'8, 1, lookahead_set_110⟩,
   ⟨.Prod'direct_declarator'9, 1, lookahead_set_110⟩,
   ⟨.Prod'direct_declarator'10, 1, lookahead_set_110⟩,
   ⟨.Prod'direct_declarator'11, 1, lookahead_set_110⟩]

/-- Coq `items_of_state_174`. -/
def items_of_state_174 : List (Item grammar) :=
  [⟨.Prod'attribute_specifier'0, 0, lookahead_set_1⟩,
   ⟨.Prod'attribute_specifier'1, 0, lookahead_set_1⟩,
   ⟨.Prod'attribute_specifier'2, 0, lookahead_set_1⟩,
   ⟨.Prod'attribute_specifier'3, 0, lookahead_set_1⟩,
   ⟨.Prod'declaration_specifiers'0, 0, lookahead_set_117⟩,
   ⟨.Prod'declaration_specifiers'1, 0, lookahead_set_117⟩,
   ⟨.Prod'declaration_specifiers'2, 0, lookahead_set_117⟩,
   ⟨.Prod'declaration_specifiers'3, 0, lookahead_set_117⟩,
   ⟨.Prod'declaration_specifiers'4, 0, lookahead_set_117⟩,
   ⟨.Prod'direct_declarator'9, 2, lookahead_set_110⟩,
   ⟨.Prod'direct_declarator'10, 2, lookahead_set_110⟩,
   ⟨.Prod'direct_declarator'11, 2, lookahead_set_110⟩,
   ⟨.Prod'enum_specifier'0, 0, lookahead_set_118⟩,
   ⟨.Prod'enum_specifier'1, 0, lookahead_set_118⟩,
   ⟨.Prod'enum_specifier'2, 0, lookahead_set_118⟩,
   ⟨.Prod'enum_specifier'3, 0, lookahead_set_118⟩,
   ⟨.Prod'enum_specifier'4, 0, lookahead_set_118⟩,
   ⟨.Prod'function_specifier'0, 0, lookahead_set_1⟩,
   ⟨.Prod'function_specifier'1, 0, lookahead_set_1⟩,
   ⟨.Prod'identifier_list'0, 0, lookahead_set_28⟩,
   ⟨.Prod'identifier_list'1, 0, lookahead_set_28⟩,
   ⟨.Prod'parameter_declaration'0, 0, lookahead_set_28⟩,
   ⟨.Prod'parameter_declaration'1, 0, lookahead_set_28⟩,
   ⟨.Prod'parameter_declaration'2, 0, lookahead_set_28⟩,
   ⟨.Prod'parameter_list'0, 0, lookahead_set_28⟩,
   ⟨.Prod'parameter_list'1, 0, lookahead_set_28⟩,
   ⟨.Prod'parameter_type_list'0, 0, lookahead_set_40⟩,
   ⟨.Prod'parameter_type_list'1, 0, lookahead_set_40⟩,
   ⟨.Prod'storage_class_specifier'0, 0, lookahead_set_1⟩,
   ⟨.Prod'storage_class_specifier'1, 0, lookahead_set_1⟩,
   ⟨.Prod'storage_class_specifier'2, 0, lookahead_set_1⟩,
   ⟨.Prod'storage_class_specifier'3, 0, lookahead_set_1⟩,
   ⟨.Prod'storage_class_specifier'4, 0, lookahead_set_1⟩,
   ⟨.Prod'struct_or_union'0, 0, lookahead_set_5⟩,
   ⟨.Prod'struct_or_union'1, 0, lookahead_set_5⟩,
   ⟨.Prod'struct_or_union_specifier'0, 0, lookahead_set_118⟩,
   ⟨.Prod'struct_or_union_specifier'1, 0, lookahead_set_118⟩,
   ⟨.Prod'struct_or_union_specifier'2, 0, lookahead_set_118⟩,
   ⟨.Prod'type_qualifier_noattr'0, 0, lookahead_set_1⟩,
   ⟨.Prod'type_qualifier_noattr'1, 0, lookahead_set_1⟩,
   ⟨.Prod'type_qualifier_noattr'2, 0, lookahead_set_1⟩,
   ⟨.Prod'type_specifier'0, 0, lookahead_set_118⟩,
   ⟨.Prod'type_specifier'1, 0, lookahead_set_118⟩,
   ⟨.Prod'type_specifier'2, 0, lookahead_set_118⟩,
   ⟨.Prod'type_specifier'3, 0, lookahead_set_118⟩,
   ⟨.Prod'type_specifier'4, 0, lookahead_set_118⟩,
   ⟨.Prod'type_specifier'5, 0, lookahead_set_118⟩,
   ⟨.Prod'type_specifier'6, 0, lookahead_set_118⟩,
   ⟨.Prod'type_specifier'7, 0, lookahead_set_118⟩,
   ⟨.Prod'type_specifier'8, 0, lookahead_set_118⟩,
   ⟨.Prod'type_specifier'9, 0, lookahead_set_118⟩,
   ⟨.Prod'type_specifier'10, 0, lookahead_set_118⟩,
   ⟨.Prod'type_specifier'11, 0, lookahead_set_118⟩,
   ⟨.Prod'type_specifier'12, 0, lookahead_set_118⟩,
   ⟨.Prod'type_specifier'13, 0, lookahead_set_118⟩]

/-- Coq `items_of_state_175`. -/
def items_of_state_175 : List (Item grammar) :=
  [⟨.Prod'identifier_list'0, 1, lookahead_set_28⟩]

/-- Coq `items_of_state_176`. -/
def items_of_state_176 : List (Item grammar) :=
  [⟨.Prod'storage_class_specifier'2, 1, lookahead_set_9⟩]

/-- Coq `items_of_state_177`. -/
def items_of_state_177 : List (Item grammar) :=
  [⟨.Prod'direct_declarator'10, 3, lookahead_set_110⟩]

/-- Coq `items_of_state_178`. -/
def items_of_state_178 : List (Item grammar) :=
  [⟨.Prod'storage_class_specifier'4, 1, lookahead_set_9⟩]

/-- Coq `items_of_state_179`. -/
def items_of_state_179 : List (Item grammar) :=
  [⟨.Prod'function_specifier'1, 1, lookahead_set_9⟩]

/-- Coq `items_of_state_180`. -/
def items_of_state_180 : List (Item grammar) :=
  [⟨.Prod'function_specifier'0, 1, lookahead_set_9⟩]

/-- Coq `items_of_state_181`. -/
def items_of_state_181 : List (Item grammar) :=
  [⟨.Prod'storage_class_specifier'1, 1, lookahead_set_9⟩]

/-- Coq `items_of_state_182`. -/
def items_of_state_182 : List (Item grammar) :=
  [⟨.Prod'storage_class_specifier'3, 1, lookahead_set_9⟩]

/-- Coq `items_of_state_183`. -/
def items_of_state_183 : List (Item grammar) :=
  [⟨.Prod'attribute_specifier'0, 0, lookahead_set_9⟩,
   ⟨.Prod'attribute_specifier'1, 0, lookahead_set_9⟩,
   ⟨.Prod'attribute_specifier'2, 0, lookahead_set_9⟩,
   ⟨.Prod'attribute_specifier'3, 0, lookahead_set_9⟩,
   ⟨.Prod'declaration_specifiers'1, 1, lookahead_set_119⟩,
   ⟨.Prod'declaration_specifiers_typespec_opt'0, 0, lookahead_set_119⟩,
   ⟨.Prod'declaration_specifiers_typespec_opt'1, 0, lookahead_set_119⟩,
   ⟨.Prod'declaration_specifiers_typespec_opt'2, 0, lookahead_set_119⟩,
   ⟨.Prod'declaration_specifiers_typespec_opt'3, 0, lookahead_set_119⟩,
   ⟨.Prod'declaration_specifiers_typespec_opt'4, 0, lookahead_set_119⟩,
   ⟨.Prod'enum_specifier'0, 0, lookahead_set_9⟩,
   ⟨.Prod'enum_specifier'1, 0, lookahead_set_9⟩,
   ⟨.Prod'enum_specifier'2, 0, lookahead_set_9⟩,
   ⟨.Prod'enum_specifier'3, 0, lookahead_set_9⟩,
   ⟨.Prod'enum_specifier'4, 0, lookahead_set_9⟩,
   ⟨.Prod'function_specifier'0, 0, lookahead_set_9⟩,
   ⟨.Prod'function_specifier'1, 0, lookahead_set_9⟩,
   ⟨.Prod'storage_class_specifier'0, 0, lookahead_set_9⟩,
   ⟨.Prod'storage_class_specifier'1, 0, lookahead_set_9⟩,
   ⟨.Prod'storage_class_specifier'2, 0, lookahead_set_9⟩,
   ⟨.Prod'storage_class_specifier'3, 0, lookahead_set_9⟩,
   ⟨.Prod'storage_class_specifier'4, 0, lookahead_set_9⟩,
   ⟨.Prod'struct_or_union'0, 0, lookahead_set_5⟩,
   ⟨.Prod'struct_or_union'1, 0, lookahead_set_5⟩,
   ⟨.Prod'struct_or_union_specifier'0, 0, lookahead_set_9⟩,
   ⟨.Prod'struct_or_union_specifier'1, 0, lookahead_set_9⟩,
   ⟨.Prod'struct_or_union_specifier'2, 0, lookahead_set_9⟩,
   ⟨.Prod'type_qualifier'0, 0, lookahead_set_9⟩,
   ⟨.Prod'type_qualifier'1, 0, lookahead_set_9⟩,
   ⟨.Prod'type_qualifier_noattr'0, 0, lookahead_set_9⟩,
   ⟨.Prod'type_qualifier_noattr'1, 0, lookahead_set_9⟩,
   ⟨.Prod'type_qualifier_noattr'2, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'0, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'1, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'2, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'3, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'4, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'5, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'6, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'7, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'8, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'9, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'10, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'11, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'12, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'13, 0, lookahead_set_9⟩]

/-- Coq `items_of_state_184`. -/
def items_of_state_184 : List (Item grammar) :=
  [⟨.Prod'attribute_specifier'0, 0, lookahead_set_9⟩,
   ⟨.Prod'attribute_specifier'1, 0, lookahead_set_9⟩,
   ⟨.Prod'attribute_specifier'2, 0, lookahead_set_9⟩,
   ⟨.Prod'attribute_specifier'3, 0, lookahead_set_9⟩,
   ⟨.Prod'declaration_specifiers_typespec_opt'0, 0, lookahead_set_119⟩,
   ⟨.Prod'declaration_specifiers_typespec_opt'1, 0, lookahead_set_119⟩,
   ⟨.Prod'declaration_specifiers_typespec_opt'1, 1, lookahead_set_119⟩,
   ⟨.Prod'declaration_specifiers_typespec_opt'2, 0, lookahead_set_119⟩,
   ⟨.Prod'declaration_specifiers_typespec_opt'3, 0, lookahead_set_119⟩,
   ⟨.Prod'declaration_specifiers_typespec_opt'4, 0, lookahead_set_119⟩,
   ⟨.Prod'enum_specifier'0, 0, lookahead_set_9⟩,
   ⟨.Prod'enum_specifier'1, 0, lookahead_set_9⟩,
   ⟨.Prod'enum_specifier'2, 0, lookahead_set_9⟩,
   ⟨.Prod'enum_specifier'3, 0, lookahead_set_9⟩,
   ⟨.Prod'enum_specifier'4, 0, lookahead_set_9⟩,
   ⟨.Prod'function_specifier'0, 0, lookahead_set_9⟩,
   ⟨.Prod'function_specifier'1, 0, lookahead_set_9⟩,
   ⟨.Prod'storage_class_specifier'0, 0, lookahead_set_9⟩,
   ⟨.Prod'storage_class_specifier'1, 0, lookahead_set_9⟩,
   ⟨.Prod'storage_class_specifier'2, 0, lookahead_set_9⟩,
   ⟨.Prod'storage_class_specifier'3, 0, lookahead_set_9⟩,
   ⟨.Prod'storage_class_specifier'4, 0, lookahead_set_9⟩,
   ⟨.Prod'struct_or_union'0, 0, lookahead_set_5⟩,
   ⟨.Prod'struct_or_union'1, 0, lookahead_set_5⟩,
   ⟨.Prod'struct_or_union_specifier'0, 0, lookahead_set_9⟩,
   ⟨.Prod'struct_or_union_specifier'1, 0, lookahead_set_9⟩,
   ⟨.Prod'struct_or_union_specifier'2, 0, lookahead_set_9⟩,
   ⟨.Prod'type_qualifier'0, 0, lookahead_set_9⟩,
   ⟨.Prod'type_qualifier'1, 0, lookahead_set_9⟩,
   ⟨.Prod'type_qualifier_noattr'0, 0, lookahead_set_9⟩,
   ⟨.Prod'type_qualifier_noattr'1, 0, lookahead_set_9⟩,
   ⟨.Prod'type_qualifier_noattr'2, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'0, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'1, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'2, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'3, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'4, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'5, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'6, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'7, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'8, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'9, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'10, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'11, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'12, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'13, 0, lookahead_set_9⟩]

/-- Coq `items_of_state_185`. -/
def items_of_state_185 : List (Item grammar) :=
  [⟨.Prod'attribute_specifier'0, 0, lookahead_set_9⟩,
   ⟨.Prod'attribute_specifier'1, 0, lookahead_set_9⟩,
   ⟨.Prod'attribute_specifier'2, 0, lookahead_set_9⟩,
   ⟨.Prod'attribute_specifier'3, 0, lookahead_set_9⟩,
   ⟨.Prod'declaration_specifiers_typespec_opt'0, 0, lookahead_set_119⟩,
   ⟨.Prod'declaration_specifiers_typespec_opt'1, 0, lookahead_set_119⟩,
   ⟨.Prod'declaration_specifiers_typespec_opt'2, 0, lookahead_set_119⟩,
   ⟨.Prod'declaration_specifiers_typespec_opt'2, 1, lookahead_set_119⟩,
   ⟨.Prod'declaration_specifiers_typespec_opt'3, 0, lookahead_set_119⟩,
   ⟨.Prod'declaration_specifiers_typespec_opt'4, 0, lookahead_set_119⟩,
   ⟨.Prod'enum_specifier'0, 0, lookahead_set_9⟩,
   ⟨.Prod'enum_specifier'1, 0, lookahead_set_9⟩,
   ⟨.Prod'enum_specifier'2, 0, lookahead_set_9⟩,
   ⟨.Prod'enum_specifier'3, 0, lookahead_set_9⟩,
   ⟨.Prod'enum_specifier'4, 0, lookahead_set_9⟩,
   ⟨.Prod'function_specifier'0, 0, lookahead_set_9⟩,
   ⟨.Prod'function_specifier'1, 0, lookahead_set_9⟩,
   ⟨.Prod'storage_class_specifier'0, 0, lookahead_set_9⟩,
   ⟨.Prod'storage_class_specifier'1, 0, lookahead_set_9⟩,
   ⟨.Prod'storage_class_specifier'2, 0, lookahead_set_9⟩,
   ⟨.Prod'storage_class_specifier'3, 0, lookahead_set_9⟩,
   ⟨.Prod'storage_class_specifier'4, 0, lookahead_set_9⟩,
   ⟨.Prod'struct_or_union'0, 0, lookahead_set_5⟩,
   ⟨.Prod'struct_or_union'1, 0, lookahead_set_5⟩,
   ⟨.Prod'struct_or_union_specifier'0, 0, lookahead_set_9⟩,
   ⟨.Prod'struct_or_union_specifier'1, 0, lookahead_set_9⟩,
   ⟨.Prod'struct_or_union_specifier'2, 0, lookahead_set_9⟩,
   ⟨.Prod'type_qualifier'0, 0, lookahead_set_9⟩,
   ⟨.Prod'type_qualifier'1, 0, lookahead_set_9⟩,
   ⟨.Prod'type_qualifier_noattr'0, 0, lookahead_set_9⟩,
   ⟨.Prod'type_qualifier_noattr'1, 0, lookahead_set_9⟩,
   ⟨.Prod'type_qualifier_noattr'2, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'0, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'1, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'2, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'3, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'4, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'5, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'6, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'7, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'8, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'9, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'10, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'11, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'12, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'13, 0, lookahead_set_9⟩]

/-- Coq `items_of_state_186`. -/
def items_of_state_186 : List (Item grammar) :=
  [⟨.Prod'attribute_specifier'0, 0, lookahead_set_9⟩,
   ⟨.Prod'attribute_specifier'1, 0, lookahead_set_9⟩,
   ⟨.Prod'attribute_specifier'2, 0, lookahead_set_9⟩,
   ⟨.Prod'attribute_specifier'3, 0, lookahead_set_9⟩,
   ⟨.Prod'declaration_specifiers_typespec_opt'0, 0, lookahead_set_119⟩,
   ⟨.Prod'declaration_specifiers_typespec_opt'0, 1, lookahead_set_119⟩,
   ⟨.Prod'declaration_specifiers_typespec_opt'1, 0, lookahead_set_119⟩,
   ⟨.Prod'declaration_specifiers_typespec_opt'2, 0, lookahead_set_119⟩,
   ⟨.Prod'declaration_specifiers_typespec_opt'3, 0, lookahead_set_119⟩,
   ⟨.Prod'declaration_specifiers_typespec_opt'4, 0, lookahead_set_119⟩,
   ⟨.Prod'enum_specifier'0, 0, lookahead_set_9⟩,
   ⟨.Prod'enum_specifier'1, 0, lookahead_set_9⟩,
   ⟨.Prod'enum_specifier'2, 0, lookahead_set_9⟩,
   ⟨.Prod'enum_specifier'3, 0, lookahead_set_9⟩,
   ⟨.Prod'enum_specifier'4, 0, lookahead_set_9⟩,
   ⟨.Prod'function_specifier'0, 0, lookahead_set_9⟩,
   ⟨.Prod'function_specifier'1, 0, lookahead_set_9⟩,
   ⟨.Prod'storage_class_specifier'0, 0, lookahead_set_9⟩,
   ⟨.Prod'storage_class_specifier'1, 0, lookahead_set_9⟩,
   ⟨.Prod'storage_class_specifier'2, 0, lookahead_set_9⟩,
   ⟨.Prod'storage_class_specifier'3, 0, lookahead_set_9⟩,
   ⟨.Prod'storage_class_specifier'4, 0, lookahead_set_9⟩,
   ⟨.Prod'struct_or_union'0, 0, lookahead_set_5⟩,
   ⟨.Prod'struct_or_union'1, 0, lookahead_set_5⟩,
   ⟨.Prod'struct_or_union_specifier'0, 0, lookahead_set_9⟩,
   ⟨.Prod'struct_or_union_specifier'1, 0, lookahead_set_9⟩,
   ⟨.Prod'struct_or_union_specifier'2, 0, lookahead_set_9⟩,
   ⟨.Prod'type_qualifier'0, 0, lookahead_set_9⟩,
   ⟨.Prod'type_qualifier'1, 0, lookahead_set_9⟩,
   ⟨.Prod'type_qualifier_noattr'0, 0, lookahead_set_9⟩,
   ⟨.Prod'type_qualifier_noattr'1, 0, lookahead_set_9⟩,
   ⟨.Prod'type_qualifier_noattr'2, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'0, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'1, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'2, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'3, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'4, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'5, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'6, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'7, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'8, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'9, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'10, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'11, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'12, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'13, 0, lookahead_set_9⟩]

/-- Coq `items_of_state_187`. -/
def items_of_state_187 : List (Item grammar) :=
  [⟨.Prod'attribute_specifier'0, 0, lookahead_set_9⟩,
   ⟨.Prod'attribute_specifier'1, 0, lookahead_set_9⟩,
   ⟨.Prod'attribute_specifier'2, 0, lookahead_set_9⟩,
   ⟨.Prod'attribute_specifier'3, 0, lookahead_set_9⟩,
   ⟨.Prod'declaration_specifiers_typespec_opt'0, 0, lookahead_set_119⟩,
   ⟨.Prod'declaration_specifiers_typespec_opt'1, 0, lookahead_set_119⟩,
   ⟨.Prod'declaration_specifiers_typespec_opt'2, 0, lookahead_set_119⟩,
   ⟨.Prod'declaration_specifiers_typespec_opt'3, 0, lookahead_set_119⟩,
   ⟨.Prod'declaration_specifiers_typespec_opt'3, 1, lookahead_set_119⟩,
   ⟨.Prod'declaration_specifiers_typespec_opt'4, 0, lookahead_set_119⟩,
   ⟨.Prod'enum_specifier'0, 0, lookahead_set_9⟩,
   ⟨.Prod'enum_specifier'1, 0, lookahead_set_9⟩,
   ⟨.Prod'enum_specifier'2, 0, lookahead_set_9⟩,
   ⟨.Prod'enum_specifier'3, 0, lookahead_set_9⟩,
   ⟨.Prod'enum_specifier'4, 0, lookahead_set_9⟩,
   ⟨.Prod'function_specifier'0, 0, lookahead_set_9⟩,
   ⟨.Prod'function_specifier'1, 0, lookahead_set_9⟩,
   ⟨.Prod'storage_class_specifier'0, 0, lookahead_set_9⟩,
   ⟨.Prod'storage_class_specifier'1, 0, lookahead_set_9⟩,
   ⟨.Prod'storage_class_specifier'2, 0, lookahead_set_9⟩,
   ⟨.Prod'storage_class_specifier'3, 0, lookahead_set_9⟩,
   ⟨.Prod'storage_class_specifier'4, 0, lookahead_set_9⟩,
   ⟨.Prod'struct_or_union'0, 0, lookahead_set_5⟩,
   ⟨.Prod'struct_or_union'1, 0, lookahead_set_5⟩,
   ⟨.Prod'struct_or_union_specifier'0, 0, lookahead_set_9⟩,
   ⟨.Prod'struct_or_union_specifier'1, 0, lookahead_set_9⟩,
   ⟨.Prod'struct_or_union_specifier'2, 0, lookahead_set_9⟩,
   ⟨.Prod'type_qualifier'0, 0, lookahead_set_9⟩,
   ⟨.Prod'type_qualifier'1, 0, lookahead_set_9⟩,
   ⟨.Prod'type_qualifier_noattr'0, 0, lookahead_set_9⟩,
   ⟨.Prod'type_qualifier_noattr'1, 0, lookahead_set_9⟩,
   ⟨.Prod'type_qualifier_noattr'2, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'0, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'1, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'2, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'3, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'4, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'5, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'6, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'7, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'8, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'9, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'10, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'11, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'12, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'13, 0, lookahead_set_9⟩]

/-- Coq `items_of_state_188`. -/
def items_of_state_188 : List (Item grammar) :=
  [⟨.Prod'type_specifier'12, 1, lookahead_set_8⟩]

/-- Coq `items_of_state_189`. -/
def items_of_state_189 : List (Item grammar) :=
  [⟨.Prod'declaration_specifiers_typespec_opt'3, 2, lookahead_set_119⟩]

/-- Coq `items_of_state_190`. -/
def items_of_state_190 : List (Item grammar) :=
  [⟨.Prod'declaration_specifiers_typespec_opt'0, 2, lookahead_set_119⟩]

/-- Coq `items_of_state_191`. -/
def items_of_state_191 : List (Item grammar) :=
  [⟨.Prod'declaration_specifiers_typespec_opt'2, 2, lookahead_set_119⟩]

/-- Coq `items_of_state_192`. -/
def items_of_state_192 : List (Item grammar) :=
  [⟨.Prod'declaration_specifiers_typespec_opt'1, 2, lookahead_set_119⟩]

/-- Coq `items_of_state_193`. -/
def items_of_state_193 : List (Item grammar) :=
  [⟨.Prod'declaration_specifiers'1, 2, lookahead_set_119⟩]

/-- Coq `items_of_state_194`. -/
def items_of_state_194 : List (Item grammar) :=
  [⟨.Prod'attribute_specifier'0, 0, lookahead_set_1⟩,
   ⟨.Prod'attribute_specifier'1, 0, lookahead_set_1⟩,
   ⟨.Prod'attribute_specifier'2, 0, lookahead_set_1⟩,
   ⟨.Prod'attribute_specifier'3, 0, lookahead_set_1⟩,
   ⟨.Prod'declaration_specifiers'0, 0, lookahead_set_119⟩,
   ⟨.Prod'declaration_specifiers'1, 0, lookahead_set_119⟩,
   ⟨.Prod'declaration_specifiers'2, 0, lookahead_set_119⟩,
   ⟨.Prod'declaration_specifiers'2, 1, lookahead_set_119⟩,
   ⟨.Prod'declaration_specifiers'3, 0, lookahead_set_119⟩,
   ⟨.Prod'declaration_specifiers'4, 0, lookahead_set_119⟩,
   ⟨.Prod'enum_specifier'0, 0, lookahead_set_9⟩,
   ⟨.Prod'enum_specifier'1, 0, lookahead_set_9⟩,
   ⟨.Prod'enum_specifier'2, 0, lookahead_set_9⟩,
   ⟨.Prod'enum_specifier'3, 0, lookahead_set_9⟩,
   ⟨.Prod'enum_specifier'4, 0, lookahead_set_9⟩,
   ⟨.Prod'function_specifier'0, 0, lookahead_set_1⟩,
   ⟨.Prod'function_specifier'1, 0, lookahead_set_1⟩,
   ⟨.Prod'storage_class_specifier'0, 0, lookahead_set_1⟩,
   ⟨.Prod'storage_class_specifier'1, 0, lookahead_set_1⟩,
   ⟨.Prod'storage_class_specifier'2, 0, lookahead_set_1⟩,
   ⟨.Prod'storage_class_specifier'3, 0, lookahead_set_1⟩,
   ⟨.Prod'storage_class_specifier'4, 0, lookahead_set_1⟩,
   ⟨.Prod'struct_or_union'0, 0, lookahead_set_5⟩,
   ⟨.Prod'struct_or_union'1, 0, lookahead_set_5⟩,
   ⟨.Prod'struct_or_union_specifier'0, 0, lookahead_set_9⟩,
   ⟨.Prod'struct_or_union_specifier'1, 0, lookahead_set_9⟩,
   ⟨.Prod'struct_or_union_specifier'2, 0, lookahead_set_9⟩,
   ⟨.Prod'type_qualifier_noattr'0, 0, lookahead_set_1⟩,
   ⟨.Prod'type_qualifier_noattr'1, 0, lookahead_set_1⟩,
   ⟨.Prod'type_qualifier_noattr'2, 0, lookahead_set_1⟩,
   ⟨.Prod'type_specifier'0, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'1, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'2, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'3, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'4, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'5, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'6, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'7, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'8, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'9, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'10, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'11, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'12, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'13, 0, lookahead_set_9⟩]

/-- Coq `items_of_state_195`. -/
def items_of_state_195 : List (Item grammar) :=
  [⟨.Prod'attribute_specifier'0, 0, lookahead_set_1⟩,
   ⟨.Prod'attribute_specifier'1, 0, lookahead_set_1⟩,
   ⟨.Prod'attribute_specifier'2, 0, lookahead_set_1⟩,
   ⟨.Prod'attribute_specifier'3, 0, lookahead_set_1⟩,
   ⟨.Prod'declaration_specifiers'0, 0, lookahead_set_119⟩,
   ⟨.Prod'declaration_specifiers'0, 1, lookahead_set_119⟩,
   ⟨.Prod'declaration_specifiers'1, 0, lookahead_set_119⟩,
   ⟨.Prod'declaration_specifiers'2, 0, lookahead_set_119⟩,
   ⟨.Prod'declaration_specifiers'3, 0, lookahead_set_119⟩,
   ⟨.Prod'declaration_specifiers'4, 0, lookahead_set_119⟩,
   ⟨.Prod'enum_specifier'0, 0, lookahead_set_9⟩,
   ⟨.Prod'enum_specifier'1, 0, lookahead_set_9⟩,
   ⟨.Prod'enum_specifier'2, 0, lookahead_set_9⟩,
   ⟨.Prod'enum_specifier'3, 0, lookahead_set_9⟩,
   ⟨.Prod'enum_specifier'4, 0, lookahead_set_9⟩,
   ⟨.Prod'function_specifier'0, 0, lookahead_set_1⟩,
   ⟨.Prod'function_specifier'1, 0, lookahead_set_1⟩,
   ⟨.Prod'storage_class_specifier'0, 0, lookahead_set_1⟩,
   ⟨.Prod'storage_class_specifier'1, 0, lookahead_set_1⟩,
   ⟨.Prod'storage_class_specifier'2, 0, lookahead_set_1⟩,
   ⟨.Prod'storage_class_specifier'3, 0, lookahead_set_1⟩,
   ⟨.Prod'storage_class_specifier'4, 0, lookahead_set_1⟩,
   ⟨.Prod'struct_or_union'0, 0, lookahead_set_5⟩,
   ⟨.Prod'struct_or_union'1, 0, lookahead_set_5⟩,
   ⟨.Prod'struct_or_union_specifier'0, 0, lookahead_set_9⟩,
   ⟨.Prod'struct_or_union_specifier'1, 0, lookahead_set_9⟩,
   ⟨.Prod'struct_or_union_specifier'2, 0, lookahead_set_9⟩,
   ⟨.Prod'type_qualifier_noattr'0, 0, lookahead_set_1⟩,
   ⟨.Prod'type_qualifier_noattr'1, 0, lookahead_set_1⟩,
   ⟨.Prod'type_qualifier_noattr'2, 0, lookahead_set_1⟩,
   ⟨.Prod'type_specifier'0, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'1, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'2, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'3, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'4, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'5, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'6, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'7, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'8, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'9, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'10, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'11, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'12, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'13, 0, lookahead_set_9⟩]

/-- Coq `items_of_state_196`. -/
def items_of_state_196 : List (Item grammar) :=
  [⟨.Prod'attribute_specifier'0, 0, lookahead_set_1⟩,
   ⟨.Prod'attribute_specifier'1, 0, lookahead_set_1⟩,
   ⟨.Prod'attribute_specifier'2, 0, lookahead_set_1⟩,
   ⟨.Prod'attribute_specifier'3, 0, lookahead_set_1⟩,
   ⟨.Prod'declaration_specifiers'0, 0, lookahead_set_119⟩,
   ⟨.Prod'declaration_specifiers'1, 0, lookahead_set_119⟩,
   ⟨.Prod'declaration_specifiers'2, 0, lookahead_set_119⟩,
   ⟨.Prod'declaration_specifiers'3, 0, lookahead_set_119⟩,
   ⟨.Prod'declaration_specifiers'4, 0, lookahead_set_119⟩,
   ⟨.Prod'declaration_specifiers'4, 1, lookahead_set_119⟩,
   ⟨.Prod'enum_specifier'0, 0, lookahead_set_9⟩,
   ⟨.Prod'enum_specifier'1, 0, lookahead_set_9⟩,
   ⟨.Prod'enum_specifier'2, 0, lookahead_set_9⟩,
   ⟨.Prod'enum_specifier'3, 0, lookahead_set_9⟩,
   ⟨.Prod'enum_specifier'4, 0, lookahead_set_9⟩,
   ⟨.Prod'function_specifier'0, 0, lookahead_set_1⟩,
   ⟨.Prod'function_specifier'1, 0, lookahead_set_1⟩,
   ⟨.Prod'storage_class_specifier'0, 0, lookahead_set_1⟩,
   ⟨.Prod'storage_class_specifier'1, 0, lookahead_set_1⟩,
   ⟨.Prod'storage_class_specifier'2, 0, lookahead_set_1⟩,
   ⟨.Prod'storage_class_specifier'3, 0, lookahead_set_1⟩,
   ⟨.Prod'storage_class_specifier'4, 0, lookahead_set_1⟩,
   ⟨.Prod'struct_or_union'0, 0, lookahead_set_5⟩,
   ⟨.Prod'struct_or_union'1, 0, lookahead_set_5⟩,
   ⟨.Prod'struct_or_union_specifier'0, 0, lookahead_set_9⟩,
   ⟨.Prod'struct_or_union_specifier'1, 0, lookahead_set_9⟩,
   ⟨.Prod'struct_or_union_specifier'2, 0, lookahead_set_9⟩,
   ⟨.Prod'type_qualifier_noattr'0, 0, lookahead_set_1⟩,
   ⟨.Prod'type_qualifier_noattr'1, 0, lookahead_set_1⟩,
   ⟨.Prod'type_qualifier_noattr'2, 0, lookahead_set_1⟩,
   ⟨.Prod'type_specifier'0, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'1, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'2, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'3, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'4, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'5, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'6, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'7, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'8, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'9, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'10, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'11, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'12, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'13, 0, lookahead_set_9⟩]

/-- Coq `items_of_state_197`. -/
def items_of_state_197 : List (Item grammar) :=
  [⟨.Prod'declaration_specifiers'4, 2, lookahead_set_119⟩]

/-- Coq `items_of_state_198`. -/
def items_of_state_198 : List (Item grammar) :=
  [⟨.Prod'attribute_specifier'0, 0, lookahead_set_1⟩,
   ⟨.Prod'attribute_specifier'1, 0, lookahead_set_1⟩,
   ⟨.Prod'attribute_specifier'2, 0, lookahead_set_1⟩,
   ⟨.Prod'attribute_specifier'3, 0, lookahead_set_1⟩,
   ⟨.Prod'declaration_specifiers'0, 0, lookahead_set_119⟩,
   ⟨.Prod'declaration_specifiers'1, 0, lookahead_set_119⟩,
   ⟨.Prod'declaration_specifiers'2, 0, lookahead_set_119⟩,
   ⟨.Prod'declaration_specifiers'3, 0, lookahead_set_119⟩,
   ⟨.Prod'declaration_specifiers'3, 1, lookahead_set_119⟩,
   ⟨.Prod'declaration_specifiers'4, 0, lookahead_set_119⟩,
   ⟨.Prod'enum_specifier'0, 0, lookahead_set_9⟩,
   ⟨.Prod'enum_specifier'1, 0, lookahead_set_9⟩,
   ⟨.Prod'enum_specifier'2, 0, lookahead_set_9⟩,
   ⟨.Prod'enum_specifier'3, 0, lookahead_set_9⟩,
   ⟨.Prod'enum_specifier'4, 0, lookahead_set_9⟩,
   ⟨.Prod'function_specifier'0, 0, lookahead_set_1⟩,
   ⟨.Prod'function_specifier'1, 0, lookahead_set_1⟩,
   ⟨.Prod'storage_class_specifier'0, 0, lookahead_set_1⟩,
   ⟨.Prod'storage_class_specifier'1, 0, lookahead_set_1⟩,
   ⟨.Prod'storage_class_specifier'2, 0, lookahead_set_1⟩,
   ⟨.Prod'storage_class_specifier'3, 0, lookahead_set_1⟩,
   ⟨.Prod'storage_class_specifier'4, 0, lookahead_set_1⟩,
   ⟨.Prod'struct_or_union'0, 0, lookahead_set_5⟩,
   ⟨.Prod'struct_or_union'1, 0, lookahead_set_5⟩,
   ⟨.Prod'struct_or_union_specifier'0, 0, lookahead_set_9⟩,
   ⟨.Prod'struct_or_union_specifier'1, 0, lookahead_set_9⟩,
   ⟨.Prod'struct_or_union_specifier'2, 0, lookahead_set_9⟩,
   ⟨.Prod'type_qualifier_noattr'0, 0, lookahead_set_1⟩,
   ⟨.Prod'type_qualifier_noattr'1, 0, lookahead_set_1⟩,
   ⟨.Prod'type_qualifier_noattr'2, 0, lookahead_set_1⟩,
   ⟨.Prod'type_specifier'0, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'1, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'2, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'3, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'4, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'5, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'6, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'7, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'8, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'9, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'10, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'11, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'12, 0, lookahead_set_9⟩,
   ⟨.Prod'type_specifier'13, 0, lookahead_set_9⟩]

/-- Coq `items_of_state_199`. -/
def items_of_state_199 : List (Item grammar) :=
  [⟨.Prod'declaration_specifiers'3, 2, lookahead_set_119⟩]

/-- Coq `items_of_state_200`. -/
def items_of_state_200 : List (Item grammar) :=
  [⟨.Prod'declaration_specifiers'0, 2, lookahead_set_119⟩]

/-- Coq `items_of_state_201`. -/
def items_of_state_201 : List (Item grammar) :=
  [⟨.Prod'declaration_specifiers'2, 2, lookahead_set_119⟩]

/-- Coq `items_of_state_202`. -/
def items_of_state_202 : List (Item grammar) :=
  [⟨.Prod'direct_declarator'9, 3, lookahead_set_110⟩]

/-- Coq `items_of_state_203`. -/
def items_of_state_203 : List (Item grammar) :=
  [⟨.Prod'direct_declarator'9, 4, lookahead_set_110⟩]

/-- Coq `items_of_state_204`. -/
def items_of_state_204 : List (Item grammar) :=
  [⟨.Prod'parameter_list'1, 1, lookahead_set_28⟩,
   ⟨.Prod'parameter_type_list'0, 1, lookahead_set_40⟩,
   ⟨.Prod'parameter_type_list'1, 1, lookahead_set_40⟩]

/-- Coq `items_of_state_205`. -/
def items_of_state_205 : List (Item grammar) :=
  [⟨.Prod'attribute_specifier'0, 0, lookahead_set_1⟩,
   ⟨.Prod'attribute_specifier'1, 0, lookahead_set_1⟩,
   ⟨.Prod'attribute_specifier'2, 0, lookahead_set_1⟩,
   ⟨.Prod'attribute_specifier'3, 0, lookahead_set_1⟩,
   ⟨.Prod'declaration_specifiers'0, 0, lookahead_set_117⟩,
   ⟨.Prod'declaration_specifiers'1, 0, lookahead_set_117⟩,
   ⟨.Prod'declaration_specifiers'2, 0, lookahead_set_117⟩,
   ⟨.Prod'declaration_specifiers'3, 0, lookahead_set_117⟩,
   ⟨.Prod'declaration_specifiers'4, 0, lookahead_set_117⟩,
   ⟨.Prod'enum_specifier'0, 0, lookahead_set_118⟩,
   ⟨.Prod'enum_specifier'1, 0, lookahead_set_118⟩,
   ⟨.Prod'enum_specifier'2, 0, lookahead_set_118⟩,
   ⟨.Prod'enum_specifier'3, 0, lookahead_set_118⟩,
   ⟨.Prod'enum_specifier'4, 0, lookahead_set_118⟩,
   ⟨.Prod'function_specifier'0, 0, lookahead_set_1⟩,
   ⟨.Prod'function_specifier'1, 0, lookahead_set_1⟩,
   ⟨.Prod'parameter_declaration'0, 0, lookahead_set_28⟩,
   ⟨.Prod'parameter_declaration'1, 0, lookahead_set_28⟩,
   ⟨.Prod'parameter_declaration'2, 0, lookahead_set_28⟩,
   ⟨.Prod'parameter_list'1, 2, lookahead_set_28⟩,
   ⟨.Prod'parameter_type_list'1, 2, lookahead_set_40⟩,
   ⟨.Prod'storage_class_specifier'0, 0, lookahead_set_1⟩,
   ⟨.Prod'storage_class_specifier'1, 0, lookahead_set_1⟩,
   ⟨.Prod'storage_class_specifier'2, 0, lookahead_set_1⟩,
   ⟨.Prod'storage_class_specifier'3, 0, lookahead_set_1⟩,
   ⟨.Prod'storage_class_specifier'4, 0, lookahead_set_1⟩,
   ⟨.Prod'struct_or_union'0, 0, lookahead_set_5⟩,
   ⟨.Prod'struct_or_union'1, 0, lookahead_set_5⟩,
   ⟨.Prod'struct_or_union_specifier'0, 0, lookahead_set_118⟩,
   ⟨.Prod'struct_or_union_specifier'1, 0, lookahead_set_118⟩,
   ⟨.Prod'struct_or_union_specifier'2, 0, lookahead_set_118⟩,
   ⟨.Prod'type_qualifier_noattr'0, 0, lookahead_set_1⟩,
   ⟨.Prod'type_qualifier_noattr'1, 0, lookahead_set_1⟩,
   ⟨.Prod'type_qualifier_noattr'2, 0, lookahead_set_1⟩,
   ⟨.Prod'type_specifier'0, 0, lookahead_set_118⟩,
   ⟨.Prod'type_specifier'1, 0, lookahead_set_118⟩,
   ⟨.Prod'type_specifier'2, 0, lookahead_set_118⟩,
   ⟨.Prod'type_specifier'3, 0, lookahead_set_118⟩,
   ⟨.Prod'type_specifier'4, 0, lookahead_set_118⟩,
   ⟨.Prod'type_specifier'5, 0, lookahead_set_118⟩,
   ⟨.Prod'type_specifier'6, 0, lookahead_set_118⟩,
   ⟨.Prod'type_specifier'7, 0, lookahead_set_118⟩,
   ⟨.Prod'type_specifier'8, 0, lookahead_set_118⟩,
   ⟨.Prod'type_specifier'9, 0, lookahead_set_118⟩,
   ⟨.Prod'type_specifier'10, 0, lookahead_set_118⟩,
   ⟨.Prod'type_specifier'11, 0, lookahead_set_118⟩,
   ⟨.Prod'type_specifier'12, 0, lookahead_set_118⟩,
   ⟨.Prod'type_specifier'13, 0, lookahead_set_118⟩]

/-- Coq `items_of_state_206`. -/
def items_of_state_206 : List (Item grammar) :=
  [⟨.Prod'parameter_type_list'1, 3, lookahead_set_40⟩]

/-- Coq `items_of_state_207`. -/
def items_of_state_207 : List (Item grammar) :=
  [⟨.Prod'parameter_list'1, 3, lookahead_set_28⟩]

/-- Coq `items_of_state_208`. -/
def items_of_state_208 : List (Item grammar) :=
  [⟨.Prod'abstract_declarator'0, 0, lookahead_set_28⟩,
   ⟨.Prod'abstract_declarator'1, 0, lookahead_set_28⟩,
   ⟨.Prod'abstract_declarator'2, 0, lookahead_set_28⟩,
   ⟨.Prod'declarator'0, 0, lookahead_set_28⟩,
   ⟨.Prod'declarator_noattrend'0, 0, lookahead_set_120⟩,
   ⟨.Prod'declarator_noattrend'1, 0, lookahead_set_120⟩,
   ⟨.Prod'direct_abstract_declarator'0, 0, lookahead_set_121⟩,
   ⟨.Prod'direct_abstract_declarator'1, 0, lookahead_set_121⟩,
   ⟨.Prod'direct_abstract_declarator'2, 0, lookahead_set_121⟩,
   ⟨.Prod'direct_abstract_declarator'3, 0, lookahead_set_121⟩,
   ⟨.Prod'direct_abstract_declarator'4, 0, lookahead_set_121⟩,
   ⟨.Prod'direct_abstract_declarator'5, 0, lookahead_set_121⟩,
   ⟨.Prod'direct_abstract_declarator'6, 0, lookahead_set_121⟩,
   ⟨.Prod'direct_abstract_declarator'7, 0, lookahead_set_121⟩,
   ⟨.Prod'direct_abstract_declarator'8, 0, lookahead_set_121⟩,
   ⟨.Prod'direct_abstract_declarator'9, 0, lookahead_set_121⟩,
   ⟨.Prod'direct_abstract_declarator'10, 0, lookahead_set_121⟩,
   ⟨.Prod'direct_abstract_declarator'11, 0, lookahead_set_121⟩,
   ⟨.Prod'direct_abstract_declarator'12, 0, lookahead_set_121⟩,
   ⟨.Prod'direct_abstract_declarator'13, 0, lookahead_set_121⟩,
   ⟨.Prod'direct_abstract_declarator'14, 0, lookahead_set_121⟩,
   ⟨.Prod'direct_abstract_declarator'15, 0, lookahead_set_121⟩,
   ⟨.Prod'direct_abstract_declarator'16, 0, lookahead_set_121⟩,
   ⟨.Prod'direct_abstract_declarator'17, 0, lookahead_set_121⟩,
   ⟨.Prod'direct_abstract_declarator'18, 0, lookahead_set_121⟩,
   ⟨.Prod'direct_declarator'0, 0, lookahead_set_122⟩,
   ⟨.Prod'direct_declarator'1, 0, lookahead_set_122⟩,
   ⟨.Prod'direct_declarator'2, 0, lookahead_set_122⟩,
   ⟨.Prod'direct_declarator'3, 0, lookahead_set_122⟩,
   ⟨.Prod'direct_declarator'4, 0, lookahead_set_122⟩,
   ⟨.Prod'direct_declarator'5, 0, lookahead_set_122⟩,
   ⟨.Prod'direct_declarator'6, 0, lookahead_set_122⟩,
   ⟨.Prod'direct_declarator'7, 0, lookahead_set_122⟩,
   ⟨.Prod'direct_declarator'8, 0, lookahead_set_122⟩,
   ⟨.Prod'direct_declarator'9, 0, lookahead_set_122⟩,
   ⟨.Prod'direct_declarator'10, 0, lookahead_set_122⟩,
   ⟨.Prod'direct_declarator'11, 0, lookahead_set_122⟩,
   ⟨.Prod'parameter_declaration'0, 1, lookahead_set_28⟩,
   ⟨.Prod'parameter_declaration'1, 1, lookahead_set_28⟩,
   ⟨.Prod'parameter_declaration'2, 1, lookahead_set_28⟩,
   ⟨.Prod'pointer'0, 0, lookahead_set_123⟩,
   ⟨.Prod'pointer'1, 0, lookahead_set_123⟩,
   ⟨.Prod'pointer'2, 0, lookahead_set_123⟩,
   ⟨.Prod'pointer'3, 0, lookahead_set_123⟩]

/-- Coq `items_of_state_209`. -/
def items_of_state_209 : List (Item grammar) :=
  [⟨.Prod'abstract_declarator'0, 0, lookahead_set_40⟩,
   ⟨.Prod'abstract_declarator'1, 0, lookahead_set_40⟩,
   ⟨.Prod'abstract_declarator'2, 0, lookahead_set_40⟩,
   ⟨.Prod'attribute_specifier'0, 0, lookahead_set_1⟩,
   ⟨.Prod'attribute_specifier'1, 0, lookahead_set_1⟩,
   ⟨.Prod'attribute_specifier'2, 0, lookahead_set_1⟩,
   ⟨.Prod'attribute_specifier'3, 0, lookahead_set_1⟩,
   ⟨.Prod'declaration_specifiers'0, 0, lookahead_set_117⟩,
   ⟨.Prod'declaration_specifiers'1, 0, lookahead_set_117⟩,
   ⟨.Prod'declaration_specifiers'2, 0, lookahead_set_117⟩,
   ⟨.Prod'declaration_specifiers'3, 0, lookahead_set_117⟩,
   ⟨.Prod'declaration_specifiers'4, 0, lookahead_set_117⟩,
   ⟨.Prod'declarator'0, 0, lookahead_set_40⟩,
   ⟨.Prod'declarator_noattrend'0, 0, lookahead_set_114⟩,
   ⟨.Prod'declarator_noattrend'1, 0, lookahead_set_114⟩,
   ⟨.Prod'direct_abstract_declarator'0, 0, lookahead_set_124⟩,
   ⟨.Prod'direct_abstract_declarator'0, 1, lookahead_set_121⟩,
   ⟨.Prod'direct_abstract_declarator'1, 0, lookahead_set_124⟩,
   ⟨.Prod'direct_abstract_declarator'2, 0, lookahead_set_124⟩,
   ⟨.Prod'direct_abstract_declarator'3, 0, lookahead_set_124⟩,
   ⟨.Prod'direct_abstract_declarator'4, 0, lookahead_set_124⟩,
   ⟨.Prod'direct_abstract_declarator'5, 0, lookahead_set_124⟩,
   ⟨.Prod'direct_abstract_declarator'6, 0, lookahead_set_124⟩,
   ⟨.Prod'direct_abstract_declarator'7, 0, lookahead_set_124⟩,
   ⟨.Prod'direct_abstract_declarator'8, 0, lookahead_set_124⟩,
   ⟨.Prod'direct_abstract_declarator'9, 0, lookahead_set_124⟩,
   ⟨.Prod'direct_abstract_declarator'10, 0, lookahead_set_124⟩,
   ⟨.Prod'direct_abstract_declarator'11, 0, lookahead_set_124⟩,
   ⟨.Prod'direct_abstract_declarator'12, 0, lookahead_set_124⟩,
   ⟨.Prod'direct_abstract_declarator'13, 0, lookahead_set_124⟩,
   ⟨.Prod'direct_abstract_declarator'14, 0, lookahead_set_124⟩,
   ⟨.Prod'direct_abstract_declarator'15, 0, lookahead_set_124⟩,
   ⟨.Prod'direct_abstract_declarator'16, 0, lookahead_set_124⟩,
   ⟨.Prod'direct_abstract_declarator'16, 1, lookahead_set_121⟩,
   ⟨.Prod'direct_abstract_declarator'17, 0, lookahead_set_124⟩,
   ⟨.Prod'direct_abstract_declarator'18, 0, lookahead_set_124⟩,
   ⟨.Prod'direct_abstract_declarator'18, 1, lookahead_set_121⟩,
   ⟨.Prod'direct_declarator'0, 0, lookahead_set_115⟩,
   ⟨.Prod'direct_declarator'1, 0, lookahead_set_115⟩,
   ⟨.Prod'direct_declarator'1, 1, lookahead_set_122⟩,
   ⟨.Prod'direct_declarator'2, 0, lookahead_set_115⟩,
   ⟨.Prod'direct_declarator'3, 0, lookahead_set_115⟩,
   ⟨.Prod'direct_declarator'4, 0, lookahead_set_115⟩,
   ⟨.Prod'direct_declarator'5, 0, lookahead_set_115⟩,
   ⟨.Prod'direct_declarator'6, 0, lookahead_set_115⟩,
   ⟨.Prod'direct_declarator'7, 0, lookahead_set_115⟩,
   ⟨.Prod'direct_declarator'8, 0, lookahead_set_115⟩,
   ⟨.Prod'direct_declarator'9, 0, lookahead_set_115⟩,
   ⟨.Prod'direct_declarator'10, 0, lookahead_set_115⟩,
   ⟨.Prod'direct_declarator'11, 0, lookahead_set_115⟩,
   ⟨.Prod'enum_specifier'0, 0, lookahead_set_118⟩,
   ⟨.Prod'enum_specifier'1, 0, lookahead_set_118⟩,
   ⟨.Prod'enum_specifier'2, 0, lookahead_set_118⟩,
   ⟨.Prod'enum_specifier'3, 0, lookahead_set_118⟩,
   ⟨.Prod'enum_specifier'4, 0, lookahead_set_118⟩,
   ⟨.Prod'function_specifier'0, 0, lookahead_set_1⟩,
   ⟨.Prod'function_specifier'1, 0, lookahead_set_1⟩,
   ⟨.Prod'parameter_declaration'0, 0, lookahead_set_28⟩,
   ⟨.Prod'parameter_declaration'1, 0, lookahead_set_28⟩,
   ⟨.Prod'parameter_declaration'2, 0, lookahead_set_28⟩,
   ⟨.Prod'parameter_list'0, 0, lookahead_set_28⟩,
   ⟨.Prod'parameter_list'1, 0, lookahead_set_28⟩,
   ⟨.Prod'parameter_type_list'0, 0, lookahead_set_40⟩,
   ⟨.Prod'parameter_type_list'1, 0, lookahead_set_40⟩,
   ⟨.Prod'pointer'0, 0, lookahead_set_125⟩,
   ⟨.Prod'pointer'1, 0, lookahead_set_125⟩,
   ⟨.Prod'pointer'2, 0, lookahead_set_125⟩,
   ⟨.Prod'pointer'3, 0, lookahead_set_125⟩,
   ⟨.Prod'storage_class_specifier'0, 0, lookahead_set_1⟩,
   ⟨.Prod'storage_class_specifier'1, 0, lookahead_set_1⟩,
   ⟨.Prod'storage_class_specifier'2, 0, lookahead_set_1⟩,
   ⟨.Prod'storage_class_specifier'3, 0, lookahead_set_1⟩,
   ⟨.Prod'storage_class_specifier'4, 0, lookahead_set_1⟩,
   ⟨.Prod'struct_or_union'0, 0, lookahead_set_5⟩,
   ⟨.Prod'struct_or_union'1, 0, lookahead_set_5⟩,
   ⟨.Prod'struct_or_union_specifier'0, 0, lookahead_set_118⟩,
   ⟨.Prod'struct_or_union_specifier'1, 0, lookahead_set_118⟩,
   ⟨.Prod'struct_or_union_specifier'2, 0, lookahead_set_118⟩,
   ⟨.Prod'type_qualifier_noattr'0, 0, lookahead_set_1⟩,
   ⟨.Prod'type_qualifier_noattr'1, 0, lookahead_set_1⟩,
   ⟨.Prod'type_qualifier_noattr'2, 0, lookahead_set_1⟩,
   ⟨.Prod'type_specifier'0, 0, lookahead_set_118⟩,
   ⟨.Prod'type_specifier'1, 0, lookahead_set_118⟩,
   ⟨.Prod'type_specifier'2, 0, lookahead_set_118⟩,
   ⟨.Prod'type_specifier'3, 0, lookahead_set_118⟩,
   ⟨.Prod'type_specifier'4, 0, lookahead_set_118⟩,
   ⟨.Prod'type_specifier'5, 0, lookahead_set_118⟩,
   ⟨.Prod'type_specifier'6, 0, lookahead_set_118⟩,
   ⟨.Prod'type_specifier'7, 0, lookahead_set_118⟩,
   ⟨.Prod'type_specifier'8, 0, lookahead_set_118⟩,
   ⟨.Prod'type_specifier'9, 0, lookahead_set_118⟩,
   ⟨.Prod'type_specifier'10, 0, lookahead_set_118⟩,
   ⟨.Prod'type_specifier'11, 0, lookahead_set_118⟩,
   ⟨.Prod'type_specifier'12, 0, lookahead_set_118⟩,
   ⟨.Prod'type_specifier'13, 0, lookahead_set_118⟩]

/-- Coq `items_of_state_210`. -/
def items_of_state_210 : List (Item grammar) :=
  [⟨.Prod'direct_abstract_declarator'18, 2, lookahead_set_126⟩]

/-- Coq `items_of_state_211`. -/
def items_of_state_211 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_127⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_127⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_128⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_128⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_128⟩,
   ⟨.Prod'assignment_expression'0, 0, lookahead_set_129⟩,
   ⟨.Prod'assignment_expression'1, 0, lookahead_set_129⟩,
   ⟨.Prod'attribute_specifier'0, 0, lookahead_set_130⟩,
   ⟨.Prod'attribute_specifier'1, 0, lookahead_set_130⟩,
   ⟨.Prod'attribute_specifier'2, 0, lookahead_set_130⟩,
   ⟨.Prod'attribute_specifier'3, 0, lookahead_set_130⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_131⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_131⟩,
   ⟨.Prod'conditional_expression'0, 0, lookahead_set_129⟩,
   ⟨.Prod'conditional_expression'1, 0, lookahead_set_129⟩,
   ⟨.Prod'direct_abstract_declarator'2, 1, lookahead_set_126⟩,
   ⟨.Prod'direct_abstract_declarator'4, 1, lookahead_set_126⟩,
   ⟨.Prod'direct_abstract_declarator'6, 1, lookahead_set_126⟩,
   ⟨.Prod'direct_abstract_declarator'8, 1, lookahead_set_126⟩,
   ⟨.Prod'direct_abstract_declarator'10, 1, lookahead_set_126⟩,
   ⟨.Prod'direct_abstract_declarator'12, 1, lookahead_set_126⟩,
   ⟨.Prod'direct_abstract_declarator'14, 1, lookahead_set_126⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_132⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_132⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_132⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_133⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_133⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_134⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_135⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_135⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_136⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_136⟩,
   ⟨.Prod'logical_OR_expression'0, 0, lookahead_set_137⟩,
   ⟨.Prod'logical_OR_expression'1, 0, lookahead_set_137⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_131⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_131⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_131⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_131⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_134⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_134⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_134⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_134⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_134⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_134⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_138⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_138⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_138⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_138⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_138⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_139⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_139⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_139⟩,
   ⟨.Prod'type_qualifier'0, 0, lookahead_set_130⟩,
   ⟨.Prod'type_qualifier'1, 0, lookahead_set_130⟩,
   ⟨.Prod'type_qualifier_list'0, 0, lookahead_set_130⟩,
   ⟨.Prod'type_qualifier_list'1, 0, lookahead_set_130⟩,
   ⟨.Prod'type_qualifier_noattr'0, 0, lookahead_set_130⟩,
   ⟨.Prod'type_qualifier_noattr'1, 0, lookahead_set_130⟩,
   ⟨.Prod'type_qualifier_noattr'2, 0, lookahead_set_130⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_140⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_140⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_140⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_140⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_140⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_140⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_140⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_212`. -/
def items_of_state_212 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_127⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_127⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_128⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_128⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_128⟩,
   ⟨.Prod'assignment_expression'0, 0, lookahead_set_129⟩,
   ⟨.Prod'assignment_expression'1, 0, lookahead_set_129⟩,
   ⟨.Prod'attribute_specifier'0, 0, lookahead_set_141⟩,
   ⟨.Prod'attribute_specifier'1, 0, lookahead_set_141⟩,
   ⟨.Prod'attribute_specifier'2, 0, lookahead_set_141⟩,
   ⟨.Prod'attribute_specifier'3, 0, lookahead_set_141⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_131⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_131⟩,
   ⟨.Prod'conditional_expression'0, 0, lookahead_set_129⟩,
   ⟨.Prod'conditional_expression'1, 0, lookahead_set_129⟩,
   ⟨.Prod'direct_abstract_declarator'10, 2, lookahead_set_126⟩,
   ⟨.Prod'direct_abstract_declarator'12, 2, lookahead_set_126⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_132⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_132⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_132⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_133⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_133⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_134⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_135⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_135⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_136⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_136⟩,
   ⟨.Prod'logical_OR_expression'0, 0, lookahead_set_137⟩,
   ⟨.Prod'logical_OR_expression'1, 0, lookahead_set_137⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_131⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_131⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_131⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_131⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_134⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_134⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_134⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_134⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_134⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_134⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_138⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_138⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_138⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_138⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_138⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_139⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_139⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_139⟩,
   ⟨.Prod'type_qualifier'0, 0, lookahead_set_141⟩,
   ⟨.Prod'type_qualifier'1, 0, lookahead_set_141⟩,
   ⟨.Prod'type_qualifier_list'0, 0, lookahead_set_141⟩,
   ⟨.Prod'type_qualifier_list'1, 0, lookahead_set_141⟩,
   ⟨.Prod'type_qualifier_noattr'0, 0, lookahead_set_141⟩,
   ⟨.Prod'type_qualifier_noattr'1, 0, lookahead_set_141⟩,
   ⟨.Prod'type_qualifier_noattr'2, 0, lookahead_set_141⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_140⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_140⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_140⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_140⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_140⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_140⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_140⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_213`. -/
def items_of_state_213 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_127⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_127⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_128⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_128⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_128⟩,
   ⟨.Prod'assignment_expression'0, 0, lookahead_set_129⟩,
   ⟨.Prod'assignment_expression'1, 0, lookahead_set_129⟩,
   ⟨.Prod'attribute_specifier'0, 0, lookahead_set_141⟩,
   ⟨.Prod'attribute_specifier'1, 0, lookahead_set_141⟩,
   ⟨.Prod'attribute_specifier'2, 0, lookahead_set_141⟩,
   ⟨.Prod'attribute_specifier'3, 0, lookahead_set_141⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_131⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_131⟩,
   ⟨.Prod'conditional_expression'0, 0, lookahead_set_129⟩,
   ⟨.Prod'conditional_expression'1, 0, lookahead_set_129⟩,
   ⟨.Prod'direct_abstract_declarator'10, 3, lookahead_set_126⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_132⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_132⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_132⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_133⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_133⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_134⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_135⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_135⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_136⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_136⟩,
   ⟨.Prod'logical_OR_expression'0, 0, lookahead_set_137⟩,
   ⟨.Prod'logical_OR_expression'1, 0, lookahead_set_137⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_131⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_131⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_131⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_131⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_134⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_134⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_134⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_134⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_134⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_134⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_138⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_138⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_138⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_138⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_138⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_139⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_139⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_139⟩,
   ⟨.Prod'type_qualifier'0, 0, lookahead_set_141⟩,
   ⟨.Prod'type_qualifier'1, 0, lookahead_set_141⟩,
   ⟨.Prod'type_qualifier_list'1, 1, lookahead_set_141⟩,
   ⟨.Prod'type_qualifier_noattr'0, 0, lookahead_set_141⟩,
   ⟨.Prod'type_qualifier_noattr'1, 0, lookahead_set_141⟩,
   ⟨.Prod'type_qualifier_noattr'2, 0, lookahead_set_141⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_140⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_140⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_140⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_140⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_140⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_140⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_140⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_214`. -/
def items_of_state_214 : List (Item grammar) :=
  [⟨.Prod'direct_abstract_declarator'10, 4, lookahead_set_126⟩]

/-- Coq `items_of_state_215`. -/
def items_of_state_215 : List (Item grammar) :=
  [⟨.Prod'direct_abstract_declarator'10, 5, lookahead_set_126⟩]

/-- Coq `items_of_state_216`. -/
def items_of_state_216 : List (Item grammar) :=
  [⟨.Prod'direct_abstract_declarator'12, 3, lookahead_set_126⟩]

/-- Coq `items_of_state_217`. -/
def items_of_state_217 : List (Item grammar) :=
  [⟨.Prod'direct_abstract_declarator'12, 4, lookahead_set_126⟩]

/-- Coq `items_of_state_218`. -/
def items_of_state_218 : List (Item grammar) :=
  [⟨.Prod'direct_abstract_declarator'8, 2, lookahead_set_126⟩]

/-- Coq `items_of_state_219`. -/
def items_of_state_219 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_127⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_127⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_128⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_128⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_128⟩,
   ⟨.Prod'assignment_expression'0, 0, lookahead_set_129⟩,
   ⟨.Prod'assignment_expression'1, 0, lookahead_set_129⟩,
   ⟨.Prod'attribute_specifier'0, 0, lookahead_set_130⟩,
   ⟨.Prod'attribute_specifier'1, 0, lookahead_set_130⟩,
   ⟨.Prod'attribute_specifier'2, 0, lookahead_set_130⟩,
   ⟨.Prod'attribute_specifier'3, 0, lookahead_set_130⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_131⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_131⟩,
   ⟨.Prod'conditional_expression'0, 0, lookahead_set_129⟩,
   ⟨.Prod'conditional_expression'1, 0, lookahead_set_129⟩,
   ⟨.Prod'direct_abstract_declarator'2, 2, lookahead_set_126⟩,
   ⟨.Prod'direct_abstract_declarator'6, 2, lookahead_set_126⟩,
   ⟨.Prod'direct_abstract_declarator'14, 2, lookahead_set_126⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_132⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_132⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_132⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_133⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_133⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_134⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_135⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_135⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_136⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_136⟩,
   ⟨.Prod'logical_OR_expression'0, 0, lookahead_set_137⟩,
   ⟨.Prod'logical_OR_expression'1, 0, lookahead_set_137⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_131⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_131⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_131⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_131⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_134⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_134⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_134⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_134⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_134⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_134⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_138⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_138⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_138⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_138⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_138⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_139⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_139⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_139⟩,
   ⟨.Prod'type_qualifier'0, 0, lookahead_set_130⟩,
   ⟨.Prod'type_qualifier'1, 0, lookahead_set_130⟩,
   ⟨.Prod'type_qualifier_list'1, 1, lookahead_set_130⟩,
   ⟨.Prod'type_qualifier_noattr'0, 0, lookahead_set_130⟩,
   ⟨.Prod'type_qualifier_noattr'1, 0, lookahead_set_130⟩,
   ⟨.Prod'type_qualifier_noattr'2, 0, lookahead_set_130⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_140⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_140⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_140⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_140⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_140⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_140⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_140⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_220`. -/
def items_of_state_220 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_127⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_127⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_128⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_128⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_128⟩,
   ⟨.Prod'assignment_expression'0, 0, lookahead_set_129⟩,
   ⟨.Prod'assignment_expression'1, 0, lookahead_set_129⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_131⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_131⟩,
   ⟨.Prod'conditional_expression'0, 0, lookahead_set_129⟩,
   ⟨.Prod'conditional_expression'1, 0, lookahead_set_129⟩,
   ⟨.Prod'direct_abstract_declarator'14, 3, lookahead_set_126⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_132⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_132⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_132⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_133⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_133⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_134⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_135⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_135⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_136⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_136⟩,
   ⟨.Prod'logical_OR_expression'0, 0, lookahead_set_137⟩,
   ⟨.Prod'logical_OR_expression'1, 0, lookahead_set_137⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_131⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_131⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_131⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_131⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_134⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_134⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_134⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_134⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_134⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_134⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_138⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_138⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_138⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_138⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_138⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_139⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_139⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_139⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_140⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_140⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_140⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_140⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_140⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_140⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_140⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_221`. -/
def items_of_state_221 : List (Item grammar) :=
  [⟨.Prod'direct_abstract_declarator'14, 4, lookahead_set_126⟩]

/-- Coq `items_of_state_222`. -/
def items_of_state_222 : List (Item grammar) :=
  [⟨.Prod'direct_abstract_declarator'14, 5, lookahead_set_126⟩]

/-- Coq `items_of_state_223`. -/
def items_of_state_223 : List (Item grammar) :=
  [⟨.Prod'direct_abstract_declarator'6, 3, lookahead_set_126⟩]

/-- Coq `items_of_state_224`. -/
def items_of_state_224 : List (Item grammar) :=
  [⟨.Prod'direct_abstract_declarator'2, 3, lookahead_set_126⟩]

/-- Coq `items_of_state_225`. -/
def items_of_state_225 : List (Item grammar) :=
  [⟨.Prod'direct_abstract_declarator'2, 4, lookahead_set_126⟩]

/-- Coq `items_of_state_226`. -/
def items_of_state_226 : List (Item grammar) :=
  [⟨.Prod'direct_abstract_declarator'4, 2, lookahead_set_126⟩]

/-- Coq `items_of_state_227`. -/
def items_of_state_227 : List (Item grammar) :=
  [⟨.Prod'direct_abstract_declarator'4, 3, lookahead_set_126⟩]

/-- Coq `items_of_state_228`. -/
def items_of_state_228 : List (Item grammar) :=
  [⟨.Prod'abstract_declarator'0, 1, lookahead_set_28⟩,
   ⟨.Prod'abstract_declarator'1, 1, lookahead_set_28⟩,
   ⟨.Prod'declarator_noattrend'1, 1, lookahead_set_120⟩,
   ⟨.Prod'direct_abstract_declarator'0, 0, lookahead_set_121⟩,
   ⟨.Prod'direct_abstract_declarator'1, 0, lookahead_set_121⟩,
   ⟨.Prod'direct_abstract_declarator'2, 0, lookahead_set_121⟩,
   ⟨.Prod'direct_abstract_declarator'3, 0, lookahead_set_121⟩,
   ⟨.Prod'direct_abstract_declarator'4, 0, lookahead_set_121⟩,
   ⟨.Prod'direct_abstract_declarator'5, 0, lookahead_set_121⟩,
   ⟨.Prod'direct_abstract_declarator'6, 0, lookahead_set_121⟩,
   ⟨.Prod'direct_abstract_declarator'7, 0, lookahead_set_121⟩,
   ⟨.Prod'direct_abstract_declarator'8, 0, lookahead_set_121⟩,
   ⟨.Prod'direct_abstract_declarator'9, 0, lookahead_set_121⟩,
   ⟨.Prod'direct_abstract_declarator'10, 0, lookahead_set_121⟩,
   ⟨.Prod'direct_abstract_declarator'11, 0, lookahead_set_121⟩,
   ⟨.Prod'direct_abstract_declarator'12, 0, lookahead_set_121⟩,
   ⟨.Prod'direct_abstract_declarator'13, 0, lookahead_set_121⟩,
   ⟨.Prod'direct_abstract_declarator'14, 0, lookahead_set_121⟩,
   ⟨.Prod'direct_abstract_declarator'15, 0, lookahead_set_121⟩,
   ⟨.Prod'direct_abstract_declarator'16, 0, lookahead_set_121⟩,
   ⟨.Prod'direct_abstract_declarator'17, 0, lookahead_set_121⟩,
   ⟨.Prod'direct_abstract_declarator'18, 0, lookahead_set_121⟩,
   ⟨.Prod'direct_declarator'0, 0, lookahead_set_122⟩,
   ⟨.Prod'direct_declarator'1, 0, lookahead_set_122⟩,
   ⟨.Prod'direct_declarator'2, 0, lookahead_set_122⟩,
   ⟨.Prod'direct_declarator'3, 0, lookahead_set_122⟩,
   ⟨.Prod'direct_declarator'4, 0, lookahead_set_122⟩,
   ⟨.Prod'direct_declarator'5, 0, lookahead_set_122⟩,
   ⟨.Prod'direct_declarator'6, 0, lookahead_set_122⟩,
   ⟨.Prod'direct_declarator'7, 0, lookahead_set_122⟩,
   ⟨.Prod'direct_declarator'8, 0, lookahead_set_122⟩,
   ⟨.Prod'direct_declarator'9, 0, lookahead_set_122⟩,
   ⟨.Prod'direct_declarator'10, 0, lookahead_set_122⟩,
   ⟨.Prod'direct_declarator'11, 0, lookahead_set_122⟩]

/-- Coq `items_of_state_229`. -/
def items_of_state_229 : List (Item grammar) :=
  [⟨.Prod'abstract_declarator'1, 2, lookahead_set_142⟩,
   ⟨.Prod'direct_abstract_declarator'1, 1, lookahead_set_126⟩,
   ⟨.Prod'direct_abstract_declarator'3, 1, lookahead_set_126⟩,
   ⟨.Prod'direct_abstract_declarator'5, 1, lookahead_set_126⟩,
   ⟨.Prod'direct_abstract_declarator'7, 1, lookahead_set_126⟩,
   ⟨.Prod'direct_abstract_declarator'9, 1, lookahead_set_126⟩,
   ⟨.Prod'direct_abstract_declarator'11, 1, lookahead_set_126⟩,
   ⟨.Prod'direct_abstract_declarator'13, 1, lookahead_set_126⟩,
   ⟨.Prod'direct_abstract_declarator'15, 1, lookahead_set_126⟩,
   ⟨.Prod'direct_abstract_declarator'17, 1, lookahead_set_126⟩]

/-- Coq `items_of_state_230`. -/
def items_of_state_230 : List (Item grammar) :=
  [⟨.Prod'attribute_specifier'0, 0, lookahead_set_1⟩,
   ⟨.Prod'attribute_specifier'1, 0, lookahead_set_1⟩,
   ⟨.Prod'attribute_specifier'2, 0, lookahead_set_1⟩,
   ⟨.Prod'attribute_specifier'3, 0, lookahead_set_1⟩,
   ⟨.Prod'declaration_specifiers'0, 0, lookahead_set_117⟩,
   ⟨.Prod'declaration_specifiers'1, 0, lookahead_set_117⟩,
   ⟨.Prod'declaration_specifiers'2, 0, lookahead_set_117⟩,
   ⟨.Prod'declaration_specifiers'3, 0, lookahead_set_117⟩,
   ⟨.Prod'declaration_specifiers'4, 0, lookahead_set_117⟩,
   ⟨.Prod'direct_abstract_declarator'15, 2, lookahead_set_126⟩,
   ⟨.Prod'direct_abstract_declarator'17, 2, lookahead_set_126⟩,
   ⟨.Prod'enum_specifier'0, 0, lookahead_set_118⟩,
   ⟨.Prod'enum_specifier'1, 0, lookahead_set_118⟩,
   ⟨.Prod'enum_specifier'2, 0, lookahead_set_118⟩,
   ⟨.Prod'enum_specifier'3, 0, lookahead_set_118⟩,
   ⟨.Prod'enum_specifier'4, 0, lookahead_set_118⟩,
   ⟨.Prod'function_specifier'0, 0, lookahead_set_1⟩,
   ⟨.Prod'function_specifier'1, 0, lookahead_set_1⟩,
   ⟨.Prod'parameter_declaration'0, 0, lookahead_set_28⟩,
   ⟨.Prod'parameter_declaration'1, 0, lookahead_set_28⟩,
   ⟨.Prod'parameter_declaration'2, 0, lookahead_set_28⟩,
   ⟨.Prod'parameter_list'0, 0, lookahead_set_28⟩,
   ⟨.Prod'parameter_list'1, 0, lookahead_set_28⟩,
   ⟨.Prod'parameter_type_list'0, 0, lookahead_set_40⟩,
   ⟨.Prod'parameter_type_list'1, 0, lookahead_set_40⟩,
   ⟨.Prod'storage_class_specifier'0, 0, lookahead_set_1⟩,
   ⟨.Prod'storage_class_specifier'1, 0, lookahead_set_1⟩,
   ⟨.Prod'storage_class_specifier'2, 0, lookahead_set_1⟩,
   ⟨.Prod'storage_class_specifier'3, 0, lookahead_set_1⟩,
   ⟨.Prod'storage_class_specifier'4, 0, lookahead_set_1⟩,
   ⟨.Prod'struct_or_union'0, 0, lookahead_set_5⟩,
   ⟨.Prod'struct_or_union'1, 0, lookahead_set_5⟩,
   ⟨.Prod'struct_or_union_specifier'0, 0, lookahead_set_118⟩,
   ⟨.Prod'struct_or_union_specifier'1, 0, lookahead_set_118⟩,
   ⟨.Prod'struct_or_union_specifier'2, 0, lookahead_set_118⟩,
   ⟨.Prod'type_qualifier_noattr'0, 0, lookahead_set_1⟩,
   ⟨.Prod'type_qualifier_noattr'1, 0, lookahead_set_1⟩,
   ⟨.Prod'type_qualifier_noattr'2, 0, lookahead_set_1⟩,
   ⟨.Prod'type_specifier'0, 0, lookahead_set_118⟩,
   ⟨.Prod'type_specifier'1, 0, lookahead_set_118⟩,
   ⟨.Prod'type_specifier'2, 0, lookahead_set_118⟩,
   ⟨.Prod'type_specifier'3, 0, lookahead_set_118⟩,
   ⟨.Prod'type_specifier'4, 0, lookahead_set_118⟩,
   ⟨.Prod'type_specifier'5, 0, lookahead_set_118⟩,
   ⟨.Prod'type_specifier'6, 0, lookahead_set_118⟩,
   ⟨.Prod'type_specifier'7, 0, lookahead_set_118⟩,
   ⟨.Prod'type_specifier'8, 0, lookahead_set_118⟩,
   ⟨.Prod'type_specifier'9, 0, lookahead_set_118⟩,
   ⟨.Prod'type_specifier'10, 0, lookahead_set_118⟩,
   ⟨.Prod'type_specifier'11, 0, lookahead_set_118⟩,
   ⟨.Prod'type_specifier'12, 0, lookahead_set_118⟩,
   ⟨.Prod'type_specifier'13, 0, lookahead_set_118⟩]

/-- Coq `items_of_state_231`. -/
def items_of_state_231 : List (Item grammar) :=
  [⟨.Prod'direct_abstract_declarator'17, 3, lookahead_set_126⟩]

/-- Coq `items_of_state_232`. -/
def items_of_state_232 : List (Item grammar) :=
  [⟨.Prod'direct_abstract_declarator'15, 3, lookahead_set_126⟩]

/-- Coq `items_of_state_233`. -/
def items_of_state_233 : List (Item grammar) :=
  [⟨.Prod'direct_abstract_declarator'15, 4, lookahead_set_126⟩]

/-- Coq `items_of_state_234`. -/
def items_of_state_234 : List (Item grammar) :=
  [⟨.Prod'parameter_list'0, 1, lookahead_set_28⟩]

/-- Coq `items_of_state_235`. -/
def items_of_state_235 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_127⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_127⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_128⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_128⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_128⟩,
   ⟨.Prod'assignment_expression'0, 0, lookahead_set_129⟩,
   ⟨.Prod'assignment_expression'1, 0, lookahead_set_129⟩,
   ⟨.Prod'attribute_specifier'0, 0, lookahead_set_130⟩,
   ⟨.Prod'attribute_specifier'1, 0, lookahead_set_130⟩,
   ⟨.Prod'attribute_specifier'2, 0, lookahead_set_130⟩,
   ⟨.Prod'attribute_specifier'3, 0, lookahead_set_130⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_131⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_131⟩,
   ⟨.Prod'conditional_expression'0, 0, lookahead_set_129⟩,
   ⟨.Prod'conditional_expression'1, 0, lookahead_set_129⟩,
   ⟨.Prod'direct_abstract_declarator'1, 2, lookahead_set_126⟩,
   ⟨.Prod'direct_abstract_declarator'3, 2, lookahead_set_126⟩,
   ⟨.Prod'direct_abstract_declarator'5, 2, lookahead_set_126⟩,
   ⟨.Prod'direct_abstract_declarator'7, 2, lookahead_set_126⟩,
   ⟨.Prod'direct_abstract_declarator'9, 2, lookahead_set_126⟩,
   ⟨.Prod'direct_abstract_declarator'11, 2, lookahead_set_126⟩,
   ⟨.Prod'direct_abstract_declarator'13, 2, lookahead_set_126⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_132⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_132⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_132⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_133⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_133⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_134⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_135⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_135⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_136⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_136⟩,
   ⟨.Prod'logical_OR_expression'0, 0, lookahead_set_137⟩,
   ⟨.Prod'logical_OR_expression'1, 0, lookahead_set_137⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_131⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_131⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_131⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_131⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_134⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_134⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_134⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_134⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_134⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_134⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_138⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_138⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_138⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_138⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_138⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_139⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_139⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_139⟩,
   ⟨.Prod'type_qualifier'0, 0, lookahead_set_130⟩,
   ⟨.Prod'type_qualifier'1, 0, lookahead_set_130⟩,
   ⟨.Prod'type_qualifier_list'0, 0, lookahead_set_130⟩,
   ⟨.Prod'type_qualifier_list'1, 0, lookahead_set_130⟩,
   ⟨.Prod'type_qualifier_noattr'0, 0, lookahead_set_130⟩,
   ⟨.Prod'type_qualifier_noattr'1, 0, lookahead_set_130⟩,
   ⟨.Prod'type_qualifier_noattr'2, 0, lookahead_set_130⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_140⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_140⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_140⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_140⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_140⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_140⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_140⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_236`. -/
def items_of_state_236 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_127⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_127⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_128⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_128⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_128⟩,
   ⟨.Prod'assignment_expression'0, 0, lookahead_set_129⟩,
   ⟨.Prod'assignment_expression'1, 0, lookahead_set_129⟩,
   ⟨.Prod'attribute_specifier'0, 0, lookahead_set_141⟩,
   ⟨.Prod'attribute_specifier'1, 0, lookahead_set_141⟩,
   ⟨.Prod'attribute_specifier'2, 0, lookahead_set_141⟩,
   ⟨.Prod'attribute_specifier'3, 0, lookahead_set_141⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_131⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_131⟩,
   ⟨.Prod'conditional_expression'0, 0, lookahead_set_129⟩,
   ⟨.Prod'conditional_expression'1, 0, lookahead_set_129⟩,
   ⟨.Prod'direct_abstract_declarator'9, 3, lookahead_set_126⟩,
   ⟨.Prod'direct_abstract_declarator'11, 3, lookahead_set_126⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_132⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_132⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_132⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_133⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_133⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_134⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_135⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_135⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_136⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_136⟩,
   ⟨.Prod'logical_OR_expression'0, 0, lookahead_set_137⟩,
   ⟨.Prod'logical_OR_expression'1, 0, lookahead_set_137⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_131⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_131⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_131⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_131⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_134⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_134⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_134⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_134⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_134⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_134⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_138⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_138⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_138⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_138⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_138⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_139⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_139⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_139⟩,
   ⟨.Prod'type_qualifier'0, 0, lookahead_set_141⟩,
   ⟨.Prod'type_qualifier'1, 0, lookahead_set_141⟩,
   ⟨.Prod'type_qualifier_list'0, 0, lookahead_set_141⟩,
   ⟨.Prod'type_qualifier_list'1, 0, lookahead_set_141⟩,
   ⟨.Prod'type_qualifier_noattr'0, 0, lookahead_set_141⟩,
   ⟨.Prod'type_qualifier_noattr'1, 0, lookahead_set_141⟩,
   ⟨.Prod'type_qualifier_noattr'2, 0, lookahead_set_141⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_140⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_140⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_140⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_140⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_140⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_140⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_140⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_237`. -/
def items_of_state_237 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_127⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_127⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_128⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_128⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_128⟩,
   ⟨.Prod'assignment_expression'0, 0, lookahead_set_129⟩,
   ⟨.Prod'assignment_expression'1, 0, lookahead_set_129⟩,
   ⟨.Prod'attribute_specifier'0, 0, lookahead_set_141⟩,
   ⟨.Prod'attribute_specifier'1, 0, lookahead_set_141⟩,
   ⟨.Prod'attribute_specifier'2, 0, lookahead_set_141⟩,
   ⟨.Prod'attribute_specifier'3, 0, lookahead_set_141⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_131⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_131⟩,
   ⟨.Prod'conditional_expression'0, 0, lookahead_set_129⟩,
   ⟨.Prod'conditional_expression'1, 0, lookahead_set_129⟩,
   ⟨.Prod'direct_abstract_declarator'9, 4, lookahead_set_126⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_132⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_132⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_132⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_133⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_133⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_134⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_135⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_135⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_136⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_136⟩,
   ⟨.Prod'logical_OR_expression'0, 0, lookahead_set_137⟩,
   ⟨.Prod'logical_OR_expression'1, 0, lookahead_set_137⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_131⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_131⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_131⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_131⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_134⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_134⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_134⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_134⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_134⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_134⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_138⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_138⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_138⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_138⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_138⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_139⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_139⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_139⟩,
   ⟨.Prod'type_qualifier'0, 0, lookahead_set_141⟩,
   ⟨.Prod'type_qualifier'1, 0, lookahead_set_141⟩,
   ⟨.Prod'type_qualifier_list'1, 1, lookahead_set_141⟩,
   ⟨.Prod'type_qualifier_noattr'0, 0, lookahead_set_141⟩,
   ⟨.Prod'type_qualifier_noattr'1, 0, lookahead_set_141⟩,
   ⟨.Prod'type_qualifier_noattr'2, 0, lookahead_set_141⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_140⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_140⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_140⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_140⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_140⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_140⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_140⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_238`. -/
def items_of_state_238 : List (Item grammar) :=
  [⟨.Prod'direct_abstract_declarator'9, 5, lookahead_set_126⟩]

/-- Coq `items_of_state_239`. -/
def items_of_state_239 : List (Item grammar) :=
  [⟨.Prod'direct_abstract_declarator'9, 6, lookahead_set_126⟩]

/-- Coq `items_of_state_240`. -/
def items_of_state_240 : List (Item grammar) :=
  [⟨.Prod'direct_abstract_declarator'11, 4, lookahead_set_126⟩]

/-- Coq `items_of_state_241`. -/
def items_of_state_241 : List (Item grammar) :=
  [⟨.Prod'direct_abstract_declarator'11, 5, lookahead_set_126⟩]

/-- Coq `items_of_state_242`. -/
def items_of_state_242 : List (Item grammar) :=
  [⟨.Prod'direct_abstract_declarator'7, 3, lookahead_set_126⟩]

/-- Coq `items_of_state_243`. -/
def items_of_state_243 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_127⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_127⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_128⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_128⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_128⟩,
   ⟨.Prod'assignment_expression'0, 0, lookahead_set_129⟩,
   ⟨.Prod'assignment_expression'1, 0, lookahead_set_129⟩,
   ⟨.Prod'attribute_specifier'0, 0, lookahead_set_130⟩,
   ⟨.Prod'attribute_specifier'1, 0, lookahead_set_130⟩,
   ⟨.Prod'attribute_specifier'2, 0, lookahead_set_130⟩,
   ⟨.Prod'attribute_specifier'3, 0, lookahead_set_130⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_131⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_131⟩,
   ⟨.Prod'conditional_expression'0, 0, lookahead_set_129⟩,
   ⟨.Prod'conditional_expression'1, 0, lookahead_set_129⟩,
   ⟨.Prod'direct_abstract_declarator'1, 3, lookahead_set_126⟩,
   ⟨.Prod'direct_abstract_declarator'5, 3, lookahead_set_126⟩,
   ⟨.Prod'direct_abstract_declarator'13, 3, lookahead_set_126⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_132⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_132⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_132⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_133⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_133⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_134⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_135⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_135⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_136⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_136⟩,
   ⟨.Prod'logical_OR_expression'0, 0, lookahead_set_137⟩,
   ⟨.Prod'logical_OR_expression'1, 0, lookahead_set_137⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_131⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_131⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_131⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_131⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_134⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_134⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_134⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_134⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_134⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_134⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_138⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_138⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_138⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_138⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_138⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_139⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_139⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_139⟩,
   ⟨.Prod'type_qualifier'0, 0, lookahead_set_130⟩,
   ⟨.Prod'type_qualifier'1, 0, lookahead_set_130⟩,
   ⟨.Prod'type_qualifier_list'1, 1, lookahead_set_130⟩,
   ⟨.Prod'type_qualifier_noattr'0, 0, lookahead_set_130⟩,
   ⟨.Prod'type_qualifier_noattr'1, 0, lookahead_set_130⟩,
   ⟨.Prod'type_qualifier_noattr'2, 0, lookahead_set_130⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_140⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_140⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_140⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_140⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_140⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_140⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_140⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_244`. -/
def items_of_state_244 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_127⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_127⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_128⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_128⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_128⟩,
   ⟨.Prod'assignment_expression'0, 0, lookahead_set_129⟩,
   ⟨.Prod'assignment_expression'1, 0, lookahead_set_129⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_131⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_131⟩,
   ⟨.Prod'conditional_expression'0, 0, lookahead_set_129⟩,
   ⟨.Prod'conditional_expression'1, 0, lookahead_set_129⟩,
   ⟨.Prod'direct_abstract_declarator'13, 4, lookahead_set_126⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_132⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_132⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_132⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_133⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_133⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_134⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_135⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_135⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_136⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_136⟩,
   ⟨.Prod'logical_OR_expression'0, 0, lookahead_set_137⟩,
   ⟨.Prod'logical_OR_expression'1, 0, lookahead_set_137⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_131⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_131⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_131⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_131⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_134⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_134⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_134⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_134⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_134⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_134⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_138⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_138⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_138⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_138⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_138⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_139⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_139⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_139⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_140⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_140⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_140⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_140⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_140⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_140⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_140⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_245`. -/
def items_of_state_245 : List (Item grammar) :=
  [⟨.Prod'direct_abstract_declarator'13, 5, lookahead_set_126⟩]

/-- Coq `items_of_state_246`. -/
def items_of_state_246 : List (Item grammar) :=
  [⟨.Prod'direct_abstract_declarator'13, 6, lookahead_set_126⟩]

/-- Coq `items_of_state_247`. -/
def items_of_state_247 : List (Item grammar) :=
  [⟨.Prod'direct_abstract_declarator'5, 4, lookahead_set_126⟩]

/-- Coq `items_of_state_248`. -/
def items_of_state_248 : List (Item grammar) :=
  [⟨.Prod'direct_abstract_declarator'1, 4, lookahead_set_126⟩]

/-- Coq `items_of_state_249`. -/
def items_of_state_249 : List (Item grammar) :=
  [⟨.Prod'direct_abstract_declarator'1, 5, lookahead_set_126⟩]

/-- Coq `items_of_state_250`. -/
def items_of_state_250 : List (Item grammar) :=
  [⟨.Prod'direct_abstract_declarator'3, 3, lookahead_set_126⟩]

/-- Coq `items_of_state_251`. -/
def items_of_state_251 : List (Item grammar) :=
  [⟨.Prod'direct_abstract_declarator'3, 4, lookahead_set_126⟩]

/-- Coq `items_of_state_252`. -/
def items_of_state_252 : List (Item grammar) :=
  [⟨.Prod'direct_abstract_declarator'16, 2, lookahead_set_126⟩]

/-- Coq `items_of_state_253`. -/
def items_of_state_253 : List (Item grammar) :=
  [⟨.Prod'direct_abstract_declarator'16, 3, lookahead_set_126⟩]

/-- Coq `items_of_state_254`. -/
def items_of_state_254 : List (Item grammar) :=
  [⟨.Prod'declarator_noattrend'0, 1, lookahead_set_116⟩,
   ⟨.Prod'direct_declarator'2, 1, lookahead_set_110⟩,
   ⟨.Prod'direct_declarator'3, 1, lookahead_set_110⟩,
   ⟨.Prod'direct_declarator'4, 1, lookahead_set_110⟩,
   ⟨.Prod'direct_declarator'5, 1, lookahead_set_110⟩,
   ⟨.Prod'direct_declarator'6, 1, lookahead_set_110⟩,
   ⟨.Prod'direct_declarator'7, 1, lookahead_set_110⟩,
   ⟨.Prod'direct_declarator'8, 1, lookahead_set_110⟩,
   ⟨.Prod'direct_declarator'9, 1, lookahead_set_110⟩,
   ⟨.Prod'direct_declarator'10, 1, lookahead_set_110⟩,
   ⟨.Prod'direct_declarator'11, 1, lookahead_set_110⟩]

/-- Coq `items_of_state_255`. -/
def items_of_state_255 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_127⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_127⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_128⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_128⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_128⟩,
   ⟨.Prod'assignment_expression'0, 0, lookahead_set_129⟩,
   ⟨.Prod'assignment_expression'1, 0, lookahead_set_129⟩,
   ⟨.Prod'attribute_specifier'0, 0, lookahead_set_130⟩,
   ⟨.Prod'attribute_specifier'1, 0, lookahead_set_130⟩,
   ⟨.Prod'attribute_specifier'2, 0, lookahead_set_130⟩,
   ⟨.Prod'attribute_specifier'3, 0, lookahead_set_130⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_131⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_131⟩,
   ⟨.Prod'conditional_expression'0, 0, lookahead_set_129⟩,
   ⟨.Prod'conditional_expression'1, 0, lookahead_set_129⟩,
   ⟨.Prod'direct_declarator'2, 2, lookahead_set_110⟩,
   ⟨.Prod'direct_declarator'3, 2, lookahead_set_110⟩,
   ⟨.Prod'direct_declarator'4, 2, lookahead_set_110⟩,
   ⟨.Prod'direct_declarator'5, 2, lookahead_set_110⟩,
   ⟨.Prod'direct_declarator'6, 2, lookahead_set_110⟩,
   ⟨.Prod'direct_declarator'7, 2, lookahead_set_110⟩,
   ⟨.Prod'direct_declarator'8, 2, lookahead_set_110⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_132⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_132⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_132⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_133⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_133⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_134⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_135⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_135⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_136⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_136⟩,
   ⟨.Prod'logical_OR_expression'0, 0, lookahead_set_137⟩,
   ⟨.Prod'logical_OR_expression'1, 0, lookahead_set_137⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_131⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_131⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_131⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_131⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_134⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_134⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_134⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_134⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_134⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_134⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_138⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_138⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_138⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_138⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_138⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_139⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_139⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_139⟩,
   ⟨.Prod'type_qualifier'0, 0, lookahead_set_130⟩,
   ⟨.Prod'type_qualifier'1, 0, lookahead_set_130⟩,
   ⟨.Prod'type_qualifier_list'0, 0, lookahead_set_130⟩,
   ⟨.Prod'type_qualifier_list'1, 0, lookahead_set_130⟩,
   ⟨.Prod'type_qualifier_noattr'0, 0, lookahead_set_130⟩,
   ⟨.Prod'type_qualifier_noattr'1, 0, lookahead_set_130⟩,
   ⟨.Prod'type_qualifier_noattr'2, 0, lookahead_set_130⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_140⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_140⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_140⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_140⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_140⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_140⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_140⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_256`. -/
def items_of_state_256 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_127⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_127⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_128⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_128⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_128⟩,
   ⟨.Prod'assignment_expression'0, 0, lookahead_set_129⟩,
   ⟨.Prod'assignment_expression'1, 0, lookahead_set_129⟩,
   ⟨.Prod'attribute_specifier'0, 0, lookahead_set_141⟩,
   ⟨.Prod'attribute_specifier'1, 0, lookahead_set_141⟩,
   ⟨.Prod'attribute_specifier'2, 0, lookahead_set_141⟩,
   ⟨.Prod'attribute_specifier'3, 0, lookahead_set_141⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_131⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_131⟩,
   ⟨.Prod'conditional_expression'0, 0, lookahead_set_129⟩,
   ⟨.Prod'conditional_expression'1, 0, lookahead_set_129⟩,
   ⟨.Prod'direct_declarator'6, 3, lookahead_set_110⟩,
   ⟨.Prod'direct_declarator'7, 3, lookahead_set_110⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_132⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_132⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_132⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_133⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_133⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_134⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_135⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_135⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_136⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_136⟩,
   ⟨.Prod'logical_OR_expression'0, 0, lookahead_set_137⟩,
   ⟨.Prod'logical_OR_expression'1, 0, lookahead_set_137⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_131⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_131⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_131⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_131⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_134⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_134⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_134⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_134⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_134⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_134⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_138⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_138⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_138⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_138⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_138⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_139⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_139⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_139⟩,
   ⟨.Prod'type_qualifier'0, 0, lookahead_set_141⟩,
   ⟨.Prod'type_qualifier'1, 0, lookahead_set_141⟩,
   ⟨.Prod'type_qualifier_list'0, 0, lookahead_set_141⟩,
   ⟨.Prod'type_qualifier_list'1, 0, lookahead_set_141⟩,
   ⟨.Prod'type_qualifier_noattr'0, 0, lookahead_set_141⟩,
   ⟨.Prod'type_qualifier_noattr'1, 0, lookahead_set_141⟩,
   ⟨.Prod'type_qualifier_noattr'2, 0, lookahead_set_141⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_140⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_140⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_140⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_140⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_140⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_140⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_140⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_257`. -/
def items_of_state_257 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_127⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_127⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_128⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_128⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_128⟩,
   ⟨.Prod'assignment_expression'0, 0, lookahead_set_129⟩,
   ⟨.Prod'assignment_expression'1, 0, lookahead_set_129⟩,
   ⟨.Prod'attribute_specifier'0, 0, lookahead_set_141⟩,
   ⟨.Prod'attribute_specifier'1, 0, lookahead_set_141⟩,
   ⟨.Prod'attribute_specifier'2, 0, lookahead_set_141⟩,
   ⟨.Prod'attribute_specifier'3, 0, lookahead_set_141⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_131⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_131⟩,
   ⟨.Prod'conditional_expression'0, 0, lookahead_set_129⟩,
   ⟨.Prod'conditional_expression'1, 0, lookahead_set_129⟩,
   ⟨.Prod'direct_declarator'6, 4, lookahead_set_110⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_132⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_132⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_132⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_133⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_133⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_134⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_135⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_135⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_136⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_136⟩,
   ⟨.Prod'logical_OR_expression'0, 0, lookahead_set_137⟩,
   ⟨.Prod'logical_OR_expression'1, 0, lookahead_set_137⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_131⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_131⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_131⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_131⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_134⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_134⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_134⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_134⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_134⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_134⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_138⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_138⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_138⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_138⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_138⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_139⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_139⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_139⟩,
   ⟨.Prod'type_qualifier'0, 0, lookahead_set_141⟩,
   ⟨.Prod'type_qualifier'1, 0, lookahead_set_141⟩,
   ⟨.Prod'type_qualifier_list'1, 1, lookahead_set_141⟩,
   ⟨.Prod'type_qualifier_noattr'0, 0, lookahead_set_141⟩,
   ⟨.Prod'type_qualifier_noattr'1, 0, lookahead_set_141⟩,
   ⟨.Prod'type_qualifier_noattr'2, 0, lookahead_set_141⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_140⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_140⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_140⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_140⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_140⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_140⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_140⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_258`. -/
def items_of_state_258 : List (Item grammar) :=
  [⟨.Prod'direct_declarator'6, 5, lookahead_set_110⟩]

/-- Coq `items_of_state_259`. -/
def items_of_state_259 : List (Item grammar) :=
  [⟨.Prod'direct_declarator'6, 6, lookahead_set_110⟩]

/-- Coq `items_of_state_260`. -/
def items_of_state_260 : List (Item grammar) :=
  [⟨.Prod'direct_declarator'7, 4, lookahead_set_110⟩]

/-- Coq `items_of_state_261`. -/
def items_of_state_261 : List (Item grammar) :=
  [⟨.Prod'direct_declarator'7, 5, lookahead_set_110⟩]

/-- Coq `items_of_state_262`. -/
def items_of_state_262 : List (Item grammar) :=
  [⟨.Prod'direct_declarator'5, 3, lookahead_set_110⟩]

/-- Coq `items_of_state_263`. -/
def items_of_state_263 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_127⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_127⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_128⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_128⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_128⟩,
   ⟨.Prod'assignment_expression'0, 0, lookahead_set_129⟩,
   ⟨.Prod'assignment_expression'1, 0, lookahead_set_129⟩,
   ⟨.Prod'attribute_specifier'0, 0, lookahead_set_130⟩,
   ⟨.Prod'attribute_specifier'1, 0, lookahead_set_130⟩,
   ⟨.Prod'attribute_specifier'2, 0, lookahead_set_130⟩,
   ⟨.Prod'attribute_specifier'3, 0, lookahead_set_130⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_131⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_131⟩,
   ⟨.Prod'conditional_expression'0, 0, lookahead_set_129⟩,
   ⟨.Prod'conditional_expression'1, 0, lookahead_set_129⟩,
   ⟨.Prod'direct_declarator'2, 3, lookahead_set_110⟩,
   ⟨.Prod'direct_declarator'4, 3, lookahead_set_110⟩,
   ⟨.Prod'direct_declarator'8, 3, lookahead_set_110⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_132⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_132⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_132⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_133⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_133⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_134⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_135⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_135⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_136⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_136⟩,
   ⟨.Prod'logical_OR_expression'0, 0, lookahead_set_137⟩,
   ⟨.Prod'logical_OR_expression'1, 0, lookahead_set_137⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_131⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_131⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_131⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_131⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_134⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_134⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_134⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_134⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_134⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_134⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_138⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_138⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_138⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_138⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_138⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_139⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_139⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_139⟩,
   ⟨.Prod'type_qualifier'0, 0, lookahead_set_130⟩,
   ⟨.Prod'type_qualifier'1, 0, lookahead_set_130⟩,
   ⟨.Prod'type_qualifier_list'1, 1, lookahead_set_130⟩,
   ⟨.Prod'type_qualifier_noattr'0, 0, lookahead_set_130⟩,
   ⟨.Prod'type_qualifier_noattr'1, 0, lookahead_set_130⟩,
   ⟨.Prod'type_qualifier_noattr'2, 0, lookahead_set_130⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_140⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_140⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_140⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_140⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_140⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_140⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_140⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_264`. -/
def items_of_state_264 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_127⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_127⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_128⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_128⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_128⟩,
   ⟨.Prod'assignment_expression'0, 0, lookahead_set_129⟩,
   ⟨.Prod'assignment_expression'1, 0, lookahead_set_129⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_131⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_131⟩,
   ⟨.Prod'conditional_expression'0, 0, lookahead_set_129⟩,
   ⟨.Prod'conditional_expression'1, 0, lookahead_set_129⟩,
   ⟨.Prod'direct_declarator'8, 4, lookahead_set_110⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_132⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_132⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_132⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_133⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_133⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_134⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_135⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_135⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_136⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_136⟩,
   ⟨.Prod'logical_OR_expression'0, 0, lookahead_set_137⟩,
   ⟨.Prod'logical_OR_expression'1, 0, lookahead_set_137⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_131⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_131⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_131⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_131⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_134⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_134⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_134⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_134⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_134⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_134⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_134⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_138⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_138⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_138⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_138⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_138⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_139⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_139⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_139⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_140⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_140⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_140⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_140⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_140⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_140⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_140⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_265`. -/
def items_of_state_265 : List (Item grammar) :=
  [⟨.Prod'direct_declarator'8, 5, lookahead_set_110⟩]

/-- Coq `items_of_state_266`. -/
def items_of_state_266 : List (Item grammar) :=
  [⟨.Prod'direct_declarator'8, 6, lookahead_set_110⟩]

/-- Coq `items_of_state_267`. -/
def items_of_state_267 : List (Item grammar) :=
  [⟨.Prod'direct_declarator'4, 4, lookahead_set_110⟩]

/-- Coq `items_of_state_268`. -/
def items_of_state_268 : List (Item grammar) :=
  [⟨.Prod'direct_declarator'2, 4, lookahead_set_110⟩]

/-- Coq `items_of_state_269`. -/
def items_of_state_269 : List (Item grammar) :=
  [⟨.Prod'direct_declarator'2, 5, lookahead_set_110⟩]

/-- Coq `items_of_state_270`. -/
def items_of_state_270 : List (Item grammar) :=
  [⟨.Prod'direct_declarator'3, 3, lookahead_set_110⟩]

/-- Coq `items_of_state_271`. -/
def items_of_state_271 : List (Item grammar) :=
  [⟨.Prod'direct_declarator'3, 4, lookahead_set_110⟩]

/-- Coq `items_of_state_272`. -/
def items_of_state_272 : List (Item grammar) :=
  [⟨.Prod'abstract_declarator'2, 1, lookahead_set_142⟩,
   ⟨.Prod'direct_abstract_declarator'1, 1, lookahead_set_126⟩,
   ⟨.Prod'direct_abstract_declarator'3, 1, lookahead_set_126⟩,
   ⟨.Prod'direct_abstract_declarator'5, 1, lookahead_set_126⟩,
   ⟨.Prod'direct_abstract_declarator'7, 1, lookahead_set_126⟩,
   ⟨.Prod'direct_abstract_declarator'9, 1, lookahead_set_126⟩,
   ⟨.Prod'direct_abstract_declarator'11, 1, lookahead_set_126⟩,
   ⟨.Prod'direct_abstract_declarator'13, 1, lookahead_set_126⟩,
   ⟨.Prod'direct_abstract_declarator'15, 1, lookahead_set_126⟩,
   ⟨.Prod'direct_abstract_declarator'17, 1, lookahead_set_126⟩]

/-- Coq `items_of_state_273`. -/
def items_of_state_273 : List (Item grammar) :=
  [⟨.Prod'attribute_specifier'0, 0, lookahead_set_143⟩,
   ⟨.Prod'attribute_specifier'1, 0, lookahead_set_143⟩,
   ⟨.Prod'attribute_specifier'2, 0, lookahead_set_143⟩,
   ⟨.Prod'attribute_specifier'3, 0, lookahead_set_143⟩,
   ⟨.Prod'attribute_specifier_list'0, 0, lookahead_set_144⟩,
   ⟨.Prod'attribute_specifier_list'1, 0, lookahead_set_144⟩,
   ⟨.Prod'declarator'0, 1, lookahead_set_144⟩]

/-- Coq `items_of_state_274`. -/
def items_of_state_274 : List (Item grammar) :=
  [⟨.Prod'declarator'0, 2, lookahead_set_145⟩]

/-- Coq `items_of_state_275`. -/
def items_of_state_275 : List (Item grammar) :=
  [⟨.Prod'attribute_specifier'0, 0, lookahead_set_146⟩,
   ⟨.Prod'attribute_specifier'1, 0, lookahead_set_146⟩,
   ⟨.Prod'attribute_specifier'2, 0, lookahead_set_146⟩,
   ⟨.Prod'attribute_specifier'3, 0, lookahead_set_146⟩,
   ⟨.Prod'attribute_specifier_list'0, 0, lookahead_set_147⟩,
   ⟨.Prod'attribute_specifier_list'1, 0, lookahead_set_147⟩,
   ⟨.Prod'attribute_specifier_list'1, 1, lookahead_set_147⟩]

/-- Coq `items_of_state_276`. -/
def items_of_state_276 : List (Item grammar) :=
  [⟨.Prod'attribute_specifier_list'1, 2, lookahead_set_147⟩]

/-- Coq `items_of_state_277`. -/
def items_of_state_277 : List (Item grammar) :=
  [⟨.Prod'direct_declarator'1, 2, lookahead_set_110⟩]

/-- Coq `items_of_state_278`. -/
def items_of_state_278 : List (Item grammar) :=
  [⟨.Prod'direct_declarator'1, 3, lookahead_set_110⟩]

/-- Coq `items_of_state_279`. -/
def items_of_state_279 : List (Item grammar) :=
  [⟨.Prod'direct_abstract_declarator'0, 2, lookahead_set_126⟩]

/-- Coq `items_of_state_280`. -/
def items_of_state_280 : List (Item grammar) :=
  [⟨.Prod'direct_abstract_declarator'0, 3, lookahead_set_126⟩]

/-- Coq `items_of_state_281`. -/
def items_of_state_281 : List (Item grammar) :=
  [⟨.Prod'parameter_declaration'0, 2, lookahead_set_28⟩]

/-- Coq `items_of_state_282`. -/
def items_of_state_282 : List (Item grammar) :=
  [⟨.Prod'parameter_declaration'1, 2, lookahead_set_28⟩]

/-- Coq `items_of_state_283`. -/
def items_of_state_283 : List (Item grammar) :=
  [⟨.Prod'direct_declarator'11, 3, lookahead_set_110⟩,
   ⟨.Prod'identifier_list'1, 1, lookahead_set_28⟩]

/-- Coq `items_of_state_284`. -/
def items_of_state_284 : List (Item grammar) :=
  [⟨.Prod'direct_declarator'11, 4, lookahead_set_110⟩]

/-- Coq `items_of_state_285`. -/
def items_of_state_285 : List (Item grammar) :=
  [⟨.Prod'identifier_list'1, 2, lookahead_set_28⟩]

/-- Coq `items_of_state_286`. -/
def items_of_state_286 : List (Item grammar) :=
  [⟨.Prod'identifier_list'1, 3, lookahead_set_28⟩]

/-- Coq `items_of_state_287`. -/
def items_of_state_287 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_148⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_148⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_149⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_149⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_149⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_150⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_150⟩,
   ⟨.Prod'conditional_expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'conditional_expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'constant_expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_151⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_151⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_151⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_152⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_152⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_153⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_154⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_154⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_155⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_155⟩,
   ⟨.Prod'logical_OR_expression'0, 0, lookahead_set_156⟩,
   ⟨.Prod'logical_OR_expression'1, 0, lookahead_set_156⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_150⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_153⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_153⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_153⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_153⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_153⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_153⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_153⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_153⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_153⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_153⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_153⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_153⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_153⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_153⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_153⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_153⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_153⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_153⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_157⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_158⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_158⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_158⟩,
   ⟨.Prod'struct_declarator'2, 1, lookahead_set_109⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_150⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_150⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_150⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_150⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_150⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_150⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_150⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_288`. -/
def items_of_state_288 : List (Item grammar) :=
  [⟨.Prod'struct_declarator'2, 2, lookahead_set_109⟩]

/-- Coq `items_of_state_289`. -/
def items_of_state_289 : List (Item grammar) :=
  [⟨.Prod'constant_expression'0, 1, lookahead_set_159⟩]

/-- Coq `items_of_state_290`. -/
def items_of_state_290 : List (Item grammar) :=
  [⟨.Prod'struct_declaration'0, 2, lookahead_set_102⟩,
   ⟨.Prod'struct_declarator_list'1, 1, lookahead_set_109⟩]

/-- Coq `items_of_state_291`. -/
def items_of_state_291 : List (Item grammar) :=
  [⟨.Prod'struct_declaration'0, 3, lookahead_set_102⟩]

/-- Coq `items_of_state_292`. -/
def items_of_state_292 : List (Item grammar) :=
  [⟨.Prod'declarator'0, 0, lookahead_set_105⟩,
   ⟨.Prod'declarator_noattrend'0, 0, lookahead_set_106⟩,
   ⟨.Prod'declarator_noattrend'1, 0, lookahead_set_106⟩,
   ⟨.Prod'direct_declarator'0, 0, lookahead_set_107⟩,
   ⟨.Prod'direct_declarator'1, 0, lookahead_set_107⟩,
   ⟨.Prod'direct_declarator'2, 0, lookahead_set_107⟩,
   ⟨.Prod'direct_declarator'3, 0, lookahead_set_107⟩,
   ⟨.Prod'direct_declarator'4, 0, lookahead_set_107⟩,
   ⟨.Prod'direct_declarator'5, 0, lookahead_set_107⟩,
   ⟨.Prod'direct_declarator'6, 0, lookahead_set_107⟩,
   ⟨.Prod'direct_declarator'7, 0, lookahead_set_107⟩,
   ⟨.Prod'direct_declarator'8, 0, lookahead_set_107⟩,
   ⟨.Prod'direct_declarator'9, 0, lookahead_set_107⟩,
   ⟨.Prod'direct_declarator'10, 0, lookahead_set_107⟩,
   ⟨.Prod'direct_declarator'11, 0, lookahead_set_107⟩,
   ⟨.Prod'pointer'0, 0, lookahead_set_108⟩,
   ⟨.Prod'pointer'1, 0, lookahead_set_108⟩,
   ⟨.Prod'pointer'2, 0, lookahead_set_108⟩,
   ⟨.Prod'pointer'3, 0, lookahead_set_108⟩,
   ⟨.Prod'struct_declarator'0, 0, lookahead_set_109⟩,
   ⟨.Prod'struct_declarator'1, 0, lookahead_set_109⟩,
   ⟨.Prod'struct_declarator'2, 0, lookahead_set_109⟩,
   ⟨.Prod'struct_declarator_list'1, 2, lookahead_set_109⟩]

/-- Coq `items_of_state_293`. -/
def items_of_state_293 : List (Item grammar) :=
  [⟨.Prod'struct_declarator_list'1, 3, lookahead_set_109⟩]

/-- Coq `items_of_state_294`. -/
def items_of_state_294 : List (Item grammar) :=
  [⟨.Prod'struct_declarator'0, 1, lookahead_set_109⟩,
   ⟨.Prod'struct_declarator'1, 1, lookahead_set_109⟩]

/-- Coq `items_of_state_295`. -/
def items_of_state_295 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_148⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_148⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_149⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_149⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_149⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_150⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_150⟩,
   ⟨.Prod'conditional_expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'conditional_expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'constant_expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_151⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_151⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_151⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_152⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_152⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_153⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_154⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_154⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_155⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_155⟩,
   ⟨.Prod'logical_OR_expression'0, 0, lookahead_set_156⟩,
   ⟨.Prod'logical_OR_expression'1, 0, lookahead_set_156⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_150⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_153⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_153⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_153⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_153⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_153⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_153⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_153⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_153⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_153⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_153⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_153⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_153⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_153⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_153⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_153⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_153⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_153⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_153⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_157⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_158⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_158⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_158⟩,
   ⟨.Prod'struct_declarator'1, 2, lookahead_set_109⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_150⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_150⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_150⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_150⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_150⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_150⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_150⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_296`. -/
def items_of_state_296 : List (Item grammar) :=
  [⟨.Prod'struct_declarator'1, 3, lookahead_set_109⟩]

/-- Coq `items_of_state_297`. -/
def items_of_state_297 : List (Item grammar) :=
  [⟨.Prod'struct_declarator_list'0, 1, lookahead_set_109⟩]

/-- Coq `items_of_state_298`. -/
def items_of_state_298 : List (Item grammar) :=
  [⟨.Prod'struct_declaration_list'0, 0, lookahead_set_102⟩,
   ⟨.Prod'struct_declaration_list'1, 0, lookahead_set_102⟩,
   ⟨.Prod'struct_or_union_specifier'1, 3, lookahead_set_8⟩]

/-- Coq `items_of_state_299`. -/
def items_of_state_299 : List (Item grammar) :=
  [⟨.Prod'attribute_specifier'0, 0, lookahead_set_103⟩,
   ⟨.Prod'attribute_specifier'1, 0, lookahead_set_103⟩,
   ⟨.Prod'attribute_specifier'2, 0, lookahead_set_103⟩,
   ⟨.Prod'attribute_specifier'3, 0, lookahead_set_103⟩,
   ⟨.Prod'enum_specifier'0, 0, lookahead_set_103⟩,
   ⟨.Prod'enum_specifier'1, 0, lookahead_set_103⟩,
   ⟨.Prod'enum_specifier'2, 0, lookahead_set_103⟩,
   ⟨.Prod'enum_specifier'3, 0, lookahead_set_103⟩,
   ⟨.Prod'enum_specifier'4, 0, lookahead_set_103⟩,
   ⟨.Prod'specifier_qualifier_list'0, 0, lookahead_set_104⟩,
   ⟨.Prod'specifier_qualifier_list'1, 0, lookahead_set_104⟩,
   ⟨.Prod'specifier_qualifier_list'2, 0, lookahead_set_104⟩,
   ⟨.Prod'specifier_qualifier_list'3, 0, lookahead_set_104⟩,
   ⟨.Prod'static_assert_declaration'0, 0, lookahead_set_102⟩,
   ⟨.Prod'struct_declaration'0, 0, lookahead_set_102⟩,
   ⟨.Prod'struct_declaration'1, 0, lookahead_set_102⟩,
   ⟨.Prod'struct_declaration'2, 0, lookahead_set_102⟩,
   ⟨.Prod'struct_declaration_list'1, 1, lookahead_set_102⟩,
   ⟨.Prod'struct_or_union'0, 0, lookahead_set_5⟩,
   ⟨.Prod'struct_or_union'1, 0, lookahead_set_5⟩,
   ⟨.Prod'struct_or_union_specifier'0, 0, lookahead_set_103⟩,
   ⟨.Prod'struct_or_union_specifier'1, 0, lookahead_set_103⟩,
   ⟨.Prod'struct_or_union_specifier'1, 4, lookahead_set_8⟩,
   ⟨.Prod'struct_or_union_specifier'2, 0, lookahead_set_103⟩,
   ⟨.Prod'type_qualifier'0, 0, lookahead_set_103⟩,
   ⟨.Prod'type_qualifier'1, 0, lookahead_set_103⟩,
   ⟨.Prod'type_qualifier_noattr'0, 0, lookahead_set_103⟩,
   ⟨.Prod'type_qualifier_noattr'1, 0, lookahead_set_103⟩,
   ⟨.Prod'type_qualifier_noattr'2, 0, lookahead_set_103⟩,
   ⟨.Prod'type_specifier'0, 0, lookahead_set_103⟩,
   ⟨.Prod'type_specifier'1, 0, lookahead_set_103⟩,
   ⟨.Prod'type_specifier'2, 0, lookahead_set_103⟩,
   ⟨.Prod'type_specifier'3, 0, lookahead_set_103⟩,
   ⟨.Prod'type_specifier'4, 0, lookahead_set_103⟩,
   ⟨.Prod'type_specifier'5, 0, lookahead_set_103⟩,
   ⟨.Prod'type_specifier'6, 0, lookahead_set_103⟩,
   ⟨.Prod'type_specifier'7, 0, lookahead_set_103⟩,
   ⟨.Prod'type_specifier'8, 0, lookahead_set_103⟩,
   ⟨.Prod'type_specifier'9, 0, lookahead_set_103⟩,
   ⟨.Prod'type_specifier'10, 0, lookahead_set_103⟩,
   ⟨.Prod'type_specifier'11, 0, lookahead_set_103⟩,
   ⟨.Prod'type_specifier'12, 0, lookahead_set_103⟩,
   ⟨.Prod'type_specifier'13, 0, lookahead_set_103⟩]

/-- Coq `items_of_state_300`. -/
def items_of_state_300 : List (Item grammar) :=
  [⟨.Prod'struct_or_union_specifier'1, 5, lookahead_set_8⟩]

/-- Coq `items_of_state_301`. -/
def items_of_state_301 : List (Item grammar) :=
  [⟨.Prod'specifier_qualifier_list'2, 2, lookahead_set_101⟩]

/-- Coq `items_of_state_302`. -/
def items_of_state_302 : List (Item grammar) :=
  [⟨.Prod'specifier_qualifier_list'0, 2, lookahead_set_101⟩]

/-- Coq `items_of_state_303`. -/
def items_of_state_303 : List (Item grammar) :=
  [⟨.Prod'attribute_specifier'3, 3, lookahead_set_42⟩]

/-- Coq `items_of_state_304`. -/
def items_of_state_304 : List (Item grammar) :=
  [⟨.Prod'attribute_specifier'3, 4, lookahead_set_42⟩]

/-- Coq `items_of_state_305`. -/
def items_of_state_305 : List (Item grammar) :=
  [⟨.Prod'abstract_declarator'0, 0, lookahead_set_142⟩,
   ⟨.Prod'abstract_declarator'1, 0, lookahead_set_142⟩,
   ⟨.Prod'abstract_declarator'2, 0, lookahead_set_142⟩,
   ⟨.Prod'direct_abstract_declarator'0, 0, lookahead_set_126⟩,
   ⟨.Prod'direct_abstract_declarator'1, 0, lookahead_set_126⟩,
   ⟨.Prod'direct_abstract_declarator'2, 0, lookahead_set_126⟩,
   ⟨.Prod'direct_abstract_declarator'3, 0, lookahead_set_126⟩,
   ⟨.Prod'direct_abstract_declarator'4, 0, lookahead_set_126⟩,
   ⟨.Prod'direct_abstract_declarator'5, 0, lookahead_set_126⟩,
   ⟨.Prod'direct_abstract_declarator'6, 0, lookahead_set_126⟩,
   ⟨.Prod'direct_abstract_declarator'7, 0, lookahead_set_126⟩,
   ⟨.Prod'direct_abstract_declarator'8, 0, lookahead_set_126⟩,
   ⟨.Prod'direct_abstract_declarator'9, 0, lookahead_set_126⟩,
   ⟨.Prod'direct_abstract_declarator'10, 0, lookahead_set_126⟩,
   ⟨.Prod'direct_abstract_declarator'11, 0, lookahead_set_126⟩,
   ⟨.Prod'direct_abstract_declarator'12, 0, lookahead_set_126⟩,
   ⟨.Prod'direct_abstract_declarator'13, 0, lookahead_set_126⟩,
   ⟨.Prod'direct_abstract_declarator'14, 0, lookahead_set_126⟩,
   ⟨.Prod'direct_abstract_declarator'15, 0, lookahead_set_126⟩,
   ⟨.Prod'direct_abstract_declarator'16, 0, lookahead_set_126⟩,
   ⟨.Prod'direct_abstract_declarator'17, 0, lookahead_set_126⟩,
   ⟨.Prod'direct_abstract_declarator'18, 0, lookahead_set_126⟩,
   ⟨.Prod'pointer'0, 0, lookahead_set_126⟩,
   ⟨.Prod'pointer'1, 0, lookahead_set_126⟩,
   ⟨.Prod'pointer'2, 0, lookahead_set_126⟩,
   ⟨.Prod'pointer'3, 0, lookahead_set_126⟩,
   ⟨.Prod'type_name'0, 1, lookahead_set_142⟩,
   ⟨.Prod'type_name'1, 1, lookahead_set_142⟩]

/-- Coq `items_of_state_306`. -/
def items_of_state_306 : List (Item grammar) :=
  [⟨.Prod'abstract_declarator'0, 0, lookahead_set_40⟩,
   ⟨.Prod'abstract_declarator'1, 0, lookahead_set_40⟩,
   ⟨.Prod'abstract_declarator'2, 0, lookahead_set_40⟩,
   ⟨.Prod'attribute_specifier'0, 0, lookahead_set_1⟩,
   ⟨.Prod'attribute_specifier'1, 0, lookahead_set_1⟩,
   ⟨.Prod'attribute_specifier'2, 0, lookahead_set_1⟩,
   ⟨.Prod'attribute_specifier'3, 0, lookahead_set_1⟩,
   ⟨.Prod'declaration_specifiers'0, 0, lookahead_set_117⟩,
   ⟨.Prod'declaration_specifiers'1, 0, lookahead_set_117⟩,
   ⟨.Prod'declaration_specifiers'2, 0, lookahead_set_117⟩,
   ⟨.Prod'declaration_specifiers'3, 0, lookahead_set_117⟩,
   ⟨.Prod'declaration_specifiers'4, 0, lookahead_set_117⟩,
   ⟨.Prod'direct_abstract_declarator'0, 0, lookahead_set_124⟩,
   ⟨.Prod'direct_abstract_declarator'0, 1, lookahead_set_126⟩,
   ⟨.Prod'direct_abstract_declarator'1, 0, lookahead_set_124⟩,
   ⟨.Prod'direct_abstract_declarator'2, 0, lookahead_set_124⟩,
   ⟨.Prod'direct_abstract_declarator'3, 0, lookahead_set_124⟩,
   ⟨.Prod'direct_abstract_declarator'4, 0, lookahead_set_124⟩,
   ⟨.Prod'direct_abstract_declarator'5, 0, lookahead_set_124⟩,
   ⟨.Prod'direct_abstract_declarator'6, 0, lookahead_set_124⟩,
   ⟨.Prod'direct_abstract_declarator'7, 0, lookahead_set_124⟩,
   ⟨.Prod'direct_abstract_declarator'8, 0, lookahead_set_124⟩,
   ⟨.Prod'direct_abstract_declarator'9, 0, lookahead_set_124⟩,
   ⟨.Prod'direct_abstract_declarator'10, 0, lookahead_set_124⟩,
   ⟨.Prod'direct_abstract_declarator'11, 0, lookahead_set_124⟩,
   ⟨.Prod'direct_abstract_declarator'12, 0, lookahead_set_124⟩,
   ⟨.Prod'direct_abstract_declarator'13, 0, lookahead_set_124⟩,
   ⟨.Prod'direct_abstract_declarator'14, 0, lookahead_set_124⟩,
   ⟨.Prod'direct_abstract_declarator'15, 0, lookahead_set_124⟩,
   ⟨.Prod'direct_abstract_declarator'16, 0, lookahead_set_124⟩,
   ⟨.Prod'direct_abstract_declarator'16, 1, lookahead_set_126⟩,
   ⟨.Prod'direct_abstract_declarator'17, 0, lookahead_set_124⟩,
   ⟨.Prod'direct_abstract_declarator'18, 0, lookahead_set_124⟩,
   ⟨.Prod'direct_abstract_declarator'18, 1, lookahead_set_126⟩,
   ⟨.Prod'enum_specifier'0, 0, lookahead_set_118⟩,
   ⟨.Prod'enum_specifier'1, 0, lookahead_set_118⟩,
   ⟨.Prod'enum_specifier'2, 0, lookahead_set_118⟩,
   ⟨.Prod'enum_specifier'3, 0, lookahead_set_118⟩,
   ⟨.Prod'enum_specifier'4, 0, lookahead_set_118⟩,
   ⟨.Prod'function_specifier'0, 0, lookahead_set_1⟩,
   ⟨.Prod'function_specifier'1, 0, lookahead_set_1⟩,
   ⟨.Prod'parameter_declaration'0, 0, lookahead_set_28⟩,
   ⟨.Prod'parameter_declaration'1, 0, lookahead_set_28⟩,
   ⟨.Prod'parameter_declaration'2, 0, lookahead_set_28⟩,
   ⟨.Prod'parameter_list'0, 0, lookahead_set_28⟩,
   ⟨.Prod'parameter_list'1, 0, lookahead_set_28⟩,
   ⟨.Prod'parameter_type_list'0, 0, lookahead_set_40⟩,
   ⟨.Prod'parameter_type_list'1, 0, lookahead_set_40⟩,
   ⟨.Prod'pointer'0, 0, lookahead_set_124⟩,
   ⟨.Prod'pointer'1, 0, lookahead_set_124⟩,
   ⟨.Prod'pointer'2, 0, lookahead_set_124⟩,
   ⟨.Prod'pointer'3, 0, lookahead_set_124⟩,
   ⟨.Prod'storage_class_specifier'0, 0, lookahead_set_1⟩,
   ⟨.Prod'storage_class_specifier'1, 0, lookahead_set_1⟩,
   ⟨.Prod'storage_class_specifier'2, 0, lookahead_set_1⟩,
   ⟨.Prod'storage_class_specifier'3, 0, lookahead_set_1⟩,
   ⟨.Prod'storage_class_specifier'4, 0, lookahead_set_1⟩,
   ⟨.Prod'struct_or_union'0, 0, lookahead_set_5⟩,
   ⟨.Prod'struct_or_union'1, 0, lookahead_set_5⟩,
   ⟨.Prod'struct_or_union_specifier'0, 0, lookahead_set_118⟩,
   ⟨.Prod'struct_or_union_specifier'1, 0, lookahead_set_118⟩,
   ⟨.Prod'struct_or_union_specifier'2, 0, lookahead_set_118⟩,
   ⟨.Prod'type_qualifier_noattr'0, 0, lookahead_set_1⟩,
   ⟨.Prod'type_qualifier_noattr'1, 0, lookahead_set_1⟩,
   ⟨.Prod'type_qualifier_noattr'2, 0, lookahead_set_1⟩,
   ⟨.Prod'type_specifier'0, 0, lookahead_set_118⟩,
   ⟨.Prod'type_specifier'1, 0, lookahead_set_118⟩,
   ⟨.Prod'type_specifier'2, 0, lookahead_set_118⟩,
   ⟨.Prod'type_specifier'3, 0, lookahead_set_118⟩,
   ⟨.Prod'type_specifier'4, 0, lookahead_set_118⟩,
   ⟨.Prod'type_specifier'5, 0, lookahead_set_118⟩,
   ⟨.Prod'type_specifier'6, 0, lookahead_set_118⟩,
   ⟨.Prod'type_specifier'7, 0, lookahead_set_118⟩,
   ⟨.Prod'type_specifier'8, 0, lookahead_set_118⟩,
   ⟨.Prod'type_specifier'9, 0, lookahead_set_118⟩,
   ⟨.Prod'type_specifier'10, 0, lookahead_set_118⟩,
   ⟨.Prod'type_specifier'11, 0, lookahead_set_118⟩,
   ⟨.Prod'type_specifier'12, 0, lookahead_set_118⟩,
   ⟨.Prod'type_specifier'13, 0, lookahead_set_118⟩]

/-- Coq `items_of_state_307`. -/
def items_of_state_307 : List (Item grammar) :=
  [⟨.Prod'abstract_declarator'0, 1, lookahead_set_142⟩,
   ⟨.Prod'abstract_declarator'1, 1, lookahead_set_142⟩,
   ⟨.Prod'direct_abstract_declarator'0, 0, lookahead_set_126⟩,
   ⟨.Prod'direct_abstract_declarator'1, 0, lookahead_set_126⟩,
   ⟨.Prod'direct_abstract_declarator'2, 0, lookahead_set_126⟩,
   ⟨.Prod'direct_abstract_declarator'3, 0, lookahead_set_126⟩,
   ⟨.Prod'direct_abstract_declarator'4, 0, lookahead_set_126⟩,
   ⟨.Prod'direct_abstract_declarator'5, 0, lookahead_set_126⟩,
   ⟨.Prod'direct_abstract_declarator'6, 0, lookahead_set_126⟩,
   ⟨.Prod'direct_abstract_declarator'7, 0, lookahead_set_126⟩,
   ⟨.Prod'direct_abstract_declarator'8, 0, lookahead_set_126⟩,
   ⟨.Prod'direct_abstract_declarator'9, 0, lookahead_set_126⟩,
   ⟨.Prod'direct_abstract_declarator'10, 0, lookahead_set_126⟩,
   ⟨.Prod'direct_abstract_declarator'11, 0, lookahead_set_126⟩,
   ⟨.Prod'direct_abstract_declarator'12, 0, lookahead_set_126⟩,
   ⟨.Prod'direct_abstract_declarator'13, 0, lookahead_set_126⟩,
   ⟨.Prod'direct_abstract_declarator'14, 0, lookahead_set_126⟩,
   ⟨.Prod'direct_abstract_declarator'15, 0, lookahead_set_126⟩,
   ⟨.Prod'direct_abstract_declarator'16, 0, lookahead_set_126⟩,
   ⟨.Prod'direct_abstract_declarator'17, 0, lookahead_set_126⟩,
   ⟨.Prod'direct_abstract_declarator'18, 0, lookahead_set_126⟩]

/-- Coq `items_of_state_308`. -/
def items_of_state_308 : List (Item grammar) :=
  [⟨.Prod'type_name'1, 2, lookahead_set_142⟩]

/-- Coq `items_of_state_309`. -/
def items_of_state_309 : List (Item grammar) :=
  [⟨.Prod'argument_expression_list'1, 1, lookahead_set_28⟩,
   ⟨.Prod'attribute_specifier'2, 3, lookahead_set_42⟩]

/-- Coq `items_of_state_310`. -/
def items_of_state_310 : List (Item grammar) :=
  [⟨.Prod'attribute_specifier'2, 4, lookahead_set_42⟩]

/-- Coq `items_of_state_311`. -/
def items_of_state_311 : List (Item grammar) :=
  [⟨.Prod'unary_expression'6, 3, lookahead_set_25⟩]

/-- Coq `items_of_state_312`. -/
def items_of_state_312 : List (Item grammar) :=
  [⟨.Prod'unary_expression'6, 4, lookahead_set_25⟩]

/-- Coq `items_of_state_313`. -/
def items_of_state_313 : List (Item grammar) :=
  [⟨.Prod'argument_expression_list'1, 1, lookahead_set_28⟩,
   ⟨.Prod'gcc_attribute'3, 3, lookahead_set_28⟩]

/-- Coq `items_of_state_314`. -/
def items_of_state_314 : List (Item grammar) :=
  [⟨.Prod'gcc_attribute'3, 4, lookahead_set_28⟩]

/-- Coq `items_of_state_315`. -/
def items_of_state_315 : List (Item grammar) :=
  [⟨.Prod'attribute_specifier'0, 4, lookahead_set_42⟩,
   ⟨.Prod'gcc_attribute_list'1, 1, lookahead_set_28⟩]

/-- Coq `items_of_state_316`. -/
def items_of_state_316 : List (Item grammar) :=
  [⟨.Prod'attribute_specifier'0, 5, lookahead_set_42⟩]

/-- Coq `items_of_state_317`. -/
def items_of_state_317 : List (Item grammar) :=
  [⟨.Prod'attribute_specifier'0, 6, lookahead_set_42⟩]

/-- Coq `items_of_state_318`. -/
def items_of_state_318 : List (Item grammar) :=
  [⟨.Prod'gcc_attribute'0, 0, lookahead_set_28⟩,
   ⟨.Prod'gcc_attribute'1, 0, lookahead_set_28⟩,
   ⟨.Prod'gcc_attribute'2, 0, lookahead_set_28⟩,
   ⟨.Prod'gcc_attribute'3, 0, lookahead_set_28⟩,
   ⟨.Prod'gcc_attribute_list'1, 2, lookahead_set_28⟩,
   ⟨.Prod'gcc_attribute_word'0, 0, lookahead_set_48⟩,
   ⟨.Prod'gcc_attribute_word'1, 0, lookahead_set_48⟩,
   ⟨.Prod'gcc_attribute_word'2, 0, lookahead_set_48⟩]

/-- Coq `items_of_state_319`. -/
def items_of_state_319 : List (Item grammar) :=
  [⟨.Prod'gcc_attribute_list'1, 3, lookahead_set_28⟩]

/-- Coq `items_of_state_320`. -/
def items_of_state_320 : List (Item grammar) :=
  [⟨.Prod'gcc_attribute_list'0, 1, lookahead_set_28⟩]

/-- Coq `items_of_state_321`. -/
def items_of_state_321 : List (Item grammar) :=
  [⟨.Prod'enum_specifier'0, 2, lookahead_set_8⟩,
   ⟨.Prod'enum_specifier'1, 2, lookahead_set_8⟩,
   ⟨.Prod'enum_specifier'2, 2, lookahead_set_8⟩,
   ⟨.Prod'enum_specifier'3, 2, lookahead_set_8⟩,
   ⟨.Prod'enum_specifier'4, 2, lookahead_set_8⟩]

/-- Coq `items_of_state_322`. -/
def items_of_state_322 : List (Item grammar) :=
  [⟨.Prod'enum_specifier'0, 3, lookahead_set_8⟩,
   ⟨.Prod'enum_specifier'2, 3, lookahead_set_8⟩,
   ⟨.Prod'enum_specifier'4, 3, lookahead_set_8⟩]

/-- Coq `items_of_state_323`. -/
def items_of_state_323 : List (Item grammar) :=
  [⟨.Prod'enum_specifier'0, 4, lookahead_set_8⟩,
   ⟨.Prod'enum_specifier'2, 4, lookahead_set_8⟩,
   ⟨.Prod'enumeration_constant'0, 0, lookahead_set_160⟩,
   ⟨.Prod'enumerator'0, 0, lookahead_set_161⟩,
   ⟨.Prod'enumerator'1, 0, lookahead_set_161⟩,
   ⟨.Prod'enumerator_list'0, 0, lookahead_set_161⟩,
   ⟨.Prod'enumerator_list'1, 0, lookahead_set_161⟩]

/-- Coq `items_of_state_324`. -/
def items_of_state_324 : List (Item grammar) :=
  [⟨.Prod'enumeration_constant'0, 1, lookahead_set_160⟩]

/-- Coq `items_of_state_325`. -/
def items_of_state_325 : List (Item grammar) :=
  [⟨.Prod'enum_specifier'0, 5, lookahead_set_8⟩,
   ⟨.Prod'enum_specifier'2, 5, lookahead_set_8⟩,
   ⟨.Prod'enumerator_list'1, 1, lookahead_set_161⟩]

/-- Coq `items_of_state_326`. -/
def items_of_state_326 : List (Item grammar) :=
  [⟨.Prod'enum_specifier'0, 6, lookahead_set_8⟩]

/-- Coq `items_of_state_327`. -/
def items_of_state_327 : List (Item grammar) :=
  [⟨.Prod'enum_specifier'2, 6, lookahead_set_8⟩,
   ⟨.Prod'enumeration_constant'0, 0, lookahead_set_160⟩,
   ⟨.Prod'enumerator'0, 0, lookahead_set_161⟩,
   ⟨.Prod'enumerator'1, 0, lookahead_set_161⟩,
   ⟨.Prod'enumerator_list'1, 2, lookahead_set_161⟩]

/-- Coq `items_of_state_328`. -/
def items_of_state_328 : List (Item grammar) :=
  [⟨.Prod'enum_specifier'2, 7, lookahead_set_8⟩]

/-- Coq `items_of_state_329`. -/
def items_of_state_329 : List (Item grammar) :=
  [⟨.Prod'enumerator_list'1, 3, lookahead_set_161⟩]

/-- Coq `items_of_state_330`. -/
def items_of_state_330 : List (Item grammar) :=
  [⟨.Prod'enumerator'0, 1, lookahead_set_161⟩,
   ⟨.Prod'enumerator'1, 1, lookahead_set_161⟩]

/-- Coq `items_of_state_331`. -/
def items_of_state_331 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_162⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_162⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_163⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_163⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_163⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_164⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_164⟩,
   ⟨.Prod'conditional_expression'0, 0, lookahead_set_161⟩,
   ⟨.Prod'conditional_expression'1, 0, lookahead_set_161⟩,
   ⟨.Prod'constant_expression'0, 0, lookahead_set_161⟩,
   ⟨.Prod'enumerator'1, 2, lookahead_set_161⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_165⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_165⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_165⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_166⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_166⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_167⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_168⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_168⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_169⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_169⟩,
   ⟨.Prod'logical_OR_expression'0, 0, lookahead_set_170⟩,
   ⟨.Prod'logical_OR_expression'1, 0, lookahead_set_170⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_164⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_164⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_164⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_164⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_167⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_167⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_167⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_167⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_167⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_167⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_167⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_167⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_167⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_167⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_167⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_167⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_167⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_167⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_167⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_167⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_167⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_167⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_171⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_171⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_171⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_171⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_171⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_172⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_172⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_172⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_164⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_164⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_164⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_164⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_164⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_164⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_164⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_332`. -/
def items_of_state_332 : List (Item grammar) :=
  [⟨.Prod'enumerator'1, 3, lookahead_set_161⟩]

/-- Coq `items_of_state_333`. -/
def items_of_state_333 : List (Item grammar) :=
  [⟨.Prod'enumerator_list'0, 1, lookahead_set_161⟩]

/-- Coq `items_of_state_334`. -/
def items_of_state_334 : List (Item grammar) :=
  [⟨.Prod'enum_specifier'1, 3, lookahead_set_8⟩,
   ⟨.Prod'enum_specifier'3, 3, lookahead_set_8⟩,
   ⟨.Prod'enumeration_constant'0, 0, lookahead_set_160⟩,
   ⟨.Prod'enumerator'0, 0, lookahead_set_161⟩,
   ⟨.Prod'enumerator'1, 0, lookahead_set_161⟩,
   ⟨.Prod'enumerator_list'0, 0, lookahead_set_161⟩,
   ⟨.Prod'enumerator_list'1, 0, lookahead_set_161⟩]

/-- Coq `items_of_state_335`. -/
def items_of_state_335 : List (Item grammar) :=
  [⟨.Prod'enum_specifier'1, 4, lookahead_set_8⟩,
   ⟨.Prod'enum_specifier'3, 4, lookahead_set_8⟩,
   ⟨.Prod'enumerator_list'1, 1, lookahead_set_161⟩]

/-- Coq `items_of_state_336`. -/
def items_of_state_336 : List (Item grammar) :=
  [⟨.Prod'enum_specifier'1, 5, lookahead_set_8⟩]

/-- Coq `items_of_state_337`. -/
def items_of_state_337 : List (Item grammar) :=
  [⟨.Prod'enum_specifier'3, 5, lookahead_set_8⟩,
   ⟨.Prod'enumeration_constant'0, 0, lookahead_set_160⟩,
   ⟨.Prod'enumerator'0, 0, lookahead_set_161⟩,
   ⟨.Prod'enumerator'1, 0, lookahead_set_161⟩,
   ⟨.Prod'enumerator_list'1, 2, lookahead_set_161⟩]

/-- Coq `items_of_state_338`. -/
def items_of_state_338 : List (Item grammar) :=
  [⟨.Prod'enum_specifier'3, 6, lookahead_set_8⟩]

/-- Coq `items_of_state_339`. -/
def items_of_state_339 : List (Item grammar) :=
  [⟨.Prod'postfix_expression'11, 3, lookahead_set_24⟩,
   ⟨.Prod'postfix_expression'12, 3, lookahead_set_24⟩]

/-- Coq `items_of_state_340`. -/
def items_of_state_340 : List (Item grammar) :=
  [⟨.Prod'postfix_expression'11, 4, lookahead_set_24⟩,
   ⟨.Prod'postfix_expression'12, 4, lookahead_set_24⟩]

/-- Coq `items_of_state_341`. -/
def items_of_state_341 : List (Item grammar) :=
  [⟨.Prod'designator'0, 0, lookahead_set_173⟩,
   ⟨.Prod'designator'1, 0, lookahead_set_173⟩,
   ⟨.Prod'designator_list'0, 0, lookahead_set_173⟩,
   ⟨.Prod'designator_list'1, 0, lookahead_set_173⟩,
   ⟨.Prod'postfix_expression'11, 5, lookahead_set_24⟩,
   ⟨.Prod'postfix_expression'12, 5, lookahead_set_24⟩]

/-- Coq `items_of_state_342`. -/
def items_of_state_342 : List (Item grammar) :=
  [⟨.Prod'postfix_expression'12, 6, lookahead_set_24⟩]

/-- Coq `items_of_state_343`. -/
def items_of_state_343 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_127⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_127⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_128⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_128⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_128⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_131⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_131⟩,
   ⟨.Prod'conditional_expression'0, 0, lookahead_set_129⟩,
   ⟨.Prod'conditional_expression'1, 0, lookahead_set_129⟩,
   ⟨.Prod'constant_expression'0, 0, lookahead_set_129⟩,
   ⟨.Prod'designator'0, 1, lookahead_set_174⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_132⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_132⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_132⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_133⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_133⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_175⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_135⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_135⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_136⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_136⟩,
   ⟨.Prod'logical_OR_expression'0, 0, lookahead_set_137⟩,
   ⟨.Prod'logical_OR_expression'1, 0, lookahead_set_137⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_131⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_131⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_131⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_131⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_175⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_175⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_175⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_175⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_175⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_175⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_175⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_175⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_175⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_175⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_175⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_175⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_175⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_175⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_175⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_175⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_175⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_175⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_138⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_138⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_138⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_138⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_138⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_139⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_139⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_139⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_131⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_131⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_131⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_131⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_131⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_131⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_131⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_344`. -/
def items_of_state_344 : List (Item grammar) :=
  [⟨.Prod'designator'0, 2, lookahead_set_174⟩]

/-- Coq `items_of_state_345`. -/
def items_of_state_345 : List (Item grammar) :=
  [⟨.Prod'designator'0, 3, lookahead_set_174⟩]

/-- Coq `items_of_state_346`. -/
def items_of_state_346 : List (Item grammar) :=
  [⟨.Prod'designator'1, 1, lookahead_set_174⟩]

/-- Coq `items_of_state_347`. -/
def items_of_state_347 : List (Item grammar) :=
  [⟨.Prod'designator'1, 2, lookahead_set_174⟩]

/-- Coq `items_of_state_348`. -/
def items_of_state_348 : List (Item grammar) :=
  [⟨.Prod'designator'0, 0, lookahead_set_173⟩,
   ⟨.Prod'designator'1, 0, lookahead_set_173⟩,
   ⟨.Prod'designator_list'1, 1, lookahead_set_173⟩,
   ⟨.Prod'postfix_expression'11, 6, lookahead_set_24⟩]

/-- Coq `items_of_state_349`. -/
def items_of_state_349 : List (Item grammar) :=
  [⟨.Prod'postfix_expression'11, 7, lookahead_set_24⟩]

/-- Coq `items_of_state_350`. -/
def items_of_state_350 : List (Item grammar) :=
  [⟨.Prod'designator_list'1, 2, lookahead_set_174⟩]

/-- Coq `items_of_state_351`. -/
def items_of_state_351 : List (Item grammar) :=
  [⟨.Prod'designator_list'0, 1, lookahead_set_174⟩]

/-- Coq `items_of_state_352`. -/
def items_of_state_352 : List (Item grammar) :=
  [⟨.Prod'postfix_expression'4, 3, lookahead_set_24⟩]

/-- Coq `items_of_state_353`. -/
def items_of_state_353 : List (Item grammar) :=
  [⟨.Prod'attribute_specifier'0, 0, lookahead_set_29⟩,
   ⟨.Prod'attribute_specifier'1, 0, lookahead_set_29⟩,
   ⟨.Prod'attribute_specifier'2, 0, lookahead_set_29⟩,
   ⟨.Prod'attribute_specifier'3, 0, lookahead_set_29⟩,
   ⟨.Prod'enum_specifier'0, 0, lookahead_set_29⟩,
   ⟨.Prod'enum_specifier'1, 0, lookahead_set_29⟩,
   ⟨.Prod'enum_specifier'2, 0, lookahead_set_29⟩,
   ⟨.Prod'enum_specifier'3, 0, lookahead_set_29⟩,
   ⟨.Prod'enum_specifier'4, 0, lookahead_set_29⟩,
   ⟨.Prod'postfix_expression'4, 4, lookahead_set_24⟩,
   ⟨.Prod'specifier_qualifier_list'0, 0, lookahead_set_39⟩,
   ⟨.Prod'specifier_qualifier_list'1, 0, lookahead_set_39⟩,
   ⟨.Prod'specifier_qualifier_list'2, 0, lookahead_set_39⟩,
   ⟨.Prod'specifier_qualifier_list'3, 0, lookahead_set_39⟩,
   ⟨.Prod'struct_or_union'0, 0, lookahead_set_5⟩,
   ⟨.Prod'struct_or_union'1, 0, lookahead_set_5⟩,
   ⟨.Prod'struct_or_union_specifier'0, 0, lookahead_set_29⟩,
   ⟨.Prod'struct_or_union_specifier'1, 0, lookahead_set_29⟩,
   ⟨.Prod'struct_or_union_specifier'2, 0, lookahead_set_29⟩,
   ⟨.Prod'type_name'0, 0, lookahead_set_40⟩,
   ⟨.Prod'type_name'1, 0, lookahead_set_40⟩,
   ⟨.Prod'type_qualifier'0, 0, lookahead_set_29⟩,
   ⟨.Prod'type_qualifier'1, 0, lookahead_set_29⟩,
   ⟨.Prod'type_qualifier_noattr'0, 0, lookahead_set_29⟩,
   ⟨.Prod'type_qualifier_noattr'1, 0, lookahead_set_29⟩,
   ⟨.Prod'type_qualifier_noattr'2, 0, lookahead_set_29⟩,
   ⟨.Prod'type_specifier'0, 0, lookahead_set_29⟩,
   ⟨.Prod'type_specifier'1, 0, lookahead_set_29⟩,
   ⟨.Prod'type_specifier'2, 0, lookahead_set_29⟩,
   ⟨.Prod'type_specifier'3, 0, lookahead_set_29⟩,
   ⟨.Prod'type_specifier'4, 0, lookahead_set_29⟩,
   ⟨.Prod'type_specifier'5, 0, lookahead_set_29⟩,
   ⟨.Prod'type_specifier'6, 0, lookahead_set_29⟩,
   ⟨.Prod'type_specifier'7, 0, lookahead_set_29⟩,
   ⟨.Prod'type_specifier'8, 0, lookahead_set_29⟩,
   ⟨.Prod'type_specifier'9, 0, lookahead_set_29⟩,
   ⟨.Prod'type_specifier'10, 0, lookahead_set_29⟩,
   ⟨.Prod'type_specifier'11, 0, lookahead_set_29⟩,
   ⟨.Prod'type_specifier'12, 0, lookahead_set_29⟩,
   ⟨.Prod'type_specifier'13, 0, lookahead_set_29⟩]

/-- Coq `items_of_state_354`. -/
def items_of_state_354 : List (Item grammar) :=
  [⟨.Prod'postfix_expression'4, 5, lookahead_set_24⟩]

/-- Coq `items_of_state_355`. -/
def items_of_state_355 : List (Item grammar) :=
  [⟨.Prod'postfix_expression'4, 6, lookahead_set_24⟩]

/-- Coq `items_of_state_356`. -/
def items_of_state_356 : List (Item grammar) :=
  [⟨.Prod'unary_expression'2, 2, lookahead_set_25⟩]

/-- Coq `items_of_state_357`. -/
def items_of_state_357 : List (Item grammar) :=
  [⟨.Prod'generic_selection'0, 3, lookahead_set_24⟩]

/-- Coq `items_of_state_358`. -/
def items_of_state_358 : List (Item grammar) :=
  [⟨.Prod'attribute_specifier'0, 0, lookahead_set_176⟩,
   ⟨.Prod'attribute_specifier'1, 0, lookahead_set_176⟩,
   ⟨.Prod'attribute_specifier'2, 0, lookahead_set_176⟩,
   ⟨.Prod'attribute_specifier'3, 0, lookahead_set_176⟩,
   ⟨.Prod'enum_specifier'0, 0, lookahead_set_176⟩,
   ⟨.Prod'enum_specifier'1, 0, lookahead_set_176⟩,
   ⟨.Prod'enum_specifier'2, 0, lookahead_set_176⟩,
   ⟨.Prod'enum_specifier'3, 0, lookahead_set_176⟩,
   ⟨.Prod'enum_specifier'4, 0, lookahead_set_176⟩,
   ⟨.Prod'generic_assoc_list'0, 0, lookahead_set_28⟩,
   ⟨.Prod'generic_assoc_list'1, 0, lookahead_set_28⟩,
   ⟨.Prod'generic_association'0, 0, lookahead_set_28⟩,
   ⟨.Prod'generic_association'1, 0, lookahead_set_28⟩,
   ⟨.Prod'generic_selection'0, 4, lookahead_set_24⟩,
   ⟨.Prod'specifier_qualifier_list'0, 0, lookahead_set_177⟩,
   ⟨.Prod'specifier_qualifier_list'1, 0, lookahead_set_177⟩,
   ⟨.Prod'specifier_qualifier_list'2, 0, lookahead_set_177⟩,
   ⟨.Prod'specifier_qualifier_list'3, 0, lookahead_set_177⟩,
   ⟨.Prod'struct_or_union'0, 0, lookahead_set_5⟩,
   ⟨.Prod'struct_or_union'1, 0, lookahead_set_5⟩,
   ⟨.Prod'struct_or_union_specifier'0, 0, lookahead_set_176⟩,
   ⟨.Prod'struct_or_union_specifier'1, 0, lookahead_set_176⟩,
   ⟨.Prod'struct_or_union_specifier'2, 0, lookahead_set_176⟩,
   ⟨.Prod'type_name'0, 0, lookahead_set_178⟩,
   ⟨.Prod'type_name'1, 0, lookahead_set_178⟩,
   ⟨.Prod'type_qualifier'0, 0, lookahead_set_176⟩,
   ⟨.Prod'type_qualifier'1, 0, lookahead_set_176⟩,
   ⟨.Prod'type_qualifier_noattr'0, 0, lookahead_set_176⟩,
   ⟨.Prod'type_qualifier_noattr'1, 0, lookahead_set_176⟩,
   ⟨.Prod'type_qualifier_noattr'2, 0, lookahead_set_176⟩,
   ⟨.Prod'type_specifier'0, 0, lookahead_set_176⟩,
   ⟨.Prod'type_specifier'1, 0, lookahead_set_176⟩,
   ⟨.Prod'type_specifier'2, 0, lookahead_set_176⟩,
   ⟨.Prod'type_specifier'3, 0, lookahead_set_176⟩,
   ⟨.Prod'type_specifier'4, 0, lookahead_set_176⟩,
   ⟨.Prod'type_specifier'5, 0, lookahead_set_176⟩,
   ⟨.Prod'type_specifier'6, 0, lookahead_set_176⟩,
   ⟨.Prod'type_specifier'7, 0, lookahead_set_176⟩,
   ⟨.Prod'type_specifier'8, 0, lookahead_set_176⟩,
   ⟨.Prod'type_specifier'9, 0, lookahead_set_176⟩,
   ⟨.Prod'type_specifier'10, 0, lookahead_set_176⟩,
   ⟨.Prod'type_specifier'11, 0, lookahead_set_176⟩,
   ⟨.Prod'type_specifier'12, 0, lookahead_set_176⟩,
   ⟨.Prod'type_specifier'13, 0, lookahead_set_176⟩]

/-- Coq `items_of_state_359`. -/
def items_of_state_359 : List (Item grammar) :=
  [⟨.Prod'generic_association'1, 1, lookahead_set_28⟩]

/-- Coq `items_of_state_360`. -/
def items_of_state_360 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_26⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_26⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_27⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_27⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_27⟩,
   ⟨.Prod'assignment_expression'0, 0, lookahead_set_28⟩,
   ⟨.Prod'assignment_expression'1, 0, lookahead_set_28⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_30⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_30⟩,
   ⟨.Prod'conditional_expression'0, 0, lookahead_set_28⟩,
   ⟨.Prod'conditional_expression'1, 0, lookahead_set_28⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_31⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_31⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_31⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_32⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_32⟩,
   ⟨.Prod'generic_association'1, 2, lookahead_set_28⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_33⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_34⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_34⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_35⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_35⟩,
   ⟨.Prod'logical_OR_expression'0, 0, lookahead_set_36⟩,
   ⟨.Prod'logical_OR_expression'1, 0, lookahead_set_36⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_30⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_30⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_30⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_30⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_33⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_37⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_38⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_38⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_38⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_361`. -/
def items_of_state_361 : List (Item grammar) :=
  [⟨.Prod'generic_association'1, 3, lookahead_set_28⟩]

/-- Coq `items_of_state_362`. -/
def items_of_state_362 : List (Item grammar) :=
  [⟨.Prod'generic_association'0, 1, lookahead_set_28⟩]

/-- Coq `items_of_state_363`. -/
def items_of_state_363 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_26⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_26⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_27⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_27⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_27⟩,
   ⟨.Prod'assignment_expression'0, 0, lookahead_set_28⟩,
   ⟨.Prod'assignment_expression'1, 0, lookahead_set_28⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_30⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_30⟩,
   ⟨.Prod'conditional_expression'0, 0, lookahead_set_28⟩,
   ⟨.Prod'conditional_expression'1, 0, lookahead_set_28⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_31⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_31⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_31⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_32⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_32⟩,
   ⟨.Prod'generic_association'0, 2, lookahead_set_28⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_33⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_34⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_34⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_35⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_35⟩,
   ⟨.Prod'logical_OR_expression'0, 0, lookahead_set_36⟩,
   ⟨.Prod'logical_OR_expression'1, 0, lookahead_set_36⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_30⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_30⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_30⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_30⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_33⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_37⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_38⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_38⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_38⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_364`. -/
def items_of_state_364 : List (Item grammar) :=
  [⟨.Prod'generic_association'0, 3, lookahead_set_28⟩]

/-- Coq `items_of_state_365`. -/
def items_of_state_365 : List (Item grammar) :=
  [⟨.Prod'generic_assoc_list'0, 1, lookahead_set_28⟩]

/-- Coq `items_of_state_366`. -/
def items_of_state_366 : List (Item grammar) :=
  [⟨.Prod'generic_assoc_list'1, 1, lookahead_set_28⟩,
   ⟨.Prod'generic_selection'0, 5, lookahead_set_24⟩]

/-- Coq `items_of_state_367`. -/
def items_of_state_367 : List (Item grammar) :=
  [⟨.Prod'generic_selection'0, 6, lookahead_set_24⟩]

/-- Coq `items_of_state_368`. -/
def items_of_state_368 : List (Item grammar) :=
  [⟨.Prod'attribute_specifier'0, 0, lookahead_set_176⟩,
   ⟨.Prod'attribute_specifier'1, 0, lookahead_set_176⟩,
   ⟨.Prod'attribute_specifier'2, 0, lookahead_set_176⟩,
   ⟨.Prod'attribute_specifier'3, 0, lookahead_set_176⟩,
   ⟨.Prod'enum_specifier'0, 0, lookahead_set_176⟩,
   ⟨.Prod'enum_specifier'1, 0, lookahead_set_176⟩,
   ⟨.Prod'enum_specifier'2, 0, lookahead_set_176⟩,
   ⟨.Prod'enum_specifier'3, 0, lookahead_set_176⟩,
   ⟨.Prod'enum_specifier'4, 0, lookahead_set_176⟩,
   ⟨.Prod'generic_assoc_list'1, 2, lookahead_set_28⟩,
   ⟨.Prod'generic_association'0, 0, lookahead_set_28⟩,
   ⟨.Prod'generic_association'1, 0, lookahead_set_28⟩,
   ⟨.Prod'specifier_qualifier_list'0, 0, lookahead_set_177⟩,
   ⟨.Prod'specifier_qualifier_list'1, 0, lookahead_set_177⟩,
   ⟨.Prod'specifier_qualifier_list'2, 0, lookahead_set_177⟩,
   ⟨.Prod'specifier_qualifier_list'3, 0, lookahead_set_177⟩,
   ⟨.Prod'struct_or_union'0, 0, lookahead_set_5⟩,
   ⟨.Prod'struct_or_union'1, 0, lookahead_set_5⟩,
   ⟨.Prod'struct_or_union_specifier'0, 0, lookahead_set_176⟩,
   ⟨.Prod'struct_or_union_specifier'1, 0, lookahead_set_176⟩,
   ⟨.Prod'struct_or_union_specifier'2, 0, lookahead_set_176⟩,
   ⟨.Prod'type_name'0, 0, lookahead_set_178⟩,
   ⟨.Prod'type_name'1, 0, lookahead_set_178⟩,
   ⟨.Prod'type_qualifier'0, 0, lookahead_set_176⟩,
   ⟨.Prod'type_qualifier'1, 0, lookahead_set_176⟩,
   ⟨.Prod'type_qualifier_noattr'0, 0, lookahead_set_176⟩,
   ⟨.Prod'type_qualifier_noattr'1, 0, lookahead_set_176⟩,
   ⟨.Prod'type_qualifier_noattr'2, 0, lookahead_set_176⟩,
   ⟨.Prod'type_specifier'0, 0, lookahead_set_176⟩,
   ⟨.Prod'type_specifier'1, 0, lookahead_set_176⟩,
   ⟨.Prod'type_specifier'2, 0, lookahead_set_176⟩,
   ⟨.Prod'type_specifier'3, 0, lookahead_set_176⟩,
   ⟨.Prod'type_specifier'4, 0, lookahead_set_176⟩,
   ⟨.Prod'type_specifier'5, 0, lookahead_set_176⟩,
   ⟨.Prod'type_specifier'6, 0, lookahead_set_176⟩,
   ⟨.Prod'type_specifier'7, 0, lookahead_set_176⟩,
   ⟨.Prod'type_specifier'8, 0, lookahead_set_176⟩,
   ⟨.Prod'type_specifier'9, 0, lookahead_set_176⟩,
   ⟨.Prod'type_specifier'10, 0, lookahead_set_176⟩,
   ⟨.Prod'type_specifier'11, 0, lookahead_set_176⟩,
   ⟨.Prod'type_specifier'12, 0, lookahead_set_176⟩,
   ⟨.Prod'type_specifier'13, 0, lookahead_set_176⟩]

/-- Coq `items_of_state_369`. -/
def items_of_state_369 : List (Item grammar) :=
  [⟨.Prod'generic_assoc_list'1, 3, lookahead_set_28⟩]

/-- Coq `items_of_state_370`. -/
def items_of_state_370 : List (Item grammar) :=
  [⟨.Prod'postfix_expression'9, 2, lookahead_set_24⟩,
   ⟨.Prod'postfix_expression'10, 2, lookahead_set_24⟩]

/-- Coq `items_of_state_371`. -/
def items_of_state_371 : List (Item grammar) :=
  [⟨.Prod'postfix_expression'9, 3, lookahead_set_24⟩,
   ⟨.Prod'postfix_expression'10, 3, lookahead_set_24⟩]

/-- Coq `items_of_state_372`. -/
def items_of_state_372 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_162⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_162⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_163⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_163⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_163⟩,
   ⟨.Prod'assignment_expression'0, 0, lookahead_set_161⟩,
   ⟨.Prod'assignment_expression'1, 0, lookahead_set_161⟩,
   ⟨.Prod'c_initializer'0, 0, lookahead_set_161⟩,
   ⟨.Prod'c_initializer'1, 0, lookahead_set_161⟩,
   ⟨.Prod'c_initializer'2, 0, lookahead_set_161⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_164⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_164⟩,
   ⟨.Prod'conditional_expression'0, 0, lookahead_set_161⟩,
   ⟨.Prod'conditional_expression'1, 0, lookahead_set_161⟩,
   ⟨.Prod'designation'0, 0, lookahead_set_179⟩,
   ⟨.Prod'designator'0, 0, lookahead_set_180⟩,
   ⟨.Prod'designator'1, 0, lookahead_set_180⟩,
   ⟨.Prod'designator_list'0, 0, lookahead_set_180⟩,
   ⟨.Prod'designator_list'1, 0, lookahead_set_180⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_165⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_165⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_165⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_166⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_166⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_181⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_168⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_168⟩,
   ⟨.Prod'initializer_list'0, 0, lookahead_set_161⟩,
   ⟨.Prod'initializer_list'1, 0, lookahead_set_161⟩,
   ⟨.Prod'initializer_list'2, 0, lookahead_set_161⟩,
   ⟨.Prod'initializer_list'3, 0, lookahead_set_161⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_169⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_169⟩,
   ⟨.Prod'logical_OR_expression'0, 0, lookahead_set_170⟩,
   ⟨.Prod'logical_OR_expression'1, 0, lookahead_set_170⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_164⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_164⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_164⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_164⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_181⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_181⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_181⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_181⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_181⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_181⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_181⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_181⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_181⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_181⟩,
   ⟨.Prod'postfix_expression'9, 4, lookahead_set_24⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_181⟩,
   ⟨.Prod'postfix_expression'10, 4, lookahead_set_24⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_181⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_181⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_181⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_181⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_181⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_181⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_181⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_171⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_171⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_171⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_171⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_171⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_172⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_172⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_172⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_182⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_182⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_182⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_182⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_182⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_182⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_182⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_373`. -/
def items_of_state_373 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_162⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_162⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_163⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_163⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_163⟩,
   ⟨.Prod'assignment_expression'0, 0, lookahead_set_161⟩,
   ⟨.Prod'assignment_expression'1, 0, lookahead_set_161⟩,
   ⟨.Prod'c_initializer'0, 0, lookahead_set_161⟩,
   ⟨.Prod'c_initializer'1, 0, lookahead_set_161⟩,
   ⟨.Prod'c_initializer'1, 1, lookahead_set_183⟩,
   ⟨.Prod'c_initializer'2, 0, lookahead_set_161⟩,
   ⟨.Prod'c_initializer'2, 1, lookahead_set_183⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_164⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_164⟩,
   ⟨.Prod'conditional_expression'0, 0, lookahead_set_161⟩,
   ⟨.Prod'conditional_expression'1, 0, lookahead_set_161⟩,
   ⟨.Prod'designation'0, 0, lookahead_set_179⟩,
   ⟨.Prod'designator'0, 0, lookahead_set_180⟩,
   ⟨.Prod'designator'1, 0, lookahead_set_180⟩,
   ⟨.Prod'designator_list'0, 0, lookahead_set_180⟩,
   ⟨.Prod'designator_list'1, 0, lookahead_set_180⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_165⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_165⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_165⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_166⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_166⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_181⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_168⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_168⟩,
   ⟨.Prod'initializer_list'0, 0, lookahead_set_161⟩,
   ⟨.Prod'initializer_list'1, 0, lookahead_set_161⟩,
   ⟨.Prod'initializer_list'2, 0, lookahead_set_161⟩,
   ⟨.Prod'initializer_list'3, 0, lookahead_set_161⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_169⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_169⟩,
   ⟨.Prod'logical_OR_expression'0, 0, lookahead_set_170⟩,
   ⟨.Prod'logical_OR_expression'1, 0, lookahead_set_170⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_164⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_164⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_164⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_164⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_181⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_181⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_181⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_181⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_181⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_181⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_181⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_181⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_181⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_181⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_181⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_181⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_181⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_181⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_181⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_181⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_181⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_181⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_171⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_171⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_171⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_171⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_171⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_172⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_172⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_172⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_182⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_182⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_182⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_182⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_182⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_182⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_182⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_374`. -/
def items_of_state_374 : List (Item grammar) :=
  [⟨.Prod'c_initializer'1, 2, lookahead_set_183⟩,
   ⟨.Prod'c_initializer'2, 2, lookahead_set_183⟩,
   ⟨.Prod'initializer_list'2, 1, lookahead_set_161⟩,
   ⟨.Prod'initializer_list'3, 1, lookahead_set_161⟩]

/-- Coq `items_of_state_375`. -/
def items_of_state_375 : List (Item grammar) :=
  [⟨.Prod'c_initializer'1, 3, lookahead_set_183⟩]

/-- Coq `items_of_state_376`. -/
def items_of_state_376 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_162⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_162⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_163⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_163⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_163⟩,
   ⟨.Prod'assignment_expression'0, 0, lookahead_set_161⟩,
   ⟨.Prod'assignment_expression'1, 0, lookahead_set_161⟩,
   ⟨.Prod'c_initializer'0, 0, lookahead_set_161⟩,
   ⟨.Prod'c_initializer'1, 0, lookahead_set_161⟩,
   ⟨.Prod'c_initializer'2, 0, lookahead_set_161⟩,
   ⟨.Prod'c_initializer'2, 3, lookahead_set_183⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_164⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_164⟩,
   ⟨.Prod'conditional_expression'0, 0, lookahead_set_161⟩,
   ⟨.Prod'conditional_expression'1, 0, lookahead_set_161⟩,
   ⟨.Prod'designation'0, 0, lookahead_set_179⟩,
   ⟨.Prod'designator'0, 0, lookahead_set_180⟩,
   ⟨.Prod'designator'1, 0, lookahead_set_180⟩,
   ⟨.Prod'designator_list'0, 0, lookahead_set_180⟩,
   ⟨.Prod'designator_list'1, 0, lookahead_set_180⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_165⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_165⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_165⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_166⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_166⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_181⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_168⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_168⟩,
   ⟨.Prod'initializer_list'2, 2, lookahead_set_161⟩,
   ⟨.Prod'initializer_list'3, 2, lookahead_set_161⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_169⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_169⟩,
   ⟨.Prod'logical_OR_expression'0, 0, lookahead_set_170⟩,
   ⟨.Prod'logical_OR_expression'1, 0, lookahead_set_170⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_164⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_164⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_164⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_164⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_181⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_181⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_181⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_181⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_181⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_181⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_181⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_181⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_181⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_181⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_181⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_181⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_181⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_181⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_181⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_181⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_181⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_181⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_171⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_171⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_171⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_171⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_171⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_172⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_172⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_172⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_182⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_182⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_182⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_182⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_182⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_182⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_182⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_377`. -/
def items_of_state_377 : List (Item grammar) :=
  [⟨.Prod'c_initializer'2, 4, lookahead_set_183⟩]

/-- Coq `items_of_state_378`. -/
def items_of_state_378 : List (Item grammar) :=
  [⟨.Prod'designation'0, 1, lookahead_set_179⟩,
   ⟨.Prod'designator'0, 0, lookahead_set_180⟩,
   ⟨.Prod'designator'1, 0, lookahead_set_180⟩,
   ⟨.Prod'designator_list'1, 1, lookahead_set_180⟩]

/-- Coq `items_of_state_379`. -/
def items_of_state_379 : List (Item grammar) :=
  [⟨.Prod'designation'0, 2, lookahead_set_179⟩]

/-- Coq `items_of_state_380`. -/
def items_of_state_380 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_162⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_162⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_163⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_163⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_163⟩,
   ⟨.Prod'assignment_expression'0, 0, lookahead_set_161⟩,
   ⟨.Prod'assignment_expression'1, 0, lookahead_set_161⟩,
   ⟨.Prod'c_initializer'0, 0, lookahead_set_161⟩,
   ⟨.Prod'c_initializer'1, 0, lookahead_set_161⟩,
   ⟨.Prod'c_initializer'2, 0, lookahead_set_161⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_164⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_164⟩,
   ⟨.Prod'conditional_expression'0, 0, lookahead_set_161⟩,
   ⟨.Prod'conditional_expression'1, 0, lookahead_set_161⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_165⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_165⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_165⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_166⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_166⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_181⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_168⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_168⟩,
   ⟨.Prod'initializer_list'2, 3, lookahead_set_161⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_169⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_169⟩,
   ⟨.Prod'logical_OR_expression'0, 0, lookahead_set_170⟩,
   ⟨.Prod'logical_OR_expression'1, 0, lookahead_set_170⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_164⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_164⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_164⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_164⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_181⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_181⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_181⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_181⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_181⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_181⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_181⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_181⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_181⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_181⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_181⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_181⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_181⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_181⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_181⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_181⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_181⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_181⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_171⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_171⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_171⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_171⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_171⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_172⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_172⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_172⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_182⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_182⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_182⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_182⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_182⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_182⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_182⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_381`. -/
def items_of_state_381 : List (Item grammar) :=
  [⟨.Prod'initializer_list'2, 4, lookahead_set_161⟩]

/-- Coq `items_of_state_382`. -/
def items_of_state_382 : List (Item grammar) :=
  [⟨.Prod'c_initializer'0, 1, lookahead_set_183⟩]

/-- Coq `items_of_state_383`. -/
def items_of_state_383 : List (Item grammar) :=
  [⟨.Prod'initializer_list'3, 3, lookahead_set_161⟩]

/-- Coq `items_of_state_384`. -/
def items_of_state_384 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_162⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_162⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_163⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_163⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_163⟩,
   ⟨.Prod'assignment_expression'0, 0, lookahead_set_161⟩,
   ⟨.Prod'assignment_expression'1, 0, lookahead_set_161⟩,
   ⟨.Prod'c_initializer'0, 0, lookahead_set_161⟩,
   ⟨.Prod'c_initializer'1, 0, lookahead_set_161⟩,
   ⟨.Prod'c_initializer'2, 0, lookahead_set_161⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_164⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_164⟩,
   ⟨.Prod'conditional_expression'0, 0, lookahead_set_161⟩,
   ⟨.Prod'conditional_expression'1, 0, lookahead_set_161⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_165⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_165⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_165⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_166⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_166⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_181⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_168⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_168⟩,
   ⟨.Prod'initializer_list'0, 1, lookahead_set_161⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_169⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_169⟩,
   ⟨.Prod'logical_OR_expression'0, 0, lookahead_set_170⟩,
   ⟨.Prod'logical_OR_expression'1, 0, lookahead_set_170⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_164⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_164⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_164⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_164⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_181⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_181⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_181⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_181⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_181⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_181⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_181⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_181⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_181⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_181⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_181⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_181⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_181⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_181⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_181⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_181⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_181⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_181⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_171⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_171⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_171⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_171⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_171⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_172⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_172⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_172⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_182⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_182⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_182⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_182⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_182⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_182⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_182⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_385`. -/
def items_of_state_385 : List (Item grammar) :=
  [⟨.Prod'initializer_list'0, 2, lookahead_set_161⟩]

/-- Coq `items_of_state_386`. -/
def items_of_state_386 : List (Item grammar) :=
  [⟨.Prod'initializer_list'1, 1, lookahead_set_161⟩]

/-- Coq `items_of_state_387`. -/
def items_of_state_387 : List (Item grammar) :=
  [⟨.Prod'initializer_list'2, 1, lookahead_set_161⟩,
   ⟨.Prod'initializer_list'3, 1, lookahead_set_161⟩,
   ⟨.Prod'postfix_expression'9, 5, lookahead_set_24⟩,
   ⟨.Prod'postfix_expression'10, 5, lookahead_set_24⟩]

/-- Coq `items_of_state_388`. -/
def items_of_state_388 : List (Item grammar) :=
  [⟨.Prod'postfix_expression'9, 6, lookahead_set_24⟩]

/-- Coq `items_of_state_389`. -/
def items_of_state_389 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_162⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_162⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_163⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_163⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_163⟩,
   ⟨.Prod'assignment_expression'0, 0, lookahead_set_161⟩,
   ⟨.Prod'assignment_expression'1, 0, lookahead_set_161⟩,
   ⟨.Prod'c_initializer'0, 0, lookahead_set_161⟩,
   ⟨.Prod'c_initializer'1, 0, lookahead_set_161⟩,
   ⟨.Prod'c_initializer'2, 0, lookahead_set_161⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_164⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_164⟩,
   ⟨.Prod'conditional_expression'0, 0, lookahead_set_161⟩,
   ⟨.Prod'conditional_expression'1, 0, lookahead_set_161⟩,
   ⟨.Prod'designation'0, 0, lookahead_set_179⟩,
   ⟨.Prod'designator'0, 0, lookahead_set_180⟩,
   ⟨.Prod'designator'1, 0, lookahead_set_180⟩,
   ⟨.Prod'designator_list'0, 0, lookahead_set_180⟩,
   ⟨.Prod'designator_list'1, 0, lookahead_set_180⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_165⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_165⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_165⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_166⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_166⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_181⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_168⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_168⟩,
   ⟨.Prod'initializer_list'2, 2, lookahead_set_161⟩,
   ⟨.Prod'initializer_list'3, 2, lookahead_set_161⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_169⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_169⟩,
   ⟨.Prod'logical_OR_expression'0, 0, lookahead_set_170⟩,
   ⟨.Prod'logical_OR_expression'1, 0, lookahead_set_170⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_164⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_164⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_164⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_164⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_181⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_181⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_181⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_181⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_181⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_181⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_181⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_181⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_181⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_181⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_181⟩,
   ⟨.Prod'postfix_expression'10, 6, lookahead_set_24⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_181⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_181⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_181⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_181⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_181⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_181⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_181⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_171⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_171⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_171⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_171⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_171⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_172⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_172⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_172⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_182⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_182⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_182⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_182⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_182⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_182⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_182⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_390`. -/
def items_of_state_390 : List (Item grammar) :=
  [⟨.Prod'postfix_expression'10, 7, lookahead_set_24⟩]

/-- Coq `items_of_state_391`. -/
def items_of_state_391 : List (Item grammar) :=
  [⟨.Prod'expression'1, 1, lookahead_set_28⟩,
   ⟨.Prod'primary_expression'3, 2, lookahead_set_24⟩]

/-- Coq `items_of_state_392`. -/
def items_of_state_392 : List (Item grammar) :=
  [⟨.Prod'primary_expression'3, 3, lookahead_set_24⟩]

/-- Coq `items_of_state_393`. -/
def items_of_state_393 : List (Item grammar) :=
  [⟨.Prod'unary_expression'1, 2, lookahead_set_25⟩]

/-- Coq `items_of_state_394`. -/
def items_of_state_394 : List (Item grammar) :=
  [⟨.Prod'cast_expression'1, 2, lookahead_set_25⟩,
   ⟨.Prod'postfix_expression'9, 2, lookahead_set_24⟩,
   ⟨.Prod'postfix_expression'10, 2, lookahead_set_24⟩]

/-- Coq `items_of_state_395`. -/
def items_of_state_395 : List (Item grammar) :=
  [⟨.Prod'cast_expression'0, 0, lookahead_set_25⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_25⟩,
   ⟨.Prod'cast_expression'1, 3, lookahead_set_25⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_24⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_24⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_24⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_24⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_24⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_24⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_24⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_24⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_24⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_24⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_24⟩,
   ⟨.Prod'postfix_expression'9, 3, lookahead_set_24⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_24⟩,
   ⟨.Prod'postfix_expression'10, 3, lookahead_set_24⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_24⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_24⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_24⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_24⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_24⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_24⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_24⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_25⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_25⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_25⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_25⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_25⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_25⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_25⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_396`. -/
def items_of_state_396 : List (Item grammar) :=
  [⟨.Prod'cast_expression'1, 4, lookahead_set_25⟩]

/-- Coq `items_of_state_397`. -/
def items_of_state_397 : List (Item grammar) :=
  [⟨.Prod'argument_expression_list'1, 1, lookahead_set_28⟩,
   ⟨.Prod'attribute_specifier'1, 3, lookahead_set_42⟩]

/-- Coq `items_of_state_398`. -/
def items_of_state_398 : List (Item grammar) :=
  [⟨.Prod'attribute_specifier'1, 4, lookahead_set_42⟩]

/-- Coq `items_of_state_399`. -/
def items_of_state_399 : List (Item grammar) :=
  [⟨.Prod'postfix_expression'9, 2, lookahead_set_24⟩,
   ⟨.Prod'postfix_expression'10, 2, lookahead_set_24⟩,
   ⟨.Prod'unary_expression'5, 3, lookahead_set_25⟩]

/-- Coq `items_of_state_400`. -/
def items_of_state_400 : List (Item grammar) :=
  [⟨.Prod'postfix_expression'9, 3, lookahead_set_24⟩,
   ⟨.Prod'postfix_expression'10, 3, lookahead_set_24⟩,
   ⟨.Prod'unary_expression'5, 4, lookahead_set_25⟩]

/-- Coq `items_of_state_401`. -/
def items_of_state_401 : List (Item grammar) :=
  [⟨.Prod'unary_expression'4, 2, lookahead_set_25⟩]

/-- Coq `items_of_state_402`. -/
def items_of_state_402 : List (Item grammar) :=
  [⟨.Prod'static_assert_declaration'0, 3, lookahead_set_10⟩]

/-- Coq `items_of_state_403`. -/
def items_of_state_403 : List (Item grammar) :=
  [⟨.Prod'static_assert_declaration'0, 4, lookahead_set_10⟩]

/-- Coq `items_of_state_404`. -/
def items_of_state_404 : List (Item grammar) :=
  [⟨.Prod'static_assert_declaration'0, 5, lookahead_set_10⟩]

/-- Coq `items_of_state_405`. -/
def items_of_state_405 : List (Item grammar) :=
  [⟨.Prod'static_assert_declaration'0, 6, lookahead_set_10⟩]

/-- Coq `items_of_state_406`. -/
def items_of_state_406 : List (Item grammar) :=
  [⟨.Prod'static_assert_declaration'0, 7, lookahead_set_10⟩]

/-- Coq `items_of_state_407`. -/
def items_of_state_407 : List (Item grammar) :=
  [⟨.Prod'translation_unit'3, 1, lookahead_set_2⟩]

/-- Coq `items_of_state_408`. -/
def items_of_state_408 : List (Item grammar) :=
  [⟨.Prod'external_declaration'2, 1, lookahead_set_2⟩]

/-- Coq `items_of_state_409`. -/
def items_of_state_409 : List (Item grammar) :=
  [⟨.Prod'translation_unit_file'1, 1, lookahead_set_6⟩]

/-- Coq `items_of_state_411`. -/
def items_of_state_411 : List (Item grammar) :=
  [⟨.Prod'attribute_specifier'0, 0, lookahead_set_1⟩,
   ⟨.Prod'attribute_specifier'1, 0, lookahead_set_1⟩,
   ⟨.Prod'attribute_specifier'2, 0, lookahead_set_1⟩,
   ⟨.Prod'attribute_specifier'3, 0, lookahead_set_1⟩,
   ⟨.Prod'declaration'0, 0, lookahead_set_2⟩,
   ⟨.Prod'declaration'1, 0, lookahead_set_2⟩,
   ⟨.Prod'declaration'2, 0, lookahead_set_2⟩,
   ⟨.Prod'declaration_specifiers'0, 0, lookahead_set_3⟩,
   ⟨.Prod'declaration_specifiers'1, 0, lookahead_set_3⟩,
   ⟨.Prod'declaration_specifiers'2, 0, lookahead_set_3⟩,
   ⟨.Prod'declaration_specifiers'3, 0, lookahead_set_3⟩,
   ⟨.Prod'declaration_specifiers'4, 0, lookahead_set_3⟩,
   ⟨.Prod'enum_specifier'0, 0, lookahead_set_4⟩,
   ⟨.Prod'enum_specifier'1, 0, lookahead_set_4⟩,
   ⟨.Prod'enum_specifier'2, 0, lookahead_set_4⟩,
   ⟨.Prod'enum_specifier'3, 0, lookahead_set_4⟩,
   ⟨.Prod'enum_specifier'4, 0, lookahead_set_4⟩,
   ⟨.Prod'external_declaration'0, 0, lookahead_set_2⟩,
   ⟨.Prod'external_declaration'1, 0, lookahead_set_2⟩,
   ⟨.Prod'external_declaration'2, 0, lookahead_set_2⟩,
   ⟨.Prod'function_definition'0, 0, lookahead_set_2⟩,
   ⟨.Prod'function_definition'1, 0, lookahead_set_2⟩,
   ⟨.Prod'function_specifier'0, 0, lookahead_set_1⟩,
   ⟨.Prod'function_specifier'1, 0, lookahead_set_1⟩,
   ⟨.Prod'static_assert_declaration'0, 0, lookahead_set_2⟩,
   ⟨.Prod'storage_class_specifier'0, 0, lookahead_set_1⟩,
   ⟨.Prod'storage_class_specifier'1, 0, lookahead_set_1⟩,
   ⟨.Prod'storage_class_specifier'2, 0, lookahead_set_1⟩,
   ⟨.Prod'storage_class_specifier'3, 0, lookahead_set_1⟩,
   ⟨.Prod'storage_class_specifier'4, 0, lookahead_set_1⟩,
   ⟨.Prod'struct_or_union'0, 0, lookahead_set_5⟩,
   ⟨.Prod'struct_or_union'1, 0, lookahead_set_5⟩,
   ⟨.Prod'struct_or_union_specifier'0, 0, lookahead_set_4⟩,
   ⟨.Prod'struct_or_union_specifier'1, 0, lookahead_set_4⟩,
   ⟨.Prod'struct_or_union_specifier'2, 0, lookahead_set_4⟩,
   ⟨.Prod'translation_unit'1, 1, lookahead_set_2⟩,
   ⟨.Prod'translation_unit'2, 1, lookahead_set_2⟩,
   ⟨.Prod'translation_unit_file'0, 1, lookahead_set_6⟩,
   ⟨.Prod'type_qualifier_noattr'0, 0, lookahead_set_1⟩,
   ⟨.Prod'type_qualifier_noattr'1, 0, lookahead_set_1⟩,
   ⟨.Prod'type_qualifier_noattr'2, 0, lookahead_set_1⟩,
   ⟨.Prod'type_specifier'0, 0, lookahead_set_4⟩,
   ⟨.Prod'type_specifier'1, 0, lookahead_set_4⟩,
   ⟨.Prod'type_specifier'2, 0, lookahead_set_4⟩,
   ⟨.Prod'type_specifier'3, 0, lookahead_set_4⟩,
   ⟨.Prod'type_specifier'4, 0, lookahead_set_4⟩,
   ⟨.Prod'type_specifier'5, 0, lookahead_set_4⟩,
   ⟨.Prod'type_specifier'6, 0, lookahead_set_4⟩,
   ⟨.Prod'type_specifier'7, 0, lookahead_set_4⟩,
   ⟨.Prod'type_specifier'8, 0, lookahead_set_4⟩,
   ⟨.Prod'type_specifier'9, 0, lookahead_set_4⟩,
   ⟨.Prod'type_specifier'10, 0, lookahead_set_4⟩,
   ⟨.Prod'type_specifier'11, 0, lookahead_set_4⟩,
   ⟨.Prod'type_specifier'12, 0, lookahead_set_4⟩,
   ⟨.Prod'type_specifier'13, 0, lookahead_set_4⟩]

/-- Coq `items_of_state_412`. -/
def items_of_state_412 : List (Item grammar) :=
  [⟨.Prod'translation_unit'2, 2, lookahead_set_2⟩]

/-- Coq `items_of_state_413`. -/
def items_of_state_413 : List (Item grammar) :=
  [⟨.Prod'translation_unit_file'0, 2, lookahead_set_6⟩]

/-- Coq `items_of_state_414`. -/
def items_of_state_414 : List (Item grammar) :=
  [⟨.Prod'declaration'2, 1, lookahead_set_10⟩]

/-- Coq `items_of_state_415`. -/
def items_of_state_415 : List (Item grammar) :=
  [⟨.Prod'external_declaration'0, 1, lookahead_set_2⟩]

/-- Coq `items_of_state_416`. -/
def items_of_state_416 : List (Item grammar) :=
  [⟨.Prod'translation_unit'1, 2, lookahead_set_2⟩]

/-- Coq `items_of_state_417`. -/
def items_of_state_417 : List (Item grammar) :=
  [⟨.Prod'declaration'0, 1, lookahead_set_2⟩,
   ⟨.Prod'declaration'1, 1, lookahead_set_2⟩,
   ⟨.Prod'declarator'0, 0, lookahead_set_184⟩,
   ⟨.Prod'declarator_noattrend'0, 0, lookahead_set_185⟩,
   ⟨.Prod'declarator_noattrend'1, 0, lookahead_set_185⟩,
   ⟨.Prod'direct_declarator'0, 0, lookahead_set_186⟩,
   ⟨.Prod'direct_declarator'1, 0, lookahead_set_186⟩,
   ⟨.Prod'direct_declarator'2, 0, lookahead_set_186⟩,
   ⟨.Prod'direct_declarator'3, 0, lookahead_set_186⟩,
   ⟨.Prod'direct_declarator'4, 0, lookahead_set_186⟩,
   ⟨.Prod'direct_declarator'5, 0, lookahead_set_186⟩,
   ⟨.Prod'direct_declarator'6, 0, lookahead_set_186⟩,
   ⟨.Prod'direct_declarator'7, 0, lookahead_set_186⟩,
   ⟨.Prod'direct_declarator'8, 0, lookahead_set_186⟩,
   ⟨.Prod'direct_declarator'9, 0, lookahead_set_186⟩,
   ⟨.Prod'direct_declarator'10, 0, lookahead_set_186⟩,
   ⟨.Prod'direct_declarator'11, 0, lookahead_set_186⟩,
   ⟨.Prod'function_definition'0, 1, lookahead_set_2⟩,
   ⟨.Prod'function_definition'1, 1, lookahead_set_2⟩,
   ⟨.Prod'init_declarator'0, 0, lookahead_set_109⟩,
   ⟨.Prod'init_declarator'1, 0, lookahead_set_109⟩,
   ⟨.Prod'init_declarator_list'0, 0, lookahead_set_109⟩,
   ⟨.Prod'init_declarator_list'1, 0, lookahead_set_109⟩,
   ⟨.Prod'pointer'0, 0, lookahead_set_108⟩,
   ⟨.Prod'pointer'1, 0, lookahead_set_108⟩,
   ⟨.Prod'pointer'2, 0, lookahead_set_108⟩,
   ⟨.Prod'pointer'3, 0, lookahead_set_108⟩]

/-- Coq `items_of_state_418`. -/
def items_of_state_418 : List (Item grammar) :=
  [⟨.Prod'declaration'1, 2, lookahead_set_10⟩]

/-- Coq `items_of_state_419`. -/
def items_of_state_419 : List (Item grammar) :=
  [⟨.Prod'declaration'0, 2, lookahead_set_10⟩,
   ⟨.Prod'init_declarator_list'1, 1, lookahead_set_109⟩]

/-- Coq `items_of_state_420`. -/
def items_of_state_420 : List (Item grammar) :=
  [⟨.Prod'declaration'0, 3, lookahead_set_10⟩]

/-- Coq `items_of_state_421`. -/
def items_of_state_421 : List (Item grammar) :=
  [⟨.Prod'declarator'0, 0, lookahead_set_187⟩,
   ⟨.Prod'declarator_noattrend'0, 0, lookahead_set_188⟩,
   ⟨.Prod'declarator_noattrend'1, 0, lookahead_set_188⟩,
   ⟨.Prod'direct_declarator'0, 0, lookahead_set_189⟩,
   ⟨.Prod'direct_declarator'1, 0, lookahead_set_189⟩,
   ⟨.Prod'direct_declarator'2, 0, lookahead_set_189⟩,
   ⟨.Prod'direct_declarator'3, 0, lookahead_set_189⟩,
   ⟨.Prod'direct_declarator'4, 0, lookahead_set_189⟩,
   ⟨.Prod'direct_declarator'5, 0, lookahead_set_189⟩,
   ⟨.Prod'direct_declarator'6, 0, lookahead_set_189⟩,
   ⟨.Prod'direct_declarator'7, 0, lookahead_set_189⟩,
   ⟨.Prod'direct_declarator'8, 0, lookahead_set_189⟩,
   ⟨.Prod'direct_declarator'9, 0, lookahead_set_189⟩,
   ⟨.Prod'direct_declarator'10, 0, lookahead_set_189⟩,
   ⟨.Prod'direct_declarator'11, 0, lookahead_set_189⟩,
   ⟨.Prod'init_declarator'0, 0, lookahead_set_109⟩,
   ⟨.Prod'init_declarator'1, 0, lookahead_set_109⟩,
   ⟨.Prod'init_declarator_list'1, 2, lookahead_set_109⟩,
   ⟨.Prod'pointer'0, 0, lookahead_set_108⟩,
   ⟨.Prod'pointer'1, 0, lookahead_set_108⟩,
   ⟨.Prod'pointer'2, 0, lookahead_set_108⟩,
   ⟨.Prod'pointer'3, 0, lookahead_set_108⟩]

/-- Coq `items_of_state_422`. -/
def items_of_state_422 : List (Item grammar) :=
  [⟨.Prod'init_declarator_list'1, 3, lookahead_set_109⟩]

/-- Coq `items_of_state_423`. -/
def items_of_state_423 : List (Item grammar) :=
  [⟨.Prod'init_declarator'0, 1, lookahead_set_109⟩,
   ⟨.Prod'init_declarator'1, 1, lookahead_set_109⟩]

/-- Coq `items_of_state_424`. -/
def items_of_state_424 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_148⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_148⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_149⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_149⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_149⟩,
   ⟨.Prod'assignment_expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'assignment_expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'c_initializer'0, 0, lookahead_set_109⟩,
   ⟨.Prod'c_initializer'1, 0, lookahead_set_109⟩,
   ⟨.Prod'c_initializer'2, 0, lookahead_set_109⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_150⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_150⟩,
   ⟨.Prod'conditional_expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'conditional_expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_151⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_151⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_151⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_152⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_152⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_190⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_154⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_154⟩,
   ⟨.Prod'init_declarator'1, 2, lookahead_set_109⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_155⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_155⟩,
   ⟨.Prod'logical_OR_expression'0, 0, lookahead_set_156⟩,
   ⟨.Prod'logical_OR_expression'1, 0, lookahead_set_156⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_150⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_190⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_157⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_158⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_158⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_158⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_425`. -/
def items_of_state_425 : List (Item grammar) :=
  [⟨.Prod'init_declarator'1, 3, lookahead_set_109⟩]

/-- Coq `items_of_state_426`. -/
def items_of_state_426 : List (Item grammar) :=
  [⟨.Prod'init_declarator_list'0, 1, lookahead_set_109⟩]

/-- Coq `items_of_state_427`. -/
def items_of_state_427 : List (Item grammar) :=
  [⟨.Prod'attribute_specifier'0, 0, lookahead_set_192⟩,
   ⟨.Prod'attribute_specifier'1, 0, lookahead_set_192⟩,
   ⟨.Prod'attribute_specifier'2, 0, lookahead_set_192⟩,
   ⟨.Prod'attribute_specifier'3, 0, lookahead_set_192⟩,
   ⟨.Prod'attribute_specifier_list'0, 0, lookahead_set_184⟩,
   ⟨.Prod'attribute_specifier_list'1, 0, lookahead_set_184⟩,
   ⟨.Prod'declaration'0, 0, lookahead_set_193⟩,
   ⟨.Prod'declaration'1, 0, lookahead_set_193⟩,
   ⟨.Prod'declaration'2, 0, lookahead_set_193⟩,
   ⟨.Prod'declaration_list'0, 0, lookahead_set_193⟩,
   ⟨.Prod'declaration_list'1, 0, lookahead_set_193⟩,
   ⟨.Prod'declaration_specifiers'0, 0, lookahead_set_3⟩,
   ⟨.Prod'declaration_specifiers'1, 0, lookahead_set_3⟩,
   ⟨.Prod'declaration_specifiers'2, 0, lookahead_set_3⟩,
   ⟨.Prod'declaration_specifiers'3, 0, lookahead_set_3⟩,
   ⟨.Prod'declaration_specifiers'4, 0, lookahead_set_3⟩,
   ⟨.Prod'declarator'0, 1, lookahead_set_184⟩,
   ⟨.Prod'enum_specifier'0, 0, lookahead_set_4⟩,
   ⟨.Prod'enum_specifier'1, 0, lookahead_set_4⟩,
   ⟨.Prod'enum_specifier'2, 0, lookahead_set_4⟩,
   ⟨.Prod'enum_specifier'3, 0, lookahead_set_4⟩,
   ⟨.Prod'enum_specifier'4, 0, lookahead_set_4⟩,
   ⟨.Prod'function_definition'0, 2, lookahead_set_2⟩,
   ⟨.Prod'function_specifier'0, 0, lookahead_set_1⟩,
   ⟨.Prod'function_specifier'1, 0, lookahead_set_1⟩,
   ⟨.Prod'static_assert_declaration'0, 0, lookahead_set_193⟩,
   ⟨.Prod'storage_class_specifier'0, 0, lookahead_set_1⟩,
   ⟨.Prod'storage_class_specifier'1, 0, lookahead_set_1⟩,
   ⟨.Prod'storage_class_specifier'2, 0, lookahead_set_1⟩,
   ⟨.Prod'storage_class_specifier'3, 0, lookahead_set_1⟩,
   ⟨.Prod'storage_class_specifier'4, 0, lookahead_set_1⟩,
   ⟨.Prod'struct_or_union'0, 0, lookahead_set_5⟩,
   ⟨.Prod'struct_or_union'1, 0, lookahead_set_5⟩,
   ⟨.Prod'struct_or_union_specifier'0, 0, lookahead_set_4⟩,
   ⟨.Prod'struct_or_union_specifier'1, 0, lookahead_set_4⟩,
   ⟨.Prod'struct_or_union_specifier'2, 0, lookahead_set_4⟩,
   ⟨.Prod'type_qualifier_noattr'0, 0, lookahead_set_1⟩,
   ⟨.Prod'type_qualifier_noattr'1, 0, lookahead_set_1⟩,
   ⟨.Prod'type_qualifier_noattr'2, 0, lookahead_set_1⟩,
   ⟨.Prod'type_specifier'0, 0, lookahead_set_4⟩,
   ⟨.Prod'type_specifier'1, 0, lookahead_set_4⟩,
   ⟨.Prod'type_specifier'2, 0, lookahead_set_4⟩,
   ⟨.Prod'type_specifier'3, 0, lookahead_set_4⟩,
   ⟨.Prod'type_specifier'4, 0, lookahead_set_4⟩,
   ⟨.Prod'type_specifier'5, 0, lookahead_set_4⟩,
   ⟨.Prod'type_specifier'6, 0, lookahead_set_4⟩,
   ⟨.Prod'type_specifier'7, 0, lookahead_set_4⟩,
   ⟨.Prod'type_specifier'8, 0, lookahead_set_4⟩,
   ⟨.Prod'type_specifier'9, 0, lookahead_set_4⟩,
   ⟨.Prod'type_specifier'10, 0, lookahead_set_4⟩,
   ⟨.Prod'type_specifier'11, 0, lookahead_set_4⟩,
   ⟨.Prod'type_specifier'12, 0, lookahead_set_4⟩,
   ⟨.Prod'type_specifier'13, 0, lookahead_set_4⟩]

/-- Coq `items_of_state_428`. -/
def items_of_state_428 : List (Item grammar) :=
  [⟨.Prod'declaration'0, 1, lookahead_set_194⟩,
   ⟨.Prod'declaration'1, 1, lookahead_set_194⟩,
   ⟨.Prod'declarator'0, 0, lookahead_set_187⟩,
   ⟨.Prod'declarator_noattrend'0, 0, lookahead_set_188⟩,
   ⟨.Prod'declarator_noattrend'1, 0, lookahead_set_188⟩,
   ⟨.Prod'direct_declarator'0, 0, lookahead_set_189⟩,
   ⟨.Prod'direct_declarator'1, 0, lookahead_set_189⟩,
   ⟨.Prod'direct_declarator'2, 0, lookahead_set_189⟩,
   ⟨.Prod'direct_declarator'3, 0, lookahead_set_189⟩,
   ⟨.Prod'direct_declarator'4, 0, lookahead_set_189⟩,
   ⟨.Prod'direct_declarator'5, 0, lookahead_set_189⟩,
   ⟨.Prod'direct_declarator'6, 0, lookahead_set_189⟩,
   ⟨.Prod'direct_declarator'7, 0, lookahead_set_189⟩,
   ⟨.Prod'direct_declarator'8, 0, lookahead_set_189⟩,
   ⟨.Prod'direct_declarator'9, 0, lookahead_set_189⟩,
   ⟨.Prod'direct_declarator'10, 0, lookahead_set_189⟩,
   ⟨.Prod'direct_declarator'11, 0, lookahead_set_189⟩,
   ⟨.Prod'init_declarator'0, 0, lookahead_set_109⟩,
   ⟨.Prod'init_declarator'1, 0, lookahead_set_109⟩,
   ⟨.Prod'init_declarator_list'0, 0, lookahead_set_109⟩,
   ⟨.Prod'init_declarator_list'1, 0, lookahead_set_109⟩,
   ⟨.Prod'pointer'0, 0, lookahead_set_108⟩,
   ⟨.Prod'pointer'1, 0, lookahead_set_108⟩,
   ⟨.Prod'pointer'2, 0, lookahead_set_108⟩,
   ⟨.Prod'pointer'3, 0, lookahead_set_108⟩]

/-- Coq `items_of_state_429`. -/
def items_of_state_429 : List (Item grammar) :=
  [⟨.Prod'attribute_specifier'0, 0, lookahead_set_1⟩,
   ⟨.Prod'attribute_specifier'1, 0, lookahead_set_1⟩,
   ⟨.Prod'attribute_specifier'2, 0, lookahead_set_1⟩,
   ⟨.Prod'attribute_specifier'3, 0, lookahead_set_1⟩,
   ⟨.Prod'compound_statement'0, 0, lookahead_set_2⟩,
   ⟨.Prod'compound_statement'1, 0, lookahead_set_2⟩,
   ⟨.Prod'declaration'0, 0, lookahead_set_193⟩,
   ⟨.Prod'declaration'1, 0, lookahead_set_193⟩,
   ⟨.Prod'declaration'2, 0, lookahead_set_193⟩,
   ⟨.Prod'declaration_list'1, 1, lookahead_set_193⟩,
   ⟨.Prod'declaration_specifiers'0, 0, lookahead_set_3⟩,
   ⟨.Prod'declaration_specifiers'1, 0, lookahead_set_3⟩,
   ⟨.Prod'declaration_specifiers'2, 0, lookahead_set_3⟩,
   ⟨.Prod'declaration_specifiers'3, 0, lookahead_set_3⟩,
   ⟨.Prod'declaration_specifiers'4, 0, lookahead_set_3⟩,
   ⟨.Prod'enum_specifier'0, 0, lookahead_set_4⟩,
   ⟨.Prod'enum_specifier'1, 0, lookahead_set_4⟩,
   ⟨.Prod'enum_specifier'2, 0, lookahead_set_4⟩,
   ⟨.Prod'enum_specifier'3, 0, lookahead_set_4⟩,
   ⟨.Prod'enum_specifier'4, 0, lookahead_set_4⟩,
   ⟨.Prod'function_definition'0, 3, lookahead_set_2⟩,
   ⟨.Prod'function_specifier'0, 0, lookahead_set_1⟩,
   ⟨.Prod'function_specifier'1, 0, lookahead_set_1⟩,
   ⟨.Prod'static_assert_declaration'0, 0, lookahead_set_193⟩,
   ⟨.Prod'storage_class_specifier'0, 0, lookahead_set_1⟩,
   ⟨.Prod'storage_class_specifier'1, 0, lookahead_set_1⟩,
   ⟨.Prod'storage_class_specifier'2, 0, lookahead_set_1⟩,
   ⟨.Prod'storage_class_specifier'3, 0, lookahead_set_1⟩,
   ⟨.Prod'storage_class_specifier'4, 0, lookahead_set_1⟩,
   ⟨.Prod'struct_or_union'0, 0, lookahead_set_5⟩,
   ⟨.Prod'struct_or_union'1, 0, lookahead_set_5⟩,
   ⟨.Prod'struct_or_union_specifier'0, 0, lookahead_set_4⟩,
   ⟨.Prod'struct_or_union_specifier'1, 0, lookahead_set_4⟩,
   ⟨.Prod'struct_or_union_specifier'2, 0, lookahead_set_4⟩,
   ⟨.Prod'type_qualifier_noattr'0, 0, lookahead_set_1⟩,
   ⟨.Prod'type_qualifier_noattr'1, 0, lookahead_set_1⟩,
   ⟨.Prod'type_qualifier_noattr'2, 0, lookahead_set_1⟩,
   ⟨.Prod'type_specifier'0, 0, lookahead_set_4⟩,
   ⟨.Prod'type_specifier'1, 0, lookahead_set_4⟩,
   ⟨.Prod'type_specifier'2, 0, lookahead_set_4⟩,
   ⟨.Prod'type_specifier'3, 0, lookahead_set_4⟩,
   ⟨.Prod'type_specifier'4, 0, lookahead_set_4⟩,
   ⟨.Prod'type_specifier'5, 0, lookahead_set_4⟩,
   ⟨.Prod'type_specifier'6, 0, lookahead_set_4⟩,
   ⟨.Prod'type_specifier'7, 0, lookahead_set_4⟩,
   ⟨.Prod'type_specifier'8, 0, lookahead_set_4⟩,
   ⟨.Prod'type_specifier'9, 0, lookahead_set_4⟩,
   ⟨.Prod'type_specifier'10, 0, lookahead_set_4⟩,
   ⟨.Prod'type_specifier'11, 0, lookahead_set_4⟩,
   ⟨.Prod'type_specifier'12, 0, lookahead_set_4⟩,
   ⟨.Prod'type_specifier'13, 0, lookahead_set_4⟩]

/-- Coq `items_of_state_430`. -/
def items_of_state_430 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_148⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_148⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_149⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_149⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_149⟩,
   ⟨.Prod'asm_statement'0, 0, lookahead_set_194⟩,
   ⟨.Prod'assignment_expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'assignment_expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'attribute_specifier'0, 0, lookahead_set_1⟩,
   ⟨.Prod'attribute_specifier'1, 0, lookahead_set_1⟩,
   ⟨.Prod'attribute_specifier'2, 0, lookahead_set_1⟩,
   ⟨.Prod'attribute_specifier'3, 0, lookahead_set_1⟩,
   ⟨.Prod'block_item'0, 0, lookahead_set_194⟩,
   ⟨.Prod'block_item'1, 0, lookahead_set_194⟩,
   ⟨.Prod'block_item'2, 0, lookahead_set_194⟩,
   ⟨.Prod'block_item_list'0, 0, lookahead_set_194⟩,
   ⟨.Prod'block_item_list'1, 0, lookahead_set_194⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_150⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_150⟩,
   ⟨.Prod'compound_statement'0, 0, lookahead_set_194⟩,
   ⟨.Prod'compound_statement'0, 1, lookahead_set_195⟩,
   ⟨.Prod'compound_statement'1, 0, lookahead_set_194⟩,
   ⟨.Prod'compound_statement'1, 1, lookahead_set_195⟩,
   ⟨.Prod'conditional_expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'conditional_expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'declaration'0, 0, lookahead_set_194⟩,
   ⟨.Prod'declaration'1, 0, lookahead_set_194⟩,
   ⟨.Prod'declaration'2, 0, lookahead_set_194⟩,
   ⟨.Prod'declaration_specifiers'0, 0, lookahead_set_3⟩,
   ⟨.Prod'declaration_specifiers'1, 0, lookahead_set_3⟩,
   ⟨.Prod'declaration_specifiers'2, 0, lookahead_set_3⟩,
   ⟨.Prod'declaration_specifiers'3, 0, lookahead_set_3⟩,
   ⟨.Prod'declaration_specifiers'4, 0, lookahead_set_3⟩,
   ⟨.Prod'enum_specifier'0, 0, lookahead_set_4⟩,
   ⟨.Prod'enum_specifier'1, 0, lookahead_set_4⟩,
   ⟨.Prod'enum_specifier'2, 0, lookahead_set_4⟩,
   ⟨.Prod'enum_specifier'3, 0, lookahead_set_4⟩,
   ⟨.Prod'enum_specifier'4, 0, lookahead_set_4⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_151⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_151⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_151⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_152⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_152⟩,
   ⟨.Prod'expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'expression_statement'0, 0, lookahead_set_194⟩,
   ⟨.Prod'expression_statement'1, 0, lookahead_set_194⟩,
   ⟨.Prod'function_specifier'0, 0, lookahead_set_1⟩,
   ⟨.Prod'function_specifier'1, 0, lookahead_set_1⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_190⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_154⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_154⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'0, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'1, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'2, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'3, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'4, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'5, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'6, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'7, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'8, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'9, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'10, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'11, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'12, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'13, 0, lookahead_set_194⟩,
   ⟨.Prod'jump_statement'0, 0, lookahead_set_194⟩,
   ⟨.Prod'jump_statement'1, 0, lookahead_set_194⟩,
   ⟨.Prod'jump_statement'2, 0, lookahead_set_194⟩,
   ⟨.Prod'jump_statement'3, 0, lookahead_set_194⟩,
   ⟨.Prod'jump_statement'4, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'0, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'1, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'2, 0, lookahead_set_194⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_155⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_155⟩,
   ⟨.Prod'logical_OR_expression'0, 0, lookahead_set_156⟩,
   ⟨.Prod'logical_OR_expression'1, 0, lookahead_set_156⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_150⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_190⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_157⟩,
   ⟨.Prod'selection_statement_dangerous'0, 0, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_dangerous'1, 0, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_dangerous'2, 0, lookahead_set_194⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_158⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_158⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_158⟩,
   ⟨.Prod'statement_dangerous'0, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'1, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'2, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'3, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'4, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'5, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'6, 0, lookahead_set_194⟩,
   ⟨.Prod'static_assert_declaration'0, 0, lookahead_set_194⟩,
   ⟨.Prod'storage_class_specifier'0, 0, lookahead_set_1⟩,
   ⟨.Prod'storage_class_specifier'1, 0, lookahead_set_1⟩,
   ⟨.Prod'storage_class_specifier'2, 0, lookahead_set_1⟩,
   ⟨.Prod'storage_class_specifier'3, 0, lookahead_set_1⟩,
   ⟨.Prod'storage_class_specifier'4, 0, lookahead_set_1⟩,
   ⟨.Prod'struct_or_union'0, 0, lookahead_set_5⟩,
   ⟨.Prod'struct_or_union'1, 0, lookahead_set_5⟩,
   ⟨.Prod'struct_or_union_specifier'0, 0, lookahead_set_4⟩,
   ⟨.Prod'struct_or_union_specifier'1, 0, lookahead_set_4⟩,
   ⟨.Prod'struct_or_union_specifier'2, 0, lookahead_set_4⟩,
   ⟨.Prod'type_qualifier_noattr'0, 0, lookahead_set_1⟩,
   ⟨.Prod'type_qualifier_noattr'1, 0, lookahead_set_1⟩,
   ⟨.Prod'type_qualifier_noattr'2, 0, lookahead_set_1⟩,
   ⟨.Prod'type_specifier'0, 0, lookahead_set_4⟩,
   ⟨.Prod'type_specifier'1, 0, lookahead_set_4⟩,
   ⟨.Prod'type_specifier'2, 0, lookahead_set_4⟩,
   ⟨.Prod'type_specifier'3, 0, lookahead_set_4⟩,
   ⟨.Prod'type_specifier'4, 0, lookahead_set_4⟩,
   ⟨.Prod'type_specifier'5, 0, lookahead_set_4⟩,
   ⟨.Prod'type_specifier'6, 0, lookahead_set_4⟩,
   ⟨.Prod'type_specifier'7, 0, lookahead_set_4⟩,
   ⟨.Prod'type_specifier'8, 0, lookahead_set_4⟩,
   ⟨.Prod'type_specifier'9, 0, lookahead_set_4⟩,
   ⟨.Prod'type_specifier'10, 0, lookahead_set_4⟩,
   ⟨.Prod'type_specifier'11, 0, lookahead_set_4⟩,
   ⟨.Prod'type_specifier'12, 0, lookahead_set_4⟩,
   ⟨.Prod'type_specifier'13, 0, lookahead_set_4⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_431`. -/
def items_of_state_431 : List (Item grammar) :=
  [⟨.Prod'iteration_statement_statement_dangerous_'0, 1, lookahead_set_194⟩]

/-- Coq `items_of_state_432`. -/
def items_of_state_432 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_26⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_26⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_27⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_27⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_27⟩,
   ⟨.Prod'assignment_expression'0, 0, lookahead_set_28⟩,
   ⟨.Prod'assignment_expression'1, 0, lookahead_set_28⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_30⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_30⟩,
   ⟨.Prod'conditional_expression'0, 0, lookahead_set_28⟩,
   ⟨.Prod'conditional_expression'1, 0, lookahead_set_28⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_31⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_31⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_31⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_32⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_32⟩,
   ⟨.Prod'expression'0, 0, lookahead_set_28⟩,
   ⟨.Prod'expression'1, 0, lookahead_set_28⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_33⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_34⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_34⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'0, 2, lookahead_set_194⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_35⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_35⟩,
   ⟨.Prod'logical_OR_expression'0, 0, lookahead_set_36⟩,
   ⟨.Prod'logical_OR_expression'1, 0, lookahead_set_36⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_30⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_30⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_30⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_30⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_33⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_37⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_38⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_38⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_38⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_433`. -/
def items_of_state_433 : List (Item grammar) :=
  [⟨.Prod'expression'1, 1, lookahead_set_28⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'0, 3, lookahead_set_194⟩]

/-- Coq `items_of_state_434`. -/
def items_of_state_434 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_148⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_148⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_149⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_149⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_149⟩,
   ⟨.Prod'asm_statement'0, 0, lookahead_set_194⟩,
   ⟨.Prod'assignment_expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'assignment_expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_150⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_150⟩,
   ⟨.Prod'compound_statement'0, 0, lookahead_set_194⟩,
   ⟨.Prod'compound_statement'1, 0, lookahead_set_194⟩,
   ⟨.Prod'conditional_expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'conditional_expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_151⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_151⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_151⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_152⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_152⟩,
   ⟨.Prod'expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'expression_statement'0, 0, lookahead_set_194⟩,
   ⟨.Prod'expression_statement'1, 0, lookahead_set_194⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_190⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_154⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_154⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'0, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'0, 4, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'1, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'2, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'3, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'4, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'5, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'6, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'7, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'8, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'9, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'10, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'11, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'12, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'13, 0, lookahead_set_194⟩,
   ⟨.Prod'jump_statement'0, 0, lookahead_set_194⟩,
   ⟨.Prod'jump_statement'1, 0, lookahead_set_194⟩,
   ⟨.Prod'jump_statement'2, 0, lookahead_set_194⟩,
   ⟨.Prod'jump_statement'3, 0, lookahead_set_194⟩,
   ⟨.Prod'jump_statement'4, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'0, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'1, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'2, 0, lookahead_set_194⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_155⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_155⟩,
   ⟨.Prod'logical_OR_expression'0, 0, lookahead_set_156⟩,
   ⟨.Prod'logical_OR_expression'1, 0, lookahead_set_156⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_150⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_190⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_157⟩,
   ⟨.Prod'selection_statement_dangerous'0, 0, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_dangerous'1, 0, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_dangerous'2, 0, lookahead_set_194⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_158⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_158⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_158⟩,
   ⟨.Prod'statement_dangerous'0, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'1, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'2, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'3, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'4, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'5, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'6, 0, lookahead_set_194⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_435`. -/
def items_of_state_435 : List (Item grammar) :=
  [⟨.Prod'selection_statement_dangerous'2, 1, lookahead_set_194⟩]

/-- Coq `items_of_state_436`. -/
def items_of_state_436 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_26⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_26⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_27⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_27⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_27⟩,
   ⟨.Prod'assignment_expression'0, 0, lookahead_set_28⟩,
   ⟨.Prod'assignment_expression'1, 0, lookahead_set_28⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_30⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_30⟩,
   ⟨.Prod'conditional_expression'0, 0, lookahead_set_28⟩,
   ⟨.Prod'conditional_expression'1, 0, lookahead_set_28⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_31⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_31⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_31⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_32⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_32⟩,
   ⟨.Prod'expression'0, 0, lookahead_set_28⟩,
   ⟨.Prod'expression'1, 0, lookahead_set_28⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_33⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_34⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_34⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_35⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_35⟩,
   ⟨.Prod'logical_OR_expression'0, 0, lookahead_set_36⟩,
   ⟨.Prod'logical_OR_expression'1, 0, lookahead_set_36⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_30⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_30⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_30⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_30⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_33⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_37⟩,
   ⟨.Prod'selection_statement_dangerous'2, 2, lookahead_set_194⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_38⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_38⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_38⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_437`. -/
def items_of_state_437 : List (Item grammar) :=
  [⟨.Prod'expression'1, 1, lookahead_set_28⟩,
   ⟨.Prod'selection_statement_dangerous'2, 3, lookahead_set_194⟩]

/-- Coq `items_of_state_438`. -/
def items_of_state_438 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_148⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_148⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_149⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_149⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_149⟩,
   ⟨.Prod'asm_statement'0, 0, lookahead_set_194⟩,
   ⟨.Prod'assignment_expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'assignment_expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_150⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_150⟩,
   ⟨.Prod'compound_statement'0, 0, lookahead_set_194⟩,
   ⟨.Prod'compound_statement'1, 0, lookahead_set_194⟩,
   ⟨.Prod'conditional_expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'conditional_expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_151⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_151⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_151⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_152⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_152⟩,
   ⟨.Prod'expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'expression_statement'0, 0, lookahead_set_194⟩,
   ⟨.Prod'expression_statement'1, 0, lookahead_set_194⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_190⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_154⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_154⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'0, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'1, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'2, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'3, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'4, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'5, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'6, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'7, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'8, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'9, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'10, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'11, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'12, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'13, 0, lookahead_set_194⟩,
   ⟨.Prod'jump_statement'0, 0, lookahead_set_194⟩,
   ⟨.Prod'jump_statement'1, 0, lookahead_set_194⟩,
   ⟨.Prod'jump_statement'2, 0, lookahead_set_194⟩,
   ⟨.Prod'jump_statement'3, 0, lookahead_set_194⟩,
   ⟨.Prod'jump_statement'4, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'0, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'1, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'2, 0, lookahead_set_194⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_155⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_155⟩,
   ⟨.Prod'logical_OR_expression'0, 0, lookahead_set_156⟩,
   ⟨.Prod'logical_OR_expression'1, 0, lookahead_set_156⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_150⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_190⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_157⟩,
   ⟨.Prod'selection_statement_dangerous'0, 0, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_dangerous'1, 0, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_dangerous'2, 0, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_dangerous'2, 4, lookahead_set_194⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_158⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_158⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_158⟩,
   ⟨.Prod'statement_dangerous'0, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'1, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'2, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'3, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'4, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'5, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'6, 0, lookahead_set_194⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_439`. -/
def items_of_state_439 : List (Item grammar) :=
  [⟨.Prod'expression_statement'1, 1, lookahead_set_196⟩]

/-- Coq `items_of_state_440`. -/
def items_of_state_440 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_148⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_148⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_149⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_149⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_149⟩,
   ⟨.Prod'assignment_expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'assignment_expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_150⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_150⟩,
   ⟨.Prod'conditional_expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'conditional_expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_151⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_151⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_151⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_152⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_152⟩,
   ⟨.Prod'expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_190⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_154⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_154⟩,
   ⟨.Prod'jump_statement'3, 1, lookahead_set_196⟩,
   ⟨.Prod'jump_statement'4, 1, lookahead_set_196⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_155⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_155⟩,
   ⟨.Prod'logical_OR_expression'0, 0, lookahead_set_156⟩,
   ⟨.Prod'logical_OR_expression'1, 0, lookahead_set_156⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_150⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_190⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_157⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_158⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_158⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_158⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_441`. -/
def items_of_state_441 : List (Item grammar) :=
  [⟨.Prod'jump_statement'4, 2, lookahead_set_196⟩]

/-- Coq `items_of_state_442`. -/
def items_of_state_442 : List (Item grammar) :=
  [⟨.Prod'expression'1, 1, lookahead_set_109⟩,
   ⟨.Prod'jump_statement'3, 2, lookahead_set_196⟩]

/-- Coq `items_of_state_443`. -/
def items_of_state_443 : List (Item grammar) :=
  [⟨.Prod'jump_statement'3, 3, lookahead_set_196⟩]

/-- Coq `items_of_state_444`. -/
def items_of_state_444 : List (Item grammar) :=
  [⟨.Prod'labeled_statement_statement_dangerous_'0, 1, lookahead_set_194⟩]

/-- Coq `items_of_state_445`. -/
def items_of_state_445 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_148⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_148⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_149⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_149⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_149⟩,
   ⟨.Prod'asm_statement'0, 0, lookahead_set_194⟩,
   ⟨.Prod'assignment_expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'assignment_expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_150⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_150⟩,
   ⟨.Prod'compound_statement'0, 0, lookahead_set_194⟩,
   ⟨.Prod'compound_statement'1, 0, lookahead_set_194⟩,
   ⟨.Prod'conditional_expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'conditional_expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_151⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_151⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_151⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_152⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_152⟩,
   ⟨.Prod'expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'expression_statement'0, 0, lookahead_set_194⟩,
   ⟨.Prod'expression_statement'1, 0, lookahead_set_194⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_190⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_154⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_154⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'0, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'1, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'2, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'3, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'4, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'5, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'6, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'7, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'8, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'9, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'10, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'11, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'12, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'13, 0, lookahead_set_194⟩,
   ⟨.Prod'jump_statement'0, 0, lookahead_set_194⟩,
   ⟨.Prod'jump_statement'1, 0, lookahead_set_194⟩,
   ⟨.Prod'jump_statement'2, 0, lookahead_set_194⟩,
   ⟨.Prod'jump_statement'3, 0, lookahead_set_194⟩,
   ⟨.Prod'jump_statement'4, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'0, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'0, 2, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'1, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'2, 0, lookahead_set_194⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_155⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_155⟩,
   ⟨.Prod'logical_OR_expression'0, 0, lookahead_set_156⟩,
   ⟨.Prod'logical_OR_expression'1, 0, lookahead_set_156⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_150⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_190⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_157⟩,
   ⟨.Prod'selection_statement_dangerous'0, 0, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_dangerous'1, 0, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_dangerous'2, 0, lookahead_set_194⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_158⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_158⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_158⟩,
   ⟨.Prod'statement_dangerous'0, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'1, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'2, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'3, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'4, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'5, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'6, 0, lookahead_set_194⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_446`. -/
def items_of_state_446 : List (Item grammar) :=
  [⟨.Prod'selection_statement_dangerous'0, 1, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_dangerous'1, 1, lookahead_set_194⟩]

/-- Coq `items_of_state_447`. -/
def items_of_state_447 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_26⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_26⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_27⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_27⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_27⟩,
   ⟨.Prod'assignment_expression'0, 0, lookahead_set_28⟩,
   ⟨.Prod'assignment_expression'1, 0, lookahead_set_28⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_30⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_30⟩,
   ⟨.Prod'conditional_expression'0, 0, lookahead_set_28⟩,
   ⟨.Prod'conditional_expression'1, 0, lookahead_set_28⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_31⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_31⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_31⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_32⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_32⟩,
   ⟨.Prod'expression'0, 0, lookahead_set_28⟩,
   ⟨.Prod'expression'1, 0, lookahead_set_28⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_33⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_34⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_34⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_35⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_35⟩,
   ⟨.Prod'logical_OR_expression'0, 0, lookahead_set_36⟩,
   ⟨.Prod'logical_OR_expression'1, 0, lookahead_set_36⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_30⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_30⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_30⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_30⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_33⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_37⟩,
   ⟨.Prod'selection_statement_dangerous'0, 2, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_dangerous'1, 2, lookahead_set_194⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_38⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_38⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_38⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_448`. -/
def items_of_state_448 : List (Item grammar) :=
  [⟨.Prod'expression'1, 1, lookahead_set_28⟩,
   ⟨.Prod'selection_statement_dangerous'0, 3, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_dangerous'1, 3, lookahead_set_194⟩]

/-- Coq `items_of_state_449`. -/
def items_of_state_449 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_148⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_148⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_149⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_149⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_149⟩,
   ⟨.Prod'asm_statement'0, 0, lookahead_set_196⟩,
   ⟨.Prod'assignment_expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'assignment_expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_150⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_150⟩,
   ⟨.Prod'compound_statement'0, 0, lookahead_set_196⟩,
   ⟨.Prod'compound_statement'1, 0, lookahead_set_196⟩,
   ⟨.Prod'conditional_expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'conditional_expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_151⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_151⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_151⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_152⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_152⟩,
   ⟨.Prod'expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'expression_statement'0, 0, lookahead_set_196⟩,
   ⟨.Prod'expression_statement'1, 0, lookahead_set_196⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_190⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_154⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_154⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'0, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'1, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'2, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'3, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'4, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'5, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'6, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'7, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'8, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'9, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'10, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'11, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'12, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'13, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_safe_'0, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'1, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'2, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'3, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'4, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'5, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'6, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'7, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'8, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'9, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'10, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'11, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'12, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'13, 0, lookahead_set_197⟩,
   ⟨.Prod'jump_statement'0, 0, lookahead_set_196⟩,
   ⟨.Prod'jump_statement'1, 0, lookahead_set_196⟩,
   ⟨.Prod'jump_statement'2, 0, lookahead_set_196⟩,
   ⟨.Prod'jump_statement'3, 0, lookahead_set_196⟩,
   ⟨.Prod'jump_statement'4, 0, lookahead_set_196⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'0, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'1, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'2, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_safe_'0, 0, lookahead_set_197⟩,
   ⟨.Prod'labeled_statement_statement_safe_'1, 0, lookahead_set_197⟩,
   ⟨.Prod'labeled_statement_statement_safe_'2, 0, lookahead_set_197⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_155⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_155⟩,
   ⟨.Prod'logical_OR_expression'0, 0, lookahead_set_156⟩,
   ⟨.Prod'logical_OR_expression'1, 0, lookahead_set_156⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_150⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_190⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_157⟩,
   ⟨.Prod'selection_statement_dangerous'0, 0, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_dangerous'0, 4, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_dangerous'1, 0, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_dangerous'1, 4, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_dangerous'2, 0, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_safe'0, 0, lookahead_set_197⟩,
   ⟨.Prod'selection_statement_safe'1, 0, lookahead_set_197⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_158⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_158⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_158⟩,
   ⟨.Prod'statement_dangerous'0, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'1, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'2, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'3, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'4, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'5, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'6, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_safe'0, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'1, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'2, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'3, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'4, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'5, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'6, 0, lookahead_set_197⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_450`. -/
def items_of_state_450 : List (Item grammar) :=
  [⟨.Prod'iteration_statement_statement_dangerous_'0, 1, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_safe_'0, 1, lookahead_set_197⟩]

/-- Coq `items_of_state_451`. -/
def items_of_state_451 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_26⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_26⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_27⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_27⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_27⟩,
   ⟨.Prod'assignment_expression'0, 0, lookahead_set_28⟩,
   ⟨.Prod'assignment_expression'1, 0, lookahead_set_28⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_30⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_30⟩,
   ⟨.Prod'conditional_expression'0, 0, lookahead_set_28⟩,
   ⟨.Prod'conditional_expression'1, 0, lookahead_set_28⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_31⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_31⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_31⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_32⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_32⟩,
   ⟨.Prod'expression'0, 0, lookahead_set_28⟩,
   ⟨.Prod'expression'1, 0, lookahead_set_28⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_33⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_34⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_34⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'0, 2, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_safe_'0, 2, lookahead_set_197⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_35⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_35⟩,
   ⟨.Prod'logical_OR_expression'0, 0, lookahead_set_36⟩,
   ⟨.Prod'logical_OR_expression'1, 0, lookahead_set_36⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_30⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_30⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_30⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_30⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_33⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_37⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_38⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_38⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_38⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_452`. -/
def items_of_state_452 : List (Item grammar) :=
  [⟨.Prod'expression'1, 1, lookahead_set_28⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'0, 3, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_safe_'0, 3, lookahead_set_197⟩]

/-- Coq `items_of_state_453`. -/
def items_of_state_453 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_148⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_148⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_149⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_149⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_149⟩,
   ⟨.Prod'asm_statement'0, 0, lookahead_set_196⟩,
   ⟨.Prod'assignment_expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'assignment_expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_150⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_150⟩,
   ⟨.Prod'compound_statement'0, 0, lookahead_set_196⟩,
   ⟨.Prod'compound_statement'1, 0, lookahead_set_196⟩,
   ⟨.Prod'conditional_expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'conditional_expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_151⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_151⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_151⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_152⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_152⟩,
   ⟨.Prod'expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'expression_statement'0, 0, lookahead_set_196⟩,
   ⟨.Prod'expression_statement'1, 0, lookahead_set_196⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_190⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_154⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_154⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'0, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'0, 4, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'1, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'2, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'3, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'4, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'5, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'6, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'7, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'8, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'9, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'10, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'11, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'12, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'13, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_safe_'0, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'0, 4, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'1, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'2, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'3, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'4, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'5, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'6, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'7, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'8, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'9, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'10, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'11, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'12, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'13, 0, lookahead_set_197⟩,
   ⟨.Prod'jump_statement'0, 0, lookahead_set_196⟩,
   ⟨.Prod'jump_statement'1, 0, lookahead_set_196⟩,
   ⟨.Prod'jump_statement'2, 0, lookahead_set_196⟩,
   ⟨.Prod'jump_statement'3, 0, lookahead_set_196⟩,
   ⟨.Prod'jump_statement'4, 0, lookahead_set_196⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'0, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'1, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'2, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_safe_'0, 0, lookahead_set_197⟩,
   ⟨.Prod'labeled_statement_statement_safe_'1, 0, lookahead_set_197⟩,
   ⟨.Prod'labeled_statement_statement_safe_'2, 0, lookahead_set_197⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_155⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_155⟩,
   ⟨.Prod'logical_OR_expression'0, 0, lookahead_set_156⟩,
   ⟨.Prod'logical_OR_expression'1, 0, lookahead_set_156⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_150⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_190⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_157⟩,
   ⟨.Prod'selection_statement_dangerous'0, 0, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_dangerous'1, 0, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_dangerous'2, 0, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_safe'0, 0, lookahead_set_197⟩,
   ⟨.Prod'selection_statement_safe'1, 0, lookahead_set_197⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_158⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_158⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_158⟩,
   ⟨.Prod'statement_dangerous'0, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'1, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'2, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'3, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'4, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'5, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'6, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_safe'0, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'1, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'2, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'3, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'4, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'5, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'6, 0, lookahead_set_197⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_454`. -/
def items_of_state_454 : List (Item grammar) :=
  [⟨.Prod'selection_statement_dangerous'2, 1, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_safe'1, 1, lookahead_set_197⟩]

/-- Coq `items_of_state_455`. -/
def items_of_state_455 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_26⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_26⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_27⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_27⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_27⟩,
   ⟨.Prod'assignment_expression'0, 0, lookahead_set_28⟩,
   ⟨.Prod'assignment_expression'1, 0, lookahead_set_28⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_30⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_30⟩,
   ⟨.Prod'conditional_expression'0, 0, lookahead_set_28⟩,
   ⟨.Prod'conditional_expression'1, 0, lookahead_set_28⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_31⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_31⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_31⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_32⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_32⟩,
   ⟨.Prod'expression'0, 0, lookahead_set_28⟩,
   ⟨.Prod'expression'1, 0, lookahead_set_28⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_33⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_34⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_34⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_35⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_35⟩,
   ⟨.Prod'logical_OR_expression'0, 0, lookahead_set_36⟩,
   ⟨.Prod'logical_OR_expression'1, 0, lookahead_set_36⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_30⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_30⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_30⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_30⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_33⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_37⟩,
   ⟨.Prod'selection_statement_dangerous'2, 2, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_safe'1, 2, lookahead_set_197⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_38⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_38⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_38⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_456`. -/
def items_of_state_456 : List (Item grammar) :=
  [⟨.Prod'expression'1, 1, lookahead_set_28⟩,
   ⟨.Prod'selection_statement_dangerous'2, 3, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_safe'1, 3, lookahead_set_197⟩]

/-- Coq `items_of_state_457`. -/
def items_of_state_457 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_148⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_148⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_149⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_149⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_149⟩,
   ⟨.Prod'asm_statement'0, 0, lookahead_set_196⟩,
   ⟨.Prod'assignment_expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'assignment_expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_150⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_150⟩,
   ⟨.Prod'compound_statement'0, 0, lookahead_set_196⟩,
   ⟨.Prod'compound_statement'1, 0, lookahead_set_196⟩,
   ⟨.Prod'conditional_expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'conditional_expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_151⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_151⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_151⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_152⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_152⟩,
   ⟨.Prod'expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'expression_statement'0, 0, lookahead_set_196⟩,
   ⟨.Prod'expression_statement'1, 0, lookahead_set_196⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_190⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_154⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_154⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'0, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'1, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'2, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'3, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'4, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'5, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'6, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'7, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'8, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'9, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'10, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'11, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'12, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'13, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_safe_'0, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'1, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'2, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'3, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'4, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'5, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'6, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'7, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'8, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'9, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'10, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'11, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'12, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'13, 0, lookahead_set_197⟩,
   ⟨.Prod'jump_statement'0, 0, lookahead_set_196⟩,
   ⟨.Prod'jump_statement'1, 0, lookahead_set_196⟩,
   ⟨.Prod'jump_statement'2, 0, lookahead_set_196⟩,
   ⟨.Prod'jump_statement'3, 0, lookahead_set_196⟩,
   ⟨.Prod'jump_statement'4, 0, lookahead_set_196⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'0, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'1, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'2, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_safe_'0, 0, lookahead_set_197⟩,
   ⟨.Prod'labeled_statement_statement_safe_'1, 0, lookahead_set_197⟩,
   ⟨.Prod'labeled_statement_statement_safe_'2, 0, lookahead_set_197⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_155⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_155⟩,
   ⟨.Prod'logical_OR_expression'0, 0, lookahead_set_156⟩,
   ⟨.Prod'logical_OR_expression'1, 0, lookahead_set_156⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_150⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_190⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_157⟩,
   ⟨.Prod'selection_statement_dangerous'0, 0, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_dangerous'1, 0, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_dangerous'2, 0, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_dangerous'2, 4, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_safe'0, 0, lookahead_set_197⟩,
   ⟨.Prod'selection_statement_safe'1, 0, lookahead_set_197⟩,
   ⟨.Prod'selection_statement_safe'1, 4, lookahead_set_197⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_158⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_158⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_158⟩,
   ⟨.Prod'statement_dangerous'0, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'1, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'2, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'3, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'4, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'5, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'6, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_safe'0, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'1, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'2, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'3, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'4, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'5, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'6, 0, lookahead_set_197⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_458`. -/
def items_of_state_458 : List (Item grammar) :=
  [⟨.Prod'labeled_statement_statement_dangerous_'0, 1, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_safe_'0, 1, lookahead_set_197⟩]

/-- Coq `items_of_state_459`. -/
def items_of_state_459 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_148⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_148⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_149⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_149⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_149⟩,
   ⟨.Prod'asm_statement'0, 0, lookahead_set_196⟩,
   ⟨.Prod'assignment_expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'assignment_expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_150⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_150⟩,
   ⟨.Prod'compound_statement'0, 0, lookahead_set_196⟩,
   ⟨.Prod'compound_statement'1, 0, lookahead_set_196⟩,
   ⟨.Prod'conditional_expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'conditional_expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_151⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_151⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_151⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_152⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_152⟩,
   ⟨.Prod'expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'expression_statement'0, 0, lookahead_set_196⟩,
   ⟨.Prod'expression_statement'1, 0, lookahead_set_196⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_190⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_154⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_154⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'0, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'1, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'2, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'3, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'4, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'5, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'6, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'7, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'8, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'9, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'10, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'11, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'12, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'13, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_safe_'0, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'1, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'2, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'3, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'4, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'5, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'6, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'7, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'8, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'9, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'10, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'11, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'12, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'13, 0, lookahead_set_197⟩,
   ⟨.Prod'jump_statement'0, 0, lookahead_set_196⟩,
   ⟨.Prod'jump_statement'1, 0, lookahead_set_196⟩,
   ⟨.Prod'jump_statement'2, 0, lookahead_set_196⟩,
   ⟨.Prod'jump_statement'3, 0, lookahead_set_196⟩,
   ⟨.Prod'jump_statement'4, 0, lookahead_set_196⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'0, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'0, 2, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'1, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'2, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_safe_'0, 0, lookahead_set_197⟩,
   ⟨.Prod'labeled_statement_statement_safe_'0, 2, lookahead_set_197⟩,
   ⟨.Prod'labeled_statement_statement_safe_'1, 0, lookahead_set_197⟩,
   ⟨.Prod'labeled_statement_statement_safe_'2, 0, lookahead_set_197⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_155⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_155⟩,
   ⟨.Prod'logical_OR_expression'0, 0, lookahead_set_156⟩,
   ⟨.Prod'logical_OR_expression'1, 0, lookahead_set_156⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_150⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_190⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_157⟩,
   ⟨.Prod'selection_statement_dangerous'0, 0, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_dangerous'1, 0, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_dangerous'2, 0, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_safe'0, 0, lookahead_set_197⟩,
   ⟨.Prod'selection_statement_safe'1, 0, lookahead_set_197⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_158⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_158⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_158⟩,
   ⟨.Prod'statement_dangerous'0, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'1, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'2, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'3, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'4, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'5, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'6, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_safe'0, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'1, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'2, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'3, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'4, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'5, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'6, 0, lookahead_set_197⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_460`. -/
def items_of_state_460 : List (Item grammar) :=
  [⟨.Prod'selection_statement_dangerous'0, 1, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_dangerous'1, 1, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_safe'0, 1, lookahead_set_197⟩]

/-- Coq `items_of_state_461`. -/
def items_of_state_461 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_26⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_26⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_27⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_27⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_27⟩,
   ⟨.Prod'assignment_expression'0, 0, lookahead_set_28⟩,
   ⟨.Prod'assignment_expression'1, 0, lookahead_set_28⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_30⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_30⟩,
   ⟨.Prod'conditional_expression'0, 0, lookahead_set_28⟩,
   ⟨.Prod'conditional_expression'1, 0, lookahead_set_28⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_31⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_31⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_31⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_32⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_32⟩,
   ⟨.Prod'expression'0, 0, lookahead_set_28⟩,
   ⟨.Prod'expression'1, 0, lookahead_set_28⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_33⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_34⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_34⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_35⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_35⟩,
   ⟨.Prod'logical_OR_expression'0, 0, lookahead_set_36⟩,
   ⟨.Prod'logical_OR_expression'1, 0, lookahead_set_36⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_30⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_30⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_30⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_30⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_33⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_37⟩,
   ⟨.Prod'selection_statement_dangerous'0, 2, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_dangerous'1, 2, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_safe'0, 2, lookahead_set_197⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_38⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_38⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_38⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_462`. -/
def items_of_state_462 : List (Item grammar) :=
  [⟨.Prod'expression'1, 1, lookahead_set_28⟩,
   ⟨.Prod'selection_statement_dangerous'0, 3, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_dangerous'1, 3, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_safe'0, 3, lookahead_set_197⟩]

/-- Coq `items_of_state_463`. -/
def items_of_state_463 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_148⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_148⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_149⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_149⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_149⟩,
   ⟨.Prod'asm_statement'0, 0, lookahead_set_196⟩,
   ⟨.Prod'assignment_expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'assignment_expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_150⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_150⟩,
   ⟨.Prod'compound_statement'0, 0, lookahead_set_196⟩,
   ⟨.Prod'compound_statement'1, 0, lookahead_set_196⟩,
   ⟨.Prod'conditional_expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'conditional_expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_151⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_151⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_151⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_152⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_152⟩,
   ⟨.Prod'expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'expression_statement'0, 0, lookahead_set_196⟩,
   ⟨.Prod'expression_statement'1, 0, lookahead_set_196⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_190⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_154⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_154⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'0, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'1, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'2, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'3, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'4, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'5, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'6, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'7, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'8, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'9, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'10, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'11, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'12, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'13, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_safe_'0, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'1, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'2, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'3, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'4, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'5, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'6, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'7, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'8, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'9, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'10, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'11, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'12, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'13, 0, lookahead_set_197⟩,
   ⟨.Prod'jump_statement'0, 0, lookahead_set_196⟩,
   ⟨.Prod'jump_statement'1, 0, lookahead_set_196⟩,
   ⟨.Prod'jump_statement'2, 0, lookahead_set_196⟩,
   ⟨.Prod'jump_statement'3, 0, lookahead_set_196⟩,
   ⟨.Prod'jump_statement'4, 0, lookahead_set_196⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'0, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'1, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'2, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_safe_'0, 0, lookahead_set_197⟩,
   ⟨.Prod'labeled_statement_statement_safe_'1, 0, lookahead_set_197⟩,
   ⟨.Prod'labeled_statement_statement_safe_'2, 0, lookahead_set_197⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_155⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_155⟩,
   ⟨.Prod'logical_OR_expression'0, 0, lookahead_set_156⟩,
   ⟨.Prod'logical_OR_expression'1, 0, lookahead_set_156⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_150⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_190⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_157⟩,
   ⟨.Prod'selection_statement_dangerous'0, 0, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_dangerous'0, 4, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_dangerous'1, 0, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_dangerous'1, 4, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_dangerous'2, 0, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_safe'0, 0, lookahead_set_197⟩,
   ⟨.Prod'selection_statement_safe'0, 4, lookahead_set_197⟩,
   ⟨.Prod'selection_statement_safe'1, 0, lookahead_set_197⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_158⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_158⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_158⟩,
   ⟨.Prod'statement_dangerous'0, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'1, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'2, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'3, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'4, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'5, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'6, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_safe'0, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'1, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'2, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'3, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'4, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'5, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'6, 0, lookahead_set_197⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_464`. -/
def items_of_state_464 : List (Item grammar) :=
  [⟨.Prod'jump_statement'0, 1, lookahead_set_196⟩]

/-- Coq `items_of_state_465`. -/
def items_of_state_465 : List (Item grammar) :=
  [⟨.Prod'jump_statement'0, 2, lookahead_set_196⟩]

/-- Coq `items_of_state_466`. -/
def items_of_state_466 : List (Item grammar) :=
  [⟨.Prod'jump_statement'0, 3, lookahead_set_196⟩]

/-- Coq `items_of_state_467`. -/
def items_of_state_467 : List (Item grammar) :=
  [⟨.Prod'iteration_statement_statement_dangerous_'2, 1, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'3, 1, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'4, 1, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'5, 1, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'6, 1, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'7, 1, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'8, 1, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'9, 1, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'10, 1, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'11, 1, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'12, 1, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'13, 1, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_safe_'2, 1, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'3, 1, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'4, 1, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'5, 1, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'6, 1, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'7, 1, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'8, 1, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'9, 1, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'10, 1, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'11, 1, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'12, 1, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'13, 1, lookahead_set_197⟩]

/-- Coq `items_of_state_468`. -/
def items_of_state_468 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_148⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_148⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_149⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_149⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_149⟩,
   ⟨.Prod'assignment_expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'assignment_expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'attribute_specifier'0, 0, lookahead_set_1⟩,
   ⟨.Prod'attribute_specifier'1, 0, lookahead_set_1⟩,
   ⟨.Prod'attribute_specifier'2, 0, lookahead_set_1⟩,
   ⟨.Prod'attribute_specifier'3, 0, lookahead_set_1⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_150⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_150⟩,
   ⟨.Prod'conditional_expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'conditional_expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'declaration'0, 0, lookahead_set_198⟩,
   ⟨.Prod'declaration'1, 0, lookahead_set_198⟩,
   ⟨.Prod'declaration'2, 0, lookahead_set_198⟩,
   ⟨.Prod'declaration_specifiers'0, 0, lookahead_set_3⟩,
   ⟨.Prod'declaration_specifiers'1, 0, lookahead_set_3⟩,
   ⟨.Prod'declaration_specifiers'2, 0, lookahead_set_3⟩,
   ⟨.Prod'declaration_specifiers'3, 0, lookahead_set_3⟩,
   ⟨.Prod'declaration_specifiers'4, 0, lookahead_set_3⟩,
   ⟨.Prod'enum_specifier'0, 0, lookahead_set_4⟩,
   ⟨.Prod'enum_specifier'1, 0, lookahead_set_4⟩,
   ⟨.Prod'enum_specifier'2, 0, lookahead_set_4⟩,
   ⟨.Prod'enum_specifier'3, 0, lookahead_set_4⟩,
   ⟨.Prod'enum_specifier'4, 0, lookahead_set_4⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_151⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_151⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_151⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_152⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_152⟩,
   ⟨.Prod'expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'function_specifier'0, 0, lookahead_set_1⟩,
   ⟨.Prod'function_specifier'1, 0, lookahead_set_1⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_190⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_154⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_154⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'2, 2, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'3, 2, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'4, 2, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'5, 2, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'6, 2, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'7, 2, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'8, 2, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'9, 2, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'10, 2, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'11, 2, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'12, 2, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'13, 2, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_safe_'2, 2, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'3, 2, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'4, 2, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'5, 2, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'6, 2, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'7, 2, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'8, 2, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'9, 2, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'10, 2, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'11, 2, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'12, 2, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'13, 2, lookahead_set_197⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_155⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_155⟩,
   ⟨.Prod'logical_OR_expression'0, 0, lookahead_set_156⟩,
   ⟨.Prod'logical_OR_expression'1, 0, lookahead_set_156⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_150⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_190⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_157⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_158⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_158⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_158⟩,
   ⟨.Prod'static_assert_declaration'0, 0, lookahead_set_198⟩,
   ⟨.Prod'storage_class_specifier'0, 0, lookahead_set_1⟩,
   ⟨.Prod'storage_class_specifier'1, 0, lookahead_set_1⟩,
   ⟨.Prod'storage_class_specifier'2, 0, lookahead_set_1⟩,
   ⟨.Prod'storage_class_specifier'3, 0, lookahead_set_1⟩,
   ⟨.Prod'storage_class_specifier'4, 0, lookahead_set_1⟩,
   ⟨.Prod'struct_or_union'0, 0, lookahead_set_5⟩,
   ⟨.Prod'struct_or_union'1, 0, lookahead_set_5⟩,
   ⟨.Prod'struct_or_union_specifier'0, 0, lookahead_set_4⟩,
   ⟨.Prod'struct_or_union_specifier'1, 0, lookahead_set_4⟩,
   ⟨.Prod'struct_or_union_specifier'2, 0, lookahead_set_4⟩,
   ⟨.Prod'type_qualifier_noattr'0, 0, lookahead_set_1⟩,
   ⟨.Prod'type_qualifier_noattr'1, 0, lookahead_set_1⟩,
   ⟨.Prod'type_qualifier_noattr'2, 0, lookahead_set_1⟩,
   ⟨.Prod'type_specifier'0, 0, lookahead_set_4⟩,
   ⟨.Prod'type_specifier'1, 0, lookahead_set_4⟩,
   ⟨.Prod'type_specifier'2, 0, lookahead_set_4⟩,
   ⟨.Prod'type_specifier'3, 0, lookahead_set_4⟩,
   ⟨.Prod'type_specifier'4, 0, lookahead_set_4⟩,
   ⟨.Prod'type_specifier'5, 0, lookahead_set_4⟩,
   ⟨.Prod'type_specifier'6, 0, lookahead_set_4⟩,
   ⟨.Prod'type_specifier'7, 0, lookahead_set_4⟩,
   ⟨.Prod'type_specifier'8, 0, lookahead_set_4⟩,
   ⟨.Prod'type_specifier'9, 0, lookahead_set_4⟩,
   ⟨.Prod'type_specifier'10, 0, lookahead_set_4⟩,
   ⟨.Prod'type_specifier'11, 0, lookahead_set_4⟩,
   ⟨.Prod'type_specifier'12, 0, lookahead_set_4⟩,
   ⟨.Prod'type_specifier'13, 0, lookahead_set_4⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_469`. -/
def items_of_state_469 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_148⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_148⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_149⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_149⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_149⟩,
   ⟨.Prod'assignment_expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'assignment_expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_150⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_150⟩,
   ⟨.Prod'conditional_expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'conditional_expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_151⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_151⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_151⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_152⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_152⟩,
   ⟨.Prod'expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_190⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_154⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_154⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'4, 3, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'7, 3, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'10, 3, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'13, 3, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_safe_'4, 3, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'7, 3, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'10, 3, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'13, 3, lookahead_set_197⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_155⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_155⟩,
   ⟨.Prod'logical_OR_expression'0, 0, lookahead_set_156⟩,
   ⟨.Prod'logical_OR_expression'1, 0, lookahead_set_156⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_150⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_190⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_157⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_158⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_158⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_158⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_470`. -/
def items_of_state_470 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_26⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_26⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_27⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_27⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_27⟩,
   ⟨.Prod'assignment_expression'0, 0, lookahead_set_28⟩,
   ⟨.Prod'assignment_expression'1, 0, lookahead_set_28⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_30⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_30⟩,
   ⟨.Prod'conditional_expression'0, 0, lookahead_set_28⟩,
   ⟨.Prod'conditional_expression'1, 0, lookahead_set_28⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_31⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_31⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_31⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_32⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_32⟩,
   ⟨.Prod'expression'0, 0, lookahead_set_28⟩,
   ⟨.Prod'expression'1, 0, lookahead_set_28⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_33⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_34⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_34⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'7, 4, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'13, 4, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_safe_'7, 4, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'13, 4, lookahead_set_197⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_35⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_35⟩,
   ⟨.Prod'logical_OR_expression'0, 0, lookahead_set_36⟩,
   ⟨.Prod'logical_OR_expression'1, 0, lookahead_set_36⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_30⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_30⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_30⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_30⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_33⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_37⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_38⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_38⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_38⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_471`. -/
def items_of_state_471 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_148⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_148⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_149⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_149⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_149⟩,
   ⟨.Prod'asm_statement'0, 0, lookahead_set_196⟩,
   ⟨.Prod'assignment_expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'assignment_expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_150⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_150⟩,
   ⟨.Prod'compound_statement'0, 0, lookahead_set_196⟩,
   ⟨.Prod'compound_statement'1, 0, lookahead_set_196⟩,
   ⟨.Prod'conditional_expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'conditional_expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_151⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_151⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_151⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_152⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_152⟩,
   ⟨.Prod'expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'expression_statement'0, 0, lookahead_set_196⟩,
   ⟨.Prod'expression_statement'1, 0, lookahead_set_196⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_190⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_154⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_154⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'0, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'1, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'2, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'3, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'4, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'5, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'6, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'7, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'8, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'9, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'10, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'11, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'12, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'13, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'13, 5, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_safe_'0, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'1, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'2, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'3, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'4, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'5, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'6, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'7, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'8, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'9, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'10, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'11, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'12, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'13, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'13, 5, lookahead_set_197⟩,
   ⟨.Prod'jump_statement'0, 0, lookahead_set_196⟩,
   ⟨.Prod'jump_statement'1, 0, lookahead_set_196⟩,
   ⟨.Prod'jump_statement'2, 0, lookahead_set_196⟩,
   ⟨.Prod'jump_statement'3, 0, lookahead_set_196⟩,
   ⟨.Prod'jump_statement'4, 0, lookahead_set_196⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'0, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'1, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'2, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_safe_'0, 0, lookahead_set_197⟩,
   ⟨.Prod'labeled_statement_statement_safe_'1, 0, lookahead_set_197⟩,
   ⟨.Prod'labeled_statement_statement_safe_'2, 0, lookahead_set_197⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_155⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_155⟩,
   ⟨.Prod'logical_OR_expression'0, 0, lookahead_set_156⟩,
   ⟨.Prod'logical_OR_expression'1, 0, lookahead_set_156⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_150⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_190⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_157⟩,
   ⟨.Prod'selection_statement_dangerous'0, 0, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_dangerous'1, 0, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_dangerous'2, 0, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_safe'0, 0, lookahead_set_197⟩,
   ⟨.Prod'selection_statement_safe'1, 0, lookahead_set_197⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_158⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_158⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_158⟩,
   ⟨.Prod'statement_dangerous'0, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'1, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'2, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'3, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'4, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'5, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'6, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_safe'0, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'1, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'2, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'3, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'4, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'5, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'6, 0, lookahead_set_197⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_472`. -/
def items_of_state_472 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_148⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_148⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_149⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_149⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_149⟩,
   ⟨.Prod'asm_statement'0, 0, lookahead_set_199⟩,
   ⟨.Prod'assignment_expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'assignment_expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_150⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_150⟩,
   ⟨.Prod'compound_statement'0, 0, lookahead_set_199⟩,
   ⟨.Prod'compound_statement'1, 0, lookahead_set_199⟩,
   ⟨.Prod'conditional_expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'conditional_expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_151⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_151⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_151⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_152⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_152⟩,
   ⟨.Prod'expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'expression_statement'0, 0, lookahead_set_199⟩,
   ⟨.Prod'expression_statement'1, 0, lookahead_set_199⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_190⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_154⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_154⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'0, 0, lookahead_set_199⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'1, 0, lookahead_set_199⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'1, 1, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'2, 0, lookahead_set_199⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'3, 0, lookahead_set_199⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'4, 0, lookahead_set_199⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'5, 0, lookahead_set_199⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'6, 0, lookahead_set_199⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'7, 0, lookahead_set_199⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'8, 0, lookahead_set_199⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'9, 0, lookahead_set_199⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'10, 0, lookahead_set_199⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'11, 0, lookahead_set_199⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'12, 0, lookahead_set_199⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'13, 0, lookahead_set_199⟩,
   ⟨.Prod'iteration_statement_statement_safe_'1, 1, lookahead_set_197⟩,
   ⟨.Prod'jump_statement'0, 0, lookahead_set_199⟩,
   ⟨.Prod'jump_statement'1, 0, lookahead_set_199⟩,
   ⟨.Prod'jump_statement'2, 0, lookahead_set_199⟩,
   ⟨.Prod'jump_statement'3, 0, lookahead_set_199⟩,
   ⟨.Prod'jump_statement'4, 0, lookahead_set_199⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'0, 0, lookahead_set_199⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'1, 0, lookahead_set_199⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'2, 0, lookahead_set_199⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_155⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_155⟩,
   ⟨.Prod'logical_OR_expression'0, 0, lookahead_set_156⟩,
   ⟨.Prod'logical_OR_expression'1, 0, lookahead_set_156⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_150⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_190⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_157⟩,
   ⟨.Prod'selection_statement_dangerous'0, 0, lookahead_set_199⟩,
   ⟨.Prod'selection_statement_dangerous'1, 0, lookahead_set_199⟩,
   ⟨.Prod'selection_statement_dangerous'2, 0, lookahead_set_199⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_158⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_158⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_158⟩,
   ⟨.Prod'statement_dangerous'0, 0, lookahead_set_199⟩,
   ⟨.Prod'statement_dangerous'1, 0, lookahead_set_199⟩,
   ⟨.Prod'statement_dangerous'2, 0, lookahead_set_199⟩,
   ⟨.Prod'statement_dangerous'3, 0, lookahead_set_199⟩,
   ⟨.Prod'statement_dangerous'4, 0, lookahead_set_199⟩,
   ⟨.Prod'statement_dangerous'5, 0, lookahead_set_199⟩,
   ⟨.Prod'statement_dangerous'6, 0, lookahead_set_199⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_473`. -/
def items_of_state_473 : List (Item grammar) :=
  [⟨.Prod'iteration_statement_statement_dangerous_'2, 1, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'3, 1, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'4, 1, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'5, 1, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'6, 1, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'7, 1, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'8, 1, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'9, 1, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'10, 1, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'11, 1, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'12, 1, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'13, 1, lookahead_set_194⟩]

/-- Coq `items_of_state_474`. -/
def items_of_state_474 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_148⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_148⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_149⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_149⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_149⟩,
   ⟨.Prod'assignment_expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'assignment_expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'attribute_specifier'0, 0, lookahead_set_1⟩,
   ⟨.Prod'attribute_specifier'1, 0, lookahead_set_1⟩,
   ⟨.Prod'attribute_specifier'2, 0, lookahead_set_1⟩,
   ⟨.Prod'attribute_specifier'3, 0, lookahead_set_1⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_150⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_150⟩,
   ⟨.Prod'conditional_expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'conditional_expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'declaration'0, 0, lookahead_set_198⟩,
   ⟨.Prod'declaration'1, 0, lookahead_set_198⟩,
   ⟨.Prod'declaration'2, 0, lookahead_set_198⟩,
   ⟨.Prod'declaration_specifiers'0, 0, lookahead_set_3⟩,
   ⟨.Prod'declaration_specifiers'1, 0, lookahead_set_3⟩,
   ⟨.Prod'declaration_specifiers'2, 0, lookahead_set_3⟩,
   ⟨.Prod'declaration_specifiers'3, 0, lookahead_set_3⟩,
   ⟨.Prod'declaration_specifiers'4, 0, lookahead_set_3⟩,
   ⟨.Prod'enum_specifier'0, 0, lookahead_set_4⟩,
   ⟨.Prod'enum_specifier'1, 0, lookahead_set_4⟩,
   ⟨.Prod'enum_specifier'2, 0, lookahead_set_4⟩,
   ⟨.Prod'enum_specifier'3, 0, lookahead_set_4⟩,
   ⟨.Prod'enum_specifier'4, 0, lookahead_set_4⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_151⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_151⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_151⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_152⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_152⟩,
   ⟨.Prod'expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'function_specifier'0, 0, lookahead_set_1⟩,
   ⟨.Prod'function_specifier'1, 0, lookahead_set_1⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_190⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_154⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_154⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'2, 2, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'3, 2, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'4, 2, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'5, 2, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'6, 2, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'7, 2, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'8, 2, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'9, 2, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'10, 2, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'11, 2, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'12, 2, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'13, 2, lookahead_set_194⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_155⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_155⟩,
   ⟨.Prod'logical_OR_expression'0, 0, lookahead_set_156⟩,
   ⟨.Prod'logical_OR_expression'1, 0, lookahead_set_156⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_150⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_190⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_157⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_158⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_158⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_158⟩,
   ⟨.Prod'static_assert_declaration'0, 0, lookahead_set_198⟩,
   ⟨.Prod'storage_class_specifier'0, 0, lookahead_set_1⟩,
   ⟨.Prod'storage_class_specifier'1, 0, lookahead_set_1⟩,
   ⟨.Prod'storage_class_specifier'2, 0, lookahead_set_1⟩,
   ⟨.Prod'storage_class_specifier'3, 0, lookahead_set_1⟩,
   ⟨.Prod'storage_class_specifier'4, 0, lookahead_set_1⟩,
   ⟨.Prod'struct_or_union'0, 0, lookahead_set_5⟩,
   ⟨.Prod'struct_or_union'1, 0, lookahead_set_5⟩,
   ⟨.Prod'struct_or_union_specifier'0, 0, lookahead_set_4⟩,
   ⟨.Prod'struct_or_union_specifier'1, 0, lookahead_set_4⟩,
   ⟨.Prod'struct_or_union_specifier'2, 0, lookahead_set_4⟩,
   ⟨.Prod'type_qualifier_noattr'0, 0, lookahead_set_1⟩,
   ⟨.Prod'type_qualifier_noattr'1, 0, lookahead_set_1⟩,
   ⟨.Prod'type_qualifier_noattr'2, 0, lookahead_set_1⟩,
   ⟨.Prod'type_specifier'0, 0, lookahead_set_4⟩,
   ⟨.Prod'type_specifier'1, 0, lookahead_set_4⟩,
   ⟨.Prod'type_specifier'2, 0, lookahead_set_4⟩,
   ⟨.Prod'type_specifier'3, 0, lookahead_set_4⟩,
   ⟨.Prod'type_specifier'4, 0, lookahead_set_4⟩,
   ⟨.Prod'type_specifier'5, 0, lookahead_set_4⟩,
   ⟨.Prod'type_specifier'6, 0, lookahead_set_4⟩,
   ⟨.Prod'type_specifier'7, 0, lookahead_set_4⟩,
   ⟨.Prod'type_specifier'8, 0, lookahead_set_4⟩,
   ⟨.Prod'type_specifier'9, 0, lookahead_set_4⟩,
   ⟨.Prod'type_specifier'10, 0, lookahead_set_4⟩,
   ⟨.Prod'type_specifier'11, 0, lookahead_set_4⟩,
   ⟨.Prod'type_specifier'12, 0, lookahead_set_4⟩,
   ⟨.Prod'type_specifier'13, 0, lookahead_set_4⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_475`. -/
def items_of_state_475 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_148⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_148⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_149⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_149⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_149⟩,
   ⟨.Prod'assignment_expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'assignment_expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_150⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_150⟩,
   ⟨.Prod'conditional_expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'conditional_expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_151⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_151⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_151⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_152⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_152⟩,
   ⟨.Prod'expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_190⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_154⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_154⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'4, 3, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'7, 3, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'10, 3, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'13, 3, lookahead_set_194⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_155⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_155⟩,
   ⟨.Prod'logical_OR_expression'0, 0, lookahead_set_156⟩,
   ⟨.Prod'logical_OR_expression'1, 0, lookahead_set_156⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_150⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_190⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_157⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_158⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_158⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_158⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_476`. -/
def items_of_state_476 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_26⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_26⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_27⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_27⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_27⟩,
   ⟨.Prod'assignment_expression'0, 0, lookahead_set_28⟩,
   ⟨.Prod'assignment_expression'1, 0, lookahead_set_28⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_30⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_30⟩,
   ⟨.Prod'conditional_expression'0, 0, lookahead_set_28⟩,
   ⟨.Prod'conditional_expression'1, 0, lookahead_set_28⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_31⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_31⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_31⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_32⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_32⟩,
   ⟨.Prod'expression'0, 0, lookahead_set_28⟩,
   ⟨.Prod'expression'1, 0, lookahead_set_28⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_33⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_34⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_34⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'7, 4, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'13, 4, lookahead_set_194⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_35⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_35⟩,
   ⟨.Prod'logical_OR_expression'0, 0, lookahead_set_36⟩,
   ⟨.Prod'logical_OR_expression'1, 0, lookahead_set_36⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_30⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_30⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_30⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_30⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_33⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_37⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_38⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_38⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_38⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_477`. -/
def items_of_state_477 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_148⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_148⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_149⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_149⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_149⟩,
   ⟨.Prod'asm_statement'0, 0, lookahead_set_194⟩,
   ⟨.Prod'assignment_expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'assignment_expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_150⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_150⟩,
   ⟨.Prod'compound_statement'0, 0, lookahead_set_194⟩,
   ⟨.Prod'compound_statement'1, 0, lookahead_set_194⟩,
   ⟨.Prod'conditional_expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'conditional_expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_151⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_151⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_151⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_152⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_152⟩,
   ⟨.Prod'expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'expression_statement'0, 0, lookahead_set_194⟩,
   ⟨.Prod'expression_statement'1, 0, lookahead_set_194⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_190⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_154⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_154⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'0, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'1, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'2, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'3, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'4, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'5, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'6, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'7, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'8, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'9, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'10, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'11, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'12, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'13, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'13, 5, lookahead_set_194⟩,
   ⟨.Prod'jump_statement'0, 0, lookahead_set_194⟩,
   ⟨.Prod'jump_statement'1, 0, lookahead_set_194⟩,
   ⟨.Prod'jump_statement'2, 0, lookahead_set_194⟩,
   ⟨.Prod'jump_statement'3, 0, lookahead_set_194⟩,
   ⟨.Prod'jump_statement'4, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'0, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'1, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'2, 0, lookahead_set_194⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_155⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_155⟩,
   ⟨.Prod'logical_OR_expression'0, 0, lookahead_set_156⟩,
   ⟨.Prod'logical_OR_expression'1, 0, lookahead_set_156⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_150⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_190⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_157⟩,
   ⟨.Prod'selection_statement_dangerous'0, 0, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_dangerous'1, 0, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_dangerous'2, 0, lookahead_set_194⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_158⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_158⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_158⟩,
   ⟨.Prod'statement_dangerous'0, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'1, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'2, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'3, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'4, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'5, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'6, 0, lookahead_set_194⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_478`. -/
def items_of_state_478 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_148⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_148⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_149⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_149⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_149⟩,
   ⟨.Prod'asm_statement'0, 0, lookahead_set_199⟩,
   ⟨.Prod'assignment_expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'assignment_expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_150⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_150⟩,
   ⟨.Prod'compound_statement'0, 0, lookahead_set_199⟩,
   ⟨.Prod'compound_statement'1, 0, lookahead_set_199⟩,
   ⟨.Prod'conditional_expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'conditional_expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_151⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_151⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_151⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_152⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_152⟩,
   ⟨.Prod'expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'expression_statement'0, 0, lookahead_set_199⟩,
   ⟨.Prod'expression_statement'1, 0, lookahead_set_199⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_190⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_154⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_154⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'0, 0, lookahead_set_199⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'1, 0, lookahead_set_199⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'1, 1, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'2, 0, lookahead_set_199⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'3, 0, lookahead_set_199⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'4, 0, lookahead_set_199⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'5, 0, lookahead_set_199⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'6, 0, lookahead_set_199⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'7, 0, lookahead_set_199⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'8, 0, lookahead_set_199⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'9, 0, lookahead_set_199⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'10, 0, lookahead_set_199⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'11, 0, lookahead_set_199⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'12, 0, lookahead_set_199⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'13, 0, lookahead_set_199⟩,
   ⟨.Prod'jump_statement'0, 0, lookahead_set_199⟩,
   ⟨.Prod'jump_statement'1, 0, lookahead_set_199⟩,
   ⟨.Prod'jump_statement'2, 0, lookahead_set_199⟩,
   ⟨.Prod'jump_statement'3, 0, lookahead_set_199⟩,
   ⟨.Prod'jump_statement'4, 0, lookahead_set_199⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'0, 0, lookahead_set_199⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'1, 0, lookahead_set_199⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'2, 0, lookahead_set_199⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_155⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_155⟩,
   ⟨.Prod'logical_OR_expression'0, 0, lookahead_set_156⟩,
   ⟨.Prod'logical_OR_expression'1, 0, lookahead_set_156⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_150⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_190⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_157⟩,
   ⟨.Prod'selection_statement_dangerous'0, 0, lookahead_set_199⟩,
   ⟨.Prod'selection_statement_dangerous'1, 0, lookahead_set_199⟩,
   ⟨.Prod'selection_statement_dangerous'2, 0, lookahead_set_199⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_158⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_158⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_158⟩,
   ⟨.Prod'statement_dangerous'0, 0, lookahead_set_199⟩,
   ⟨.Prod'statement_dangerous'1, 0, lookahead_set_199⟩,
   ⟨.Prod'statement_dangerous'2, 0, lookahead_set_199⟩,
   ⟨.Prod'statement_dangerous'3, 0, lookahead_set_199⟩,
   ⟨.Prod'statement_dangerous'4, 0, lookahead_set_199⟩,
   ⟨.Prod'statement_dangerous'5, 0, lookahead_set_199⟩,
   ⟨.Prod'statement_dangerous'6, 0, lookahead_set_199⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_479`. -/
def items_of_state_479 : List (Item grammar) :=
  [⟨.Prod'labeled_statement_statement_dangerous_'2, 1, lookahead_set_194⟩]

/-- Coq `items_of_state_480`. -/
def items_of_state_480 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_148⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_148⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_149⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_149⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_149⟩,
   ⟨.Prod'asm_statement'0, 0, lookahead_set_194⟩,
   ⟨.Prod'assignment_expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'assignment_expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_150⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_150⟩,
   ⟨.Prod'compound_statement'0, 0, lookahead_set_194⟩,
   ⟨.Prod'compound_statement'1, 0, lookahead_set_194⟩,
   ⟨.Prod'conditional_expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'conditional_expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_151⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_151⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_151⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_152⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_152⟩,
   ⟨.Prod'expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'expression_statement'0, 0, lookahead_set_194⟩,
   ⟨.Prod'expression_statement'1, 0, lookahead_set_194⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_190⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_154⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_154⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'0, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'1, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'2, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'3, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'4, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'5, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'6, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'7, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'8, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'9, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'10, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'11, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'12, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'13, 0, lookahead_set_194⟩,
   ⟨.Prod'jump_statement'0, 0, lookahead_set_194⟩,
   ⟨.Prod'jump_statement'1, 0, lookahead_set_194⟩,
   ⟨.Prod'jump_statement'2, 0, lookahead_set_194⟩,
   ⟨.Prod'jump_statement'3, 0, lookahead_set_194⟩,
   ⟨.Prod'jump_statement'4, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'0, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'1, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'2, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'2, 2, lookahead_set_194⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_155⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_155⟩,
   ⟨.Prod'logical_OR_expression'0, 0, lookahead_set_156⟩,
   ⟨.Prod'logical_OR_expression'1, 0, lookahead_set_156⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_150⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_190⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_157⟩,
   ⟨.Prod'selection_statement_dangerous'0, 0, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_dangerous'1, 0, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_dangerous'2, 0, lookahead_set_194⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_158⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_158⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_158⟩,
   ⟨.Prod'statement_dangerous'0, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'1, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'2, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'3, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'4, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'5, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'6, 0, lookahead_set_194⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_481`. -/
def items_of_state_481 : List (Item grammar) :=
  [⟨.Prod'jump_statement'1, 1, lookahead_set_196⟩]

/-- Coq `items_of_state_482`. -/
def items_of_state_482 : List (Item grammar) :=
  [⟨.Prod'jump_statement'1, 2, lookahead_set_196⟩]

/-- Coq `items_of_state_483`. -/
def items_of_state_483 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_200⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_200⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_201⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_201⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_201⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_202⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_202⟩,
   ⟨.Prod'conditional_expression'0, 0, lookahead_set_178⟩,
   ⟨.Prod'conditional_expression'1, 0, lookahead_set_178⟩,
   ⟨.Prod'constant_expression'0, 0, lookahead_set_178⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_203⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_203⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_203⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_204⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_204⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_205⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_206⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_206⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'1, 1, lookahead_set_194⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_207⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_207⟩,
   ⟨.Prod'logical_OR_expression'0, 0, lookahead_set_208⟩,
   ⟨.Prod'logical_OR_expression'1, 0, lookahead_set_208⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_202⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_202⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_202⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_202⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_205⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_205⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_205⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_205⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_205⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_205⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_205⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_205⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_205⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_205⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_205⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_205⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_205⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_205⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_205⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_205⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_205⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_205⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_209⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_209⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_209⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_209⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_209⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_210⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_210⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_210⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_202⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_202⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_202⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_202⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_202⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_202⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_202⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_484`. -/
def items_of_state_484 : List (Item grammar) :=
  [⟨.Prod'labeled_statement_statement_dangerous_'1, 2, lookahead_set_194⟩]

/-- Coq `items_of_state_485`. -/
def items_of_state_485 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_148⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_148⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_149⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_149⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_149⟩,
   ⟨.Prod'asm_statement'0, 0, lookahead_set_194⟩,
   ⟨.Prod'assignment_expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'assignment_expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_150⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_150⟩,
   ⟨.Prod'compound_statement'0, 0, lookahead_set_194⟩,
   ⟨.Prod'compound_statement'1, 0, lookahead_set_194⟩,
   ⟨.Prod'conditional_expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'conditional_expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_151⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_151⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_151⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_152⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_152⟩,
   ⟨.Prod'expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'expression_statement'0, 0, lookahead_set_194⟩,
   ⟨.Prod'expression_statement'1, 0, lookahead_set_194⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_190⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_154⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_154⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'0, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'1, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'2, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'3, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'4, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'5, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'6, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'7, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'8, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'9, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'10, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'11, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'12, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'13, 0, lookahead_set_194⟩,
   ⟨.Prod'jump_statement'0, 0, lookahead_set_194⟩,
   ⟨.Prod'jump_statement'1, 0, lookahead_set_194⟩,
   ⟨.Prod'jump_statement'2, 0, lookahead_set_194⟩,
   ⟨.Prod'jump_statement'3, 0, lookahead_set_194⟩,
   ⟨.Prod'jump_statement'4, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'0, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'1, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'1, 3, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'2, 0, lookahead_set_194⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_155⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_155⟩,
   ⟨.Prod'logical_OR_expression'0, 0, lookahead_set_156⟩,
   ⟨.Prod'logical_OR_expression'1, 0, lookahead_set_156⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_150⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_190⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_157⟩,
   ⟨.Prod'selection_statement_dangerous'0, 0, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_dangerous'1, 0, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_dangerous'2, 0, lookahead_set_194⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_158⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_158⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_158⟩,
   ⟨.Prod'statement_dangerous'0, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'1, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'2, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'3, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'4, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'5, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'6, 0, lookahead_set_194⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_486`. -/
def items_of_state_486 : List (Item grammar) :=
  [⟨.Prod'jump_statement'2, 1, lookahead_set_196⟩]

/-- Coq `items_of_state_487`. -/
def items_of_state_487 : List (Item grammar) :=
  [⟨.Prod'jump_statement'2, 2, lookahead_set_196⟩]

/-- Coq `items_of_state_488`. -/
def items_of_state_488 : List (Item grammar) :=
  [⟨.Prod'asm_attributes'0, 0, lookahead_set_211⟩,
   ⟨.Prod'asm_attributes'1, 0, lookahead_set_211⟩,
   ⟨.Prod'asm_attributes'2, 0, lookahead_set_211⟩,
   ⟨.Prod'asm_statement'0, 1, lookahead_set_196⟩]

/-- Coq `items_of_state_489`. -/
def items_of_state_489 : List (Item grammar) :=
  [⟨.Prod'asm_attributes'0, 0, lookahead_set_211⟩,
   ⟨.Prod'asm_attributes'1, 0, lookahead_set_211⟩,
   ⟨.Prod'asm_attributes'2, 0, lookahead_set_211⟩,
   ⟨.Prod'asm_attributes'2, 1, lookahead_set_211⟩]

/-- Coq `items_of_state_490`. -/
def items_of_state_490 : List (Item grammar) :=
  [⟨.Prod'asm_attributes'0, 0, lookahead_set_211⟩,
   ⟨.Prod'asm_attributes'1, 0, lookahead_set_211⟩,
   ⟨.Prod'asm_attributes'1, 1, lookahead_set_211⟩,
   ⟨.Prod'asm_attributes'2, 0, lookahead_set_211⟩]

/-- Coq `items_of_state_491`. -/
def items_of_state_491 : List (Item grammar) :=
  [⟨.Prod'asm_attributes'1, 2, lookahead_set_211⟩]

/-- Coq `items_of_state_492`. -/
def items_of_state_492 : List (Item grammar) :=
  [⟨.Prod'asm_attributes'2, 2, lookahead_set_211⟩]

/-- Coq `items_of_state_493`. -/
def items_of_state_493 : List (Item grammar) :=
  [⟨.Prod'asm_statement'0, 2, lookahead_set_196⟩]

/-- Coq `items_of_state_494`. -/
def items_of_state_494 : List (Item grammar) :=
  [⟨.Prod'asm_statement'0, 3, lookahead_set_196⟩]

/-- Coq `items_of_state_495`. -/
def items_of_state_495 : List (Item grammar) :=
  [⟨.Prod'asm_arguments'0, 0, lookahead_set_40⟩,
   ⟨.Prod'asm_arguments'1, 0, lookahead_set_40⟩,
   ⟨.Prod'asm_arguments'2, 0, lookahead_set_40⟩,
   ⟨.Prod'asm_arguments'3, 0, lookahead_set_40⟩,
   ⟨.Prod'asm_statement'0, 4, lookahead_set_196⟩]

/-- Coq `items_of_state_496`. -/
def items_of_state_496 : List (Item grammar) :=
  [⟨.Prod'asm_arguments'1, 1, lookahead_set_40⟩,
   ⟨.Prod'asm_arguments'2, 1, lookahead_set_40⟩,
   ⟨.Prod'asm_arguments'3, 1, lookahead_set_40⟩,
   ⟨.Prod'asm_op_name'0, 0, lookahead_set_212⟩,
   ⟨.Prod'asm_op_name'1, 0, lookahead_set_212⟩,
   ⟨.Prod'asm_operand'0, 0, lookahead_set_142⟩,
   ⟨.Prod'asm_operands'0, 0, lookahead_set_213⟩,
   ⟨.Prod'asm_operands'1, 0, lookahead_set_213⟩,
   ⟨.Prod'asm_operands_ne'0, 0, lookahead_set_142⟩,
   ⟨.Prod'asm_operands_ne'1, 0, lookahead_set_142⟩]

/-- Coq `items_of_state_497`. -/
def items_of_state_497 : List (Item grammar) :=
  [⟨.Prod'asm_op_name'1, 1, lookahead_set_212⟩]

/-- Coq `items_of_state_498`. -/
def items_of_state_498 : List (Item grammar) :=
  [⟨.Prod'asm_op_name'1, 2, lookahead_set_212⟩]

/-- Coq `items_of_state_499`. -/
def items_of_state_499 : List (Item grammar) :=
  [⟨.Prod'asm_op_name'1, 3, lookahead_set_212⟩]

/-- Coq `items_of_state_500`. -/
def items_of_state_500 : List (Item grammar) :=
  [⟨.Prod'asm_operands'1, 1, lookahead_set_213⟩,
   ⟨.Prod'asm_operands_ne'0, 1, lookahead_set_142⟩]

/-- Coq `items_of_state_501`. -/
def items_of_state_501 : List (Item grammar) :=
  [⟨.Prod'asm_op_name'0, 0, lookahead_set_212⟩,
   ⟨.Prod'asm_op_name'1, 0, lookahead_set_212⟩,
   ⟨.Prod'asm_operand'0, 0, lookahead_set_142⟩,
   ⟨.Prod'asm_operands_ne'0, 2, lookahead_set_142⟩]

/-- Coq `items_of_state_502`. -/
def items_of_state_502 : List (Item grammar) :=
  [⟨.Prod'asm_operands_ne'0, 3, lookahead_set_142⟩]

/-- Coq `items_of_state_503`. -/
def items_of_state_503 : List (Item grammar) :=
  [⟨.Prod'asm_operand'0, 1, lookahead_set_142⟩]

/-- Coq `items_of_state_504`. -/
def items_of_state_504 : List (Item grammar) :=
  [⟨.Prod'asm_operand'0, 2, lookahead_set_142⟩]

/-- Coq `items_of_state_505`. -/
def items_of_state_505 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_26⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_26⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_27⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_27⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_27⟩,
   ⟨.Prod'asm_operand'0, 3, lookahead_set_142⟩,
   ⟨.Prod'assignment_expression'0, 0, lookahead_set_28⟩,
   ⟨.Prod'assignment_expression'1, 0, lookahead_set_28⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_30⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_30⟩,
   ⟨.Prod'conditional_expression'0, 0, lookahead_set_28⟩,
   ⟨.Prod'conditional_expression'1, 0, lookahead_set_28⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_31⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_31⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_31⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_32⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_32⟩,
   ⟨.Prod'expression'0, 0, lookahead_set_28⟩,
   ⟨.Prod'expression'1, 0, lookahead_set_28⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_33⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_34⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_34⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_35⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_35⟩,
   ⟨.Prod'logical_OR_expression'0, 0, lookahead_set_36⟩,
   ⟨.Prod'logical_OR_expression'1, 0, lookahead_set_36⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_30⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_30⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_30⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_30⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_33⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_37⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_38⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_38⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_38⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_506`. -/
def items_of_state_506 : List (Item grammar) :=
  [⟨.Prod'asm_operand'0, 4, lookahead_set_142⟩,
   ⟨.Prod'expression'1, 1, lookahead_set_28⟩]

/-- Coq `items_of_state_507`. -/
def items_of_state_507 : List (Item grammar) :=
  [⟨.Prod'asm_operand'0, 5, lookahead_set_142⟩]

/-- Coq `items_of_state_508`. -/
def items_of_state_508 : List (Item grammar) :=
  [⟨.Prod'asm_arguments'1, 2, lookahead_set_40⟩,
   ⟨.Prod'asm_arguments'2, 2, lookahead_set_40⟩,
   ⟨.Prod'asm_arguments'3, 2, lookahead_set_40⟩]

/-- Coq `items_of_state_509`. -/
def items_of_state_509 : List (Item grammar) :=
  [⟨.Prod'asm_arguments'2, 3, lookahead_set_40⟩,
   ⟨.Prod'asm_arguments'3, 3, lookahead_set_40⟩,
   ⟨.Prod'asm_op_name'0, 0, lookahead_set_212⟩,
   ⟨.Prod'asm_op_name'1, 0, lookahead_set_212⟩,
   ⟨.Prod'asm_operand'0, 0, lookahead_set_142⟩,
   ⟨.Prod'asm_operands'0, 0, lookahead_set_213⟩,
   ⟨.Prod'asm_operands'1, 0, lookahead_set_213⟩,
   ⟨.Prod'asm_operands_ne'0, 0, lookahead_set_142⟩,
   ⟨.Prod'asm_operands_ne'1, 0, lookahead_set_142⟩]

/-- Coq `items_of_state_510`. -/
def items_of_state_510 : List (Item grammar) :=
  [⟨.Prod'asm_arguments'2, 4, lookahead_set_40⟩,
   ⟨.Prod'asm_arguments'3, 4, lookahead_set_40⟩]

/-- Coq `items_of_state_511`. -/
def items_of_state_511 : List (Item grammar) :=
  [⟨.Prod'asm_arguments'3, 5, lookahead_set_40⟩,
   ⟨.Prod'asm_flags'0, 0, lookahead_set_40⟩,
   ⟨.Prod'asm_flags'1, 0, lookahead_set_40⟩]

/-- Coq `items_of_state_512`. -/
def items_of_state_512 : List (Item grammar) :=
  [⟨.Prod'asm_flags'0, 1, lookahead_set_40⟩,
   ⟨.Prod'asm_flags'1, 1, lookahead_set_40⟩]

/-- Coq `items_of_state_513`. -/
def items_of_state_513 : List (Item grammar) :=
  [⟨.Prod'asm_flags'0, 0, lookahead_set_40⟩,
   ⟨.Prod'asm_flags'1, 0, lookahead_set_40⟩,
   ⟨.Prod'asm_flags'1, 2, lookahead_set_40⟩]

/-- Coq `items_of_state_514`. -/
def items_of_state_514 : List (Item grammar) :=
  [⟨.Prod'asm_flags'1, 3, lookahead_set_40⟩]

/-- Coq `items_of_state_515`. -/
def items_of_state_515 : List (Item grammar) :=
  [⟨.Prod'asm_arguments'3, 6, lookahead_set_40⟩]

/-- Coq `items_of_state_516`. -/
def items_of_state_516 : List (Item grammar) :=
  [⟨.Prod'asm_operands_ne'1, 1, lookahead_set_142⟩]

/-- Coq `items_of_state_517`. -/
def items_of_state_517 : List (Item grammar) :=
  [⟨.Prod'asm_statement'0, 5, lookahead_set_196⟩]

/-- Coq `items_of_state_518`. -/
def items_of_state_518 : List (Item grammar) :=
  [⟨.Prod'asm_statement'0, 6, lookahead_set_196⟩]

/-- Coq `items_of_state_519`. -/
def items_of_state_519 : List (Item grammar) :=
  [⟨.Prod'asm_statement'0, 7, lookahead_set_196⟩]

/-- Coq `items_of_state_520`. -/
def items_of_state_520 : List (Item grammar) :=
  [⟨.Prod'labeled_statement_statement_dangerous_'1, 4, lookahead_set_194⟩]

/-- Coq `items_of_state_521`. -/
def items_of_state_521 : List (Item grammar) :=
  [⟨.Prod'statement_dangerous'3, 1, lookahead_set_194⟩]

/-- Coq `items_of_state_522`. -/
def items_of_state_522 : List (Item grammar) :=
  [⟨.Prod'statement_dangerous'0, 1, lookahead_set_194⟩]

/-- Coq `items_of_state_523`. -/
def items_of_state_523 : List (Item grammar) :=
  [⟨.Prod'statement_dangerous'5, 1, lookahead_set_194⟩]

/-- Coq `items_of_state_524`. -/
def items_of_state_524 : List (Item grammar) :=
  [⟨.Prod'statement_dangerous'4, 1, lookahead_set_194⟩]

/-- Coq `items_of_state_525`. -/
def items_of_state_525 : List (Item grammar) :=
  [⟨.Prod'statement_dangerous'2, 1, lookahead_set_194⟩]

/-- Coq `items_of_state_526`. -/
def items_of_state_526 : List (Item grammar) :=
  [⟨.Prod'expression'1, 1, lookahead_set_109⟩,
   ⟨.Prod'expression_statement'0, 1, lookahead_set_196⟩]

/-- Coq `items_of_state_527`. -/
def items_of_state_527 : List (Item grammar) :=
  [⟨.Prod'expression_statement'0, 2, lookahead_set_196⟩]

/-- Coq `items_of_state_528`. -/
def items_of_state_528 : List (Item grammar) :=
  [⟨.Prod'statement_dangerous'1, 1, lookahead_set_194⟩]

/-- Coq `items_of_state_529`. -/
def items_of_state_529 : List (Item grammar) :=
  [⟨.Prod'statement_dangerous'6, 1, lookahead_set_194⟩]

/-- Coq `items_of_state_530`. -/
def items_of_state_530 : List (Item grammar) :=
  [⟨.Prod'labeled_statement_statement_dangerous_'2, 3, lookahead_set_194⟩]

/-- Coq `items_of_state_531`. -/
def items_of_state_531 : List (Item grammar) :=
  [⟨.Prod'iteration_statement_statement_dangerous_'1, 2, lookahead_set_194⟩]

/-- Coq `items_of_state_532`. -/
def items_of_state_532 : List (Item grammar) :=
  [⟨.Prod'iteration_statement_statement_dangerous_'1, 3, lookahead_set_194⟩]

/-- Coq `items_of_state_533`. -/
def items_of_state_533 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_26⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_26⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_27⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_27⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_27⟩,
   ⟨.Prod'assignment_expression'0, 0, lookahead_set_28⟩,
   ⟨.Prod'assignment_expression'1, 0, lookahead_set_28⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_30⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_30⟩,
   ⟨.Prod'conditional_expression'0, 0, lookahead_set_28⟩,
   ⟨.Prod'conditional_expression'1, 0, lookahead_set_28⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_31⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_31⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_31⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_32⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_32⟩,
   ⟨.Prod'expression'0, 0, lookahead_set_28⟩,
   ⟨.Prod'expression'1, 0, lookahead_set_28⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_33⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_34⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_34⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'1, 4, lookahead_set_194⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_35⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_35⟩,
   ⟨.Prod'logical_OR_expression'0, 0, lookahead_set_36⟩,
   ⟨.Prod'logical_OR_expression'1, 0, lookahead_set_36⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_30⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_30⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_30⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_30⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_33⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_37⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_38⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_38⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_38⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_534`. -/
def items_of_state_534 : List (Item grammar) :=
  [⟨.Prod'expression'1, 1, lookahead_set_28⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'1, 5, lookahead_set_194⟩]

/-- Coq `items_of_state_535`. -/
def items_of_state_535 : List (Item grammar) :=
  [⟨.Prod'iteration_statement_statement_dangerous_'1, 6, lookahead_set_194⟩]

/-- Coq `items_of_state_536`. -/
def items_of_state_536 : List (Item grammar) :=
  [⟨.Prod'iteration_statement_statement_dangerous_'1, 7, lookahead_set_194⟩]

/-- Coq `items_of_state_537`. -/
def items_of_state_537 : List (Item grammar) :=
  [⟨.Prod'iteration_statement_statement_dangerous_'13, 6, lookahead_set_194⟩]

/-- Coq `items_of_state_538`. -/
def items_of_state_538 : List (Item grammar) :=
  [⟨.Prod'expression'1, 1, lookahead_set_28⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'7, 5, lookahead_set_194⟩]

/-- Coq `items_of_state_539`. -/
def items_of_state_539 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_148⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_148⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_149⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_149⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_149⟩,
   ⟨.Prod'asm_statement'0, 0, lookahead_set_194⟩,
   ⟨.Prod'assignment_expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'assignment_expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_150⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_150⟩,
   ⟨.Prod'compound_statement'0, 0, lookahead_set_194⟩,
   ⟨.Prod'compound_statement'1, 0, lookahead_set_194⟩,
   ⟨.Prod'conditional_expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'conditional_expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_151⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_151⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_151⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_152⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_152⟩,
   ⟨.Prod'expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'expression_statement'0, 0, lookahead_set_194⟩,
   ⟨.Prod'expression_statement'1, 0, lookahead_set_194⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_190⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_154⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_154⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'0, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'1, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'2, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'3, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'4, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'5, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'6, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'7, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'7, 6, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'8, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'9, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'10, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'11, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'12, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'13, 0, lookahead_set_194⟩,
   ⟨.Prod'jump_statement'0, 0, lookahead_set_194⟩,
   ⟨.Prod'jump_statement'1, 0, lookahead_set_194⟩,
   ⟨.Prod'jump_statement'2, 0, lookahead_set_194⟩,
   ⟨.Prod'jump_statement'3, 0, lookahead_set_194⟩,
   ⟨.Prod'jump_statement'4, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'0, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'1, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'2, 0, lookahead_set_194⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_155⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_155⟩,
   ⟨.Prod'logical_OR_expression'0, 0, lookahead_set_156⟩,
   ⟨.Prod'logical_OR_expression'1, 0, lookahead_set_156⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_150⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_190⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_157⟩,
   ⟨.Prod'selection_statement_dangerous'0, 0, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_dangerous'1, 0, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_dangerous'2, 0, lookahead_set_194⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_158⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_158⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_158⟩,
   ⟨.Prod'statement_dangerous'0, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'1, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'2, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'3, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'4, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'5, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'6, 0, lookahead_set_194⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_540`. -/
def items_of_state_540 : List (Item grammar) :=
  [⟨.Prod'iteration_statement_statement_dangerous_'7, 7, lookahead_set_194⟩]

/-- Coq `items_of_state_541`. -/
def items_of_state_541 : List (Item grammar) :=
  [⟨.Prod'expression'1, 1, lookahead_set_109⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'4, 4, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'10, 4, lookahead_set_194⟩]

/-- Coq `items_of_state_542`. -/
def items_of_state_542 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_26⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_26⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_27⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_27⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_27⟩,
   ⟨.Prod'assignment_expression'0, 0, lookahead_set_28⟩,
   ⟨.Prod'assignment_expression'1, 0, lookahead_set_28⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_30⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_30⟩,
   ⟨.Prod'conditional_expression'0, 0, lookahead_set_28⟩,
   ⟨.Prod'conditional_expression'1, 0, lookahead_set_28⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_31⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_31⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_31⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_32⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_32⟩,
   ⟨.Prod'expression'0, 0, lookahead_set_28⟩,
   ⟨.Prod'expression'1, 0, lookahead_set_28⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_33⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_34⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_34⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'4, 5, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'10, 5, lookahead_set_194⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_35⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_35⟩,
   ⟨.Prod'logical_OR_expression'0, 0, lookahead_set_36⟩,
   ⟨.Prod'logical_OR_expression'1, 0, lookahead_set_36⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_30⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_30⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_30⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_30⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_33⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_37⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_38⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_38⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_38⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_543`. -/
def items_of_state_543 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_148⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_148⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_149⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_149⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_149⟩,
   ⟨.Prod'asm_statement'0, 0, lookahead_set_194⟩,
   ⟨.Prod'assignment_expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'assignment_expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_150⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_150⟩,
   ⟨.Prod'compound_statement'0, 0, lookahead_set_194⟩,
   ⟨.Prod'compound_statement'1, 0, lookahead_set_194⟩,
   ⟨.Prod'conditional_expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'conditional_expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_151⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_151⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_151⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_152⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_152⟩,
   ⟨.Prod'expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'expression_statement'0, 0, lookahead_set_194⟩,
   ⟨.Prod'expression_statement'1, 0, lookahead_set_194⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_190⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_154⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_154⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'0, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'1, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'2, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'3, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'4, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'5, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'6, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'7, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'8, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'9, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'10, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'10, 6, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'11, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'12, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'13, 0, lookahead_set_194⟩,
   ⟨.Prod'jump_statement'0, 0, lookahead_set_194⟩,
   ⟨.Prod'jump_statement'1, 0, lookahead_set_194⟩,
   ⟨.Prod'jump_statement'2, 0, lookahead_set_194⟩,
   ⟨.Prod'jump_statement'3, 0, lookahead_set_194⟩,
   ⟨.Prod'jump_statement'4, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'0, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'1, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'2, 0, lookahead_set_194⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_155⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_155⟩,
   ⟨.Prod'logical_OR_expression'0, 0, lookahead_set_156⟩,
   ⟨.Prod'logical_OR_expression'1, 0, lookahead_set_156⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_150⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_190⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_157⟩,
   ⟨.Prod'selection_statement_dangerous'0, 0, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_dangerous'1, 0, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_dangerous'2, 0, lookahead_set_194⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_158⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_158⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_158⟩,
   ⟨.Prod'statement_dangerous'0, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'1, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'2, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'3, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'4, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'5, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'6, 0, lookahead_set_194⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_544`. -/
def items_of_state_544 : List (Item grammar) :=
  [⟨.Prod'iteration_statement_statement_dangerous_'10, 7, lookahead_set_194⟩]

/-- Coq `items_of_state_545`. -/
def items_of_state_545 : List (Item grammar) :=
  [⟨.Prod'expression'1, 1, lookahead_set_28⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'4, 6, lookahead_set_194⟩]

/-- Coq `items_of_state_546`. -/
def items_of_state_546 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_148⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_148⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_149⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_149⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_149⟩,
   ⟨.Prod'asm_statement'0, 0, lookahead_set_194⟩,
   ⟨.Prod'assignment_expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'assignment_expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_150⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_150⟩,
   ⟨.Prod'compound_statement'0, 0, lookahead_set_194⟩,
   ⟨.Prod'compound_statement'1, 0, lookahead_set_194⟩,
   ⟨.Prod'conditional_expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'conditional_expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_151⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_151⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_151⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_152⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_152⟩,
   ⟨.Prod'expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'expression_statement'0, 0, lookahead_set_194⟩,
   ⟨.Prod'expression_statement'1, 0, lookahead_set_194⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_190⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_154⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_154⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'0, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'1, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'2, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'3, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'4, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'4, 7, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'5, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'6, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'7, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'8, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'9, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'10, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'11, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'12, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'13, 0, lookahead_set_194⟩,
   ⟨.Prod'jump_statement'0, 0, lookahead_set_194⟩,
   ⟨.Prod'jump_statement'1, 0, lookahead_set_194⟩,
   ⟨.Prod'jump_statement'2, 0, lookahead_set_194⟩,
   ⟨.Prod'jump_statement'3, 0, lookahead_set_194⟩,
   ⟨.Prod'jump_statement'4, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'0, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'1, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'2, 0, lookahead_set_194⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_155⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_155⟩,
   ⟨.Prod'logical_OR_expression'0, 0, lookahead_set_156⟩,
   ⟨.Prod'logical_OR_expression'1, 0, lookahead_set_156⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_150⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_190⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_157⟩,
   ⟨.Prod'selection_statement_dangerous'0, 0, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_dangerous'1, 0, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_dangerous'2, 0, lookahead_set_194⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_158⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_158⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_158⟩,
   ⟨.Prod'statement_dangerous'0, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'1, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'2, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'3, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'4, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'5, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'6, 0, lookahead_set_194⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_547`. -/
def items_of_state_547 : List (Item grammar) :=
  [⟨.Prod'iteration_statement_statement_dangerous_'4, 8, lookahead_set_194⟩]

/-- Coq `items_of_state_548`. -/
def items_of_state_548 : List (Item grammar) :=
  [⟨.Prod'expression'1, 1, lookahead_set_109⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'2, 3, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'5, 3, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'8, 3, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'11, 3, lookahead_set_194⟩]

/-- Coq `items_of_state_549`. -/
def items_of_state_549 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_148⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_148⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_149⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_149⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_149⟩,
   ⟨.Prod'assignment_expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'assignment_expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_150⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_150⟩,
   ⟨.Prod'conditional_expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'conditional_expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_151⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_151⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_151⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_152⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_152⟩,
   ⟨.Prod'expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_190⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_154⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_154⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'2, 4, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'5, 4, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'8, 4, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'11, 4, lookahead_set_194⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_155⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_155⟩,
   ⟨.Prod'logical_OR_expression'0, 0, lookahead_set_156⟩,
   ⟨.Prod'logical_OR_expression'1, 0, lookahead_set_156⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_150⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_190⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_157⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_158⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_158⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_158⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_550`. -/
def items_of_state_550 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_26⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_26⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_27⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_27⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_27⟩,
   ⟨.Prod'assignment_expression'0, 0, lookahead_set_28⟩,
   ⟨.Prod'assignment_expression'1, 0, lookahead_set_28⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_30⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_30⟩,
   ⟨.Prod'conditional_expression'0, 0, lookahead_set_28⟩,
   ⟨.Prod'conditional_expression'1, 0, lookahead_set_28⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_31⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_31⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_31⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_32⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_32⟩,
   ⟨.Prod'expression'0, 0, lookahead_set_28⟩,
   ⟨.Prod'expression'1, 0, lookahead_set_28⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_33⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_34⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_34⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'5, 5, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'11, 5, lookahead_set_194⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_35⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_35⟩,
   ⟨.Prod'logical_OR_expression'0, 0, lookahead_set_36⟩,
   ⟨.Prod'logical_OR_expression'1, 0, lookahead_set_36⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_30⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_30⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_30⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_30⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_33⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_37⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_38⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_38⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_38⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_551`. -/
def items_of_state_551 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_148⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_148⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_149⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_149⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_149⟩,
   ⟨.Prod'asm_statement'0, 0, lookahead_set_194⟩,
   ⟨.Prod'assignment_expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'assignment_expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_150⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_150⟩,
   ⟨.Prod'compound_statement'0, 0, lookahead_set_194⟩,
   ⟨.Prod'compound_statement'1, 0, lookahead_set_194⟩,
   ⟨.Prod'conditional_expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'conditional_expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_151⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_151⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_151⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_152⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_152⟩,
   ⟨.Prod'expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'expression_statement'0, 0, lookahead_set_194⟩,
   ⟨.Prod'expression_statement'1, 0, lookahead_set_194⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_190⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_154⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_154⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'0, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'1, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'2, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'3, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'4, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'5, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'6, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'7, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'8, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'9, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'10, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'11, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'11, 6, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'12, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'13, 0, lookahead_set_194⟩,
   ⟨.Prod'jump_statement'0, 0, lookahead_set_194⟩,
   ⟨.Prod'jump_statement'1, 0, lookahead_set_194⟩,
   ⟨.Prod'jump_statement'2, 0, lookahead_set_194⟩,
   ⟨.Prod'jump_statement'3, 0, lookahead_set_194⟩,
   ⟨.Prod'jump_statement'4, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'0, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'1, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'2, 0, lookahead_set_194⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_155⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_155⟩,
   ⟨.Prod'logical_OR_expression'0, 0, lookahead_set_156⟩,
   ⟨.Prod'logical_OR_expression'1, 0, lookahead_set_156⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_150⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_190⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_157⟩,
   ⟨.Prod'selection_statement_dangerous'0, 0, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_dangerous'1, 0, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_dangerous'2, 0, lookahead_set_194⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_158⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_158⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_158⟩,
   ⟨.Prod'statement_dangerous'0, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'1, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'2, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'3, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'4, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'5, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'6, 0, lookahead_set_194⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_552`. -/
def items_of_state_552 : List (Item grammar) :=
  [⟨.Prod'iteration_statement_statement_dangerous_'11, 7, lookahead_set_194⟩]

/-- Coq `items_of_state_553`. -/
def items_of_state_553 : List (Item grammar) :=
  [⟨.Prod'expression'1, 1, lookahead_set_28⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'5, 6, lookahead_set_194⟩]

/-- Coq `items_of_state_554`. -/
def items_of_state_554 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_148⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_148⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_149⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_149⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_149⟩,
   ⟨.Prod'asm_statement'0, 0, lookahead_set_194⟩,
   ⟨.Prod'assignment_expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'assignment_expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_150⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_150⟩,
   ⟨.Prod'compound_statement'0, 0, lookahead_set_194⟩,
   ⟨.Prod'compound_statement'1, 0, lookahead_set_194⟩,
   ⟨.Prod'conditional_expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'conditional_expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_151⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_151⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_151⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_152⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_152⟩,
   ⟨.Prod'expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'expression_statement'0, 0, lookahead_set_194⟩,
   ⟨.Prod'expression_statement'1, 0, lookahead_set_194⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_190⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_154⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_154⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'0, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'1, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'2, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'3, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'4, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'5, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'5, 7, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'6, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'7, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'8, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'9, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'10, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'11, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'12, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'13, 0, lookahead_set_194⟩,
   ⟨.Prod'jump_statement'0, 0, lookahead_set_194⟩,
   ⟨.Prod'jump_statement'1, 0, lookahead_set_194⟩,
   ⟨.Prod'jump_statement'2, 0, lookahead_set_194⟩,
   ⟨.Prod'jump_statement'3, 0, lookahead_set_194⟩,
   ⟨.Prod'jump_statement'4, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'0, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'1, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'2, 0, lookahead_set_194⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_155⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_155⟩,
   ⟨.Prod'logical_OR_expression'0, 0, lookahead_set_156⟩,
   ⟨.Prod'logical_OR_expression'1, 0, lookahead_set_156⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_150⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_190⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_157⟩,
   ⟨.Prod'selection_statement_dangerous'0, 0, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_dangerous'1, 0, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_dangerous'2, 0, lookahead_set_194⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_158⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_158⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_158⟩,
   ⟨.Prod'statement_dangerous'0, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'1, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'2, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'3, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'4, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'5, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'6, 0, lookahead_set_194⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_555`. -/
def items_of_state_555 : List (Item grammar) :=
  [⟨.Prod'iteration_statement_statement_dangerous_'5, 8, lookahead_set_194⟩]

/-- Coq `items_of_state_556`. -/
def items_of_state_556 : List (Item grammar) :=
  [⟨.Prod'expression'1, 1, lookahead_set_109⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'2, 5, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'8, 5, lookahead_set_194⟩]

/-- Coq `items_of_state_557`. -/
def items_of_state_557 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_26⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_26⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_27⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_27⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_27⟩,
   ⟨.Prod'assignment_expression'0, 0, lookahead_set_28⟩,
   ⟨.Prod'assignment_expression'1, 0, lookahead_set_28⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_30⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_30⟩,
   ⟨.Prod'conditional_expression'0, 0, lookahead_set_28⟩,
   ⟨.Prod'conditional_expression'1, 0, lookahead_set_28⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_31⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_31⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_31⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_32⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_32⟩,
   ⟨.Prod'expression'0, 0, lookahead_set_28⟩,
   ⟨.Prod'expression'1, 0, lookahead_set_28⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_33⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_34⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_34⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'2, 6, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'8, 6, lookahead_set_194⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_35⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_35⟩,
   ⟨.Prod'logical_OR_expression'0, 0, lookahead_set_36⟩,
   ⟨.Prod'logical_OR_expression'1, 0, lookahead_set_36⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_30⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_30⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_30⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_30⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_33⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_37⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_38⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_38⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_38⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_558`. -/
def items_of_state_558 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_148⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_148⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_149⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_149⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_149⟩,
   ⟨.Prod'asm_statement'0, 0, lookahead_set_194⟩,
   ⟨.Prod'assignment_expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'assignment_expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_150⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_150⟩,
   ⟨.Prod'compound_statement'0, 0, lookahead_set_194⟩,
   ⟨.Prod'compound_statement'1, 0, lookahead_set_194⟩,
   ⟨.Prod'conditional_expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'conditional_expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_151⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_151⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_151⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_152⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_152⟩,
   ⟨.Prod'expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'expression_statement'0, 0, lookahead_set_194⟩,
   ⟨.Prod'expression_statement'1, 0, lookahead_set_194⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_190⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_154⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_154⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'0, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'1, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'2, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'3, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'4, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'5, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'6, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'7, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'8, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'8, 7, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'9, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'10, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'11, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'12, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'13, 0, lookahead_set_194⟩,
   ⟨.Prod'jump_statement'0, 0, lookahead_set_194⟩,
   ⟨.Prod'jump_statement'1, 0, lookahead_set_194⟩,
   ⟨.Prod'jump_statement'2, 0, lookahead_set_194⟩,
   ⟨.Prod'jump_statement'3, 0, lookahead_set_194⟩,
   ⟨.Prod'jump_statement'4, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'0, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'1, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'2, 0, lookahead_set_194⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_155⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_155⟩,
   ⟨.Prod'logical_OR_expression'0, 0, lookahead_set_156⟩,
   ⟨.Prod'logical_OR_expression'1, 0, lookahead_set_156⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_150⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_190⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_157⟩,
   ⟨.Prod'selection_statement_dangerous'0, 0, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_dangerous'1, 0, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_dangerous'2, 0, lookahead_set_194⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_158⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_158⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_158⟩,
   ⟨.Prod'statement_dangerous'0, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'1, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'2, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'3, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'4, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'5, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'6, 0, lookahead_set_194⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_559`. -/
def items_of_state_559 : List (Item grammar) :=
  [⟨.Prod'iteration_statement_statement_dangerous_'8, 8, lookahead_set_194⟩]

/-- Coq `items_of_state_560`. -/
def items_of_state_560 : List (Item grammar) :=
  [⟨.Prod'expression'1, 1, lookahead_set_28⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'2, 7, lookahead_set_194⟩]

/-- Coq `items_of_state_561`. -/
def items_of_state_561 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_148⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_148⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_149⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_149⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_149⟩,
   ⟨.Prod'asm_statement'0, 0, lookahead_set_194⟩,
   ⟨.Prod'assignment_expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'assignment_expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_150⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_150⟩,
   ⟨.Prod'compound_statement'0, 0, lookahead_set_194⟩,
   ⟨.Prod'compound_statement'1, 0, lookahead_set_194⟩,
   ⟨.Prod'conditional_expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'conditional_expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_151⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_151⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_151⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_152⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_152⟩,
   ⟨.Prod'expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'expression_statement'0, 0, lookahead_set_194⟩,
   ⟨.Prod'expression_statement'1, 0, lookahead_set_194⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_190⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_154⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_154⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'0, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'1, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'2, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'2, 8, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'3, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'4, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'5, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'6, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'7, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'8, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'9, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'10, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'11, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'12, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'13, 0, lookahead_set_194⟩,
   ⟨.Prod'jump_statement'0, 0, lookahead_set_194⟩,
   ⟨.Prod'jump_statement'1, 0, lookahead_set_194⟩,
   ⟨.Prod'jump_statement'2, 0, lookahead_set_194⟩,
   ⟨.Prod'jump_statement'3, 0, lookahead_set_194⟩,
   ⟨.Prod'jump_statement'4, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'0, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'1, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'2, 0, lookahead_set_194⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_155⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_155⟩,
   ⟨.Prod'logical_OR_expression'0, 0, lookahead_set_156⟩,
   ⟨.Prod'logical_OR_expression'1, 0, lookahead_set_156⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_150⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_190⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_157⟩,
   ⟨.Prod'selection_statement_dangerous'0, 0, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_dangerous'1, 0, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_dangerous'2, 0, lookahead_set_194⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_158⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_158⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_158⟩,
   ⟨.Prod'statement_dangerous'0, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'1, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'2, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'3, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'4, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'5, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'6, 0, lookahead_set_194⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_562`. -/
def items_of_state_562 : List (Item grammar) :=
  [⟨.Prod'iteration_statement_statement_dangerous_'2, 9, lookahead_set_194⟩]

/-- Coq `items_of_state_563`. -/
def items_of_state_563 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_148⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_148⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_149⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_149⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_149⟩,
   ⟨.Prod'assignment_expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'assignment_expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_150⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_150⟩,
   ⟨.Prod'conditional_expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'conditional_expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_151⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_151⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_151⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_152⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_152⟩,
   ⟨.Prod'expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_190⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_154⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_154⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'3, 3, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'6, 3, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'9, 3, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'12, 3, lookahead_set_194⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_155⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_155⟩,
   ⟨.Prod'logical_OR_expression'0, 0, lookahead_set_156⟩,
   ⟨.Prod'logical_OR_expression'1, 0, lookahead_set_156⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_150⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_190⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_157⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_158⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_158⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_158⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_564`. -/
def items_of_state_564 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_26⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_26⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_27⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_27⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_27⟩,
   ⟨.Prod'assignment_expression'0, 0, lookahead_set_28⟩,
   ⟨.Prod'assignment_expression'1, 0, lookahead_set_28⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_30⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_30⟩,
   ⟨.Prod'conditional_expression'0, 0, lookahead_set_28⟩,
   ⟨.Prod'conditional_expression'1, 0, lookahead_set_28⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_31⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_31⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_31⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_32⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_32⟩,
   ⟨.Prod'expression'0, 0, lookahead_set_28⟩,
   ⟨.Prod'expression'1, 0, lookahead_set_28⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_33⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_34⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_34⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'6, 4, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'12, 4, lookahead_set_194⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_35⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_35⟩,
   ⟨.Prod'logical_OR_expression'0, 0, lookahead_set_36⟩,
   ⟨.Prod'logical_OR_expression'1, 0, lookahead_set_36⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_30⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_30⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_30⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_30⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_33⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_37⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_38⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_38⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_38⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_565`. -/
def items_of_state_565 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_148⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_148⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_149⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_149⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_149⟩,
   ⟨.Prod'asm_statement'0, 0, lookahead_set_194⟩,
   ⟨.Prod'assignment_expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'assignment_expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_150⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_150⟩,
   ⟨.Prod'compound_statement'0, 0, lookahead_set_194⟩,
   ⟨.Prod'compound_statement'1, 0, lookahead_set_194⟩,
   ⟨.Prod'conditional_expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'conditional_expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_151⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_151⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_151⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_152⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_152⟩,
   ⟨.Prod'expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'expression_statement'0, 0, lookahead_set_194⟩,
   ⟨.Prod'expression_statement'1, 0, lookahead_set_194⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_190⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_154⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_154⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'0, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'1, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'2, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'3, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'4, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'5, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'6, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'7, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'8, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'9, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'10, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'11, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'12, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'12, 5, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'13, 0, lookahead_set_194⟩,
   ⟨.Prod'jump_statement'0, 0, lookahead_set_194⟩,
   ⟨.Prod'jump_statement'1, 0, lookahead_set_194⟩,
   ⟨.Prod'jump_statement'2, 0, lookahead_set_194⟩,
   ⟨.Prod'jump_statement'3, 0, lookahead_set_194⟩,
   ⟨.Prod'jump_statement'4, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'0, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'1, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'2, 0, lookahead_set_194⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_155⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_155⟩,
   ⟨.Prod'logical_OR_expression'0, 0, lookahead_set_156⟩,
   ⟨.Prod'logical_OR_expression'1, 0, lookahead_set_156⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_150⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_190⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_157⟩,
   ⟨.Prod'selection_statement_dangerous'0, 0, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_dangerous'1, 0, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_dangerous'2, 0, lookahead_set_194⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_158⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_158⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_158⟩,
   ⟨.Prod'statement_dangerous'0, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'1, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'2, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'3, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'4, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'5, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'6, 0, lookahead_set_194⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_566`. -/
def items_of_state_566 : List (Item grammar) :=
  [⟨.Prod'iteration_statement_statement_dangerous_'12, 6, lookahead_set_194⟩]

/-- Coq `items_of_state_567`. -/
def items_of_state_567 : List (Item grammar) :=
  [⟨.Prod'expression'1, 1, lookahead_set_28⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'6, 5, lookahead_set_194⟩]

/-- Coq `items_of_state_568`. -/
def items_of_state_568 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_148⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_148⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_149⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_149⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_149⟩,
   ⟨.Prod'asm_statement'0, 0, lookahead_set_194⟩,
   ⟨.Prod'assignment_expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'assignment_expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_150⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_150⟩,
   ⟨.Prod'compound_statement'0, 0, lookahead_set_194⟩,
   ⟨.Prod'compound_statement'1, 0, lookahead_set_194⟩,
   ⟨.Prod'conditional_expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'conditional_expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_151⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_151⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_151⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_152⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_152⟩,
   ⟨.Prod'expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'expression_statement'0, 0, lookahead_set_194⟩,
   ⟨.Prod'expression_statement'1, 0, lookahead_set_194⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_190⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_154⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_154⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'0, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'1, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'2, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'3, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'4, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'5, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'6, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'6, 6, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'7, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'8, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'9, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'10, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'11, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'12, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'13, 0, lookahead_set_194⟩,
   ⟨.Prod'jump_statement'0, 0, lookahead_set_194⟩,
   ⟨.Prod'jump_statement'1, 0, lookahead_set_194⟩,
   ⟨.Prod'jump_statement'2, 0, lookahead_set_194⟩,
   ⟨.Prod'jump_statement'3, 0, lookahead_set_194⟩,
   ⟨.Prod'jump_statement'4, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'0, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'1, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'2, 0, lookahead_set_194⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_155⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_155⟩,
   ⟨.Prod'logical_OR_expression'0, 0, lookahead_set_156⟩,
   ⟨.Prod'logical_OR_expression'1, 0, lookahead_set_156⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_150⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_190⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_157⟩,
   ⟨.Prod'selection_statement_dangerous'0, 0, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_dangerous'1, 0, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_dangerous'2, 0, lookahead_set_194⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_158⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_158⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_158⟩,
   ⟨.Prod'statement_dangerous'0, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'1, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'2, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'3, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'4, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'5, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'6, 0, lookahead_set_194⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_569`. -/
def items_of_state_569 : List (Item grammar) :=
  [⟨.Prod'iteration_statement_statement_dangerous_'6, 7, lookahead_set_194⟩]

/-- Coq `items_of_state_570`. -/
def items_of_state_570 : List (Item grammar) :=
  [⟨.Prod'expression'1, 1, lookahead_set_109⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'3, 4, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'9, 4, lookahead_set_194⟩]

/-- Coq `items_of_state_571`. -/
def items_of_state_571 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_26⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_26⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_27⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_27⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_27⟩,
   ⟨.Prod'assignment_expression'0, 0, lookahead_set_28⟩,
   ⟨.Prod'assignment_expression'1, 0, lookahead_set_28⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_30⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_30⟩,
   ⟨.Prod'conditional_expression'0, 0, lookahead_set_28⟩,
   ⟨.Prod'conditional_expression'1, 0, lookahead_set_28⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_31⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_31⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_31⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_32⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_32⟩,
   ⟨.Prod'expression'0, 0, lookahead_set_28⟩,
   ⟨.Prod'expression'1, 0, lookahead_set_28⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_33⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_34⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_34⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'3, 5, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'9, 5, lookahead_set_194⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_35⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_35⟩,
   ⟨.Prod'logical_OR_expression'0, 0, lookahead_set_36⟩,
   ⟨.Prod'logical_OR_expression'1, 0, lookahead_set_36⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_30⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_30⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_30⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_30⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_33⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_37⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_38⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_38⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_38⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_572`. -/
def items_of_state_572 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_148⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_148⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_149⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_149⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_149⟩,
   ⟨.Prod'asm_statement'0, 0, lookahead_set_194⟩,
   ⟨.Prod'assignment_expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'assignment_expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_150⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_150⟩,
   ⟨.Prod'compound_statement'0, 0, lookahead_set_194⟩,
   ⟨.Prod'compound_statement'1, 0, lookahead_set_194⟩,
   ⟨.Prod'conditional_expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'conditional_expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_151⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_151⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_151⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_152⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_152⟩,
   ⟨.Prod'expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'expression_statement'0, 0, lookahead_set_194⟩,
   ⟨.Prod'expression_statement'1, 0, lookahead_set_194⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_190⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_154⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_154⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'0, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'1, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'2, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'3, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'4, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'5, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'6, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'7, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'8, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'9, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'9, 6, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'10, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'11, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'12, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'13, 0, lookahead_set_194⟩,
   ⟨.Prod'jump_statement'0, 0, lookahead_set_194⟩,
   ⟨.Prod'jump_statement'1, 0, lookahead_set_194⟩,
   ⟨.Prod'jump_statement'2, 0, lookahead_set_194⟩,
   ⟨.Prod'jump_statement'3, 0, lookahead_set_194⟩,
   ⟨.Prod'jump_statement'4, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'0, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'1, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'2, 0, lookahead_set_194⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_155⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_155⟩,
   ⟨.Prod'logical_OR_expression'0, 0, lookahead_set_156⟩,
   ⟨.Prod'logical_OR_expression'1, 0, lookahead_set_156⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_150⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_190⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_157⟩,
   ⟨.Prod'selection_statement_dangerous'0, 0, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_dangerous'1, 0, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_dangerous'2, 0, lookahead_set_194⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_158⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_158⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_158⟩,
   ⟨.Prod'statement_dangerous'0, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'1, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'2, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'3, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'4, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'5, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'6, 0, lookahead_set_194⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_573`. -/
def items_of_state_573 : List (Item grammar) :=
  [⟨.Prod'iteration_statement_statement_dangerous_'9, 7, lookahead_set_194⟩]

/-- Coq `items_of_state_574`. -/
def items_of_state_574 : List (Item grammar) :=
  [⟨.Prod'expression'1, 1, lookahead_set_28⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'3, 6, lookahead_set_194⟩]

/-- Coq `items_of_state_575`. -/
def items_of_state_575 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_148⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_148⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_149⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_149⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_149⟩,
   ⟨.Prod'asm_statement'0, 0, lookahead_set_194⟩,
   ⟨.Prod'assignment_expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'assignment_expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_150⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_150⟩,
   ⟨.Prod'compound_statement'0, 0, lookahead_set_194⟩,
   ⟨.Prod'compound_statement'1, 0, lookahead_set_194⟩,
   ⟨.Prod'conditional_expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'conditional_expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_151⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_151⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_151⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_152⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_152⟩,
   ⟨.Prod'expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'expression_statement'0, 0, lookahead_set_194⟩,
   ⟨.Prod'expression_statement'1, 0, lookahead_set_194⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_190⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_154⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_154⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'0, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'1, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'2, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'3, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'3, 7, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'4, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'5, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'6, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'7, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'8, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'9, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'10, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'11, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'12, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'13, 0, lookahead_set_194⟩,
   ⟨.Prod'jump_statement'0, 0, lookahead_set_194⟩,
   ⟨.Prod'jump_statement'1, 0, lookahead_set_194⟩,
   ⟨.Prod'jump_statement'2, 0, lookahead_set_194⟩,
   ⟨.Prod'jump_statement'3, 0, lookahead_set_194⟩,
   ⟨.Prod'jump_statement'4, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'0, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'1, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'2, 0, lookahead_set_194⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_155⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_155⟩,
   ⟨.Prod'logical_OR_expression'0, 0, lookahead_set_156⟩,
   ⟨.Prod'logical_OR_expression'1, 0, lookahead_set_156⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_150⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_190⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_157⟩,
   ⟨.Prod'selection_statement_dangerous'0, 0, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_dangerous'1, 0, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_dangerous'2, 0, lookahead_set_194⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_158⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_158⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_158⟩,
   ⟨.Prod'statement_dangerous'0, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'1, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'2, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'3, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'4, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'5, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'6, 0, lookahead_set_194⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_576`. -/
def items_of_state_576 : List (Item grammar) :=
  [⟨.Prod'iteration_statement_statement_dangerous_'3, 8, lookahead_set_194⟩]

/-- Coq `items_of_state_577`. -/
def items_of_state_577 : List (Item grammar) :=
  [⟨.Prod'iteration_statement_statement_dangerous_'1, 2, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_safe_'1, 2, lookahead_set_197⟩]

/-- Coq `items_of_state_578`. -/
def items_of_state_578 : List (Item grammar) :=
  [⟨.Prod'iteration_statement_statement_dangerous_'1, 3, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_safe_'1, 3, lookahead_set_197⟩]

/-- Coq `items_of_state_579`. -/
def items_of_state_579 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_26⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_26⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_27⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_27⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_27⟩,
   ⟨.Prod'assignment_expression'0, 0, lookahead_set_28⟩,
   ⟨.Prod'assignment_expression'1, 0, lookahead_set_28⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_30⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_30⟩,
   ⟨.Prod'conditional_expression'0, 0, lookahead_set_28⟩,
   ⟨.Prod'conditional_expression'1, 0, lookahead_set_28⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_31⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_31⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_31⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_32⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_32⟩,
   ⟨.Prod'expression'0, 0, lookahead_set_28⟩,
   ⟨.Prod'expression'1, 0, lookahead_set_28⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_33⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_34⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_34⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'1, 4, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_safe_'1, 4, lookahead_set_197⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_35⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_35⟩,
   ⟨.Prod'logical_OR_expression'0, 0, lookahead_set_36⟩,
   ⟨.Prod'logical_OR_expression'1, 0, lookahead_set_36⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_30⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_30⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_30⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_30⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_33⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_37⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_38⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_38⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_38⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_580`. -/
def items_of_state_580 : List (Item grammar) :=
  [⟨.Prod'expression'1, 1, lookahead_set_28⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'1, 5, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_safe_'1, 5, lookahead_set_197⟩]

/-- Coq `items_of_state_581`. -/
def items_of_state_581 : List (Item grammar) :=
  [⟨.Prod'iteration_statement_statement_dangerous_'1, 6, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_safe_'1, 6, lookahead_set_197⟩]

/-- Coq `items_of_state_582`. -/
def items_of_state_582 : List (Item grammar) :=
  [⟨.Prod'iteration_statement_statement_dangerous_'1, 7, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_safe_'1, 7, lookahead_set_197⟩]

/-- Coq `items_of_state_583`. -/
def items_of_state_583 : List (Item grammar) :=
  [⟨.Prod'labeled_statement_statement_dangerous_'2, 1, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_safe_'2, 1, lookahead_set_197⟩]

/-- Coq `items_of_state_584`. -/
def items_of_state_584 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_148⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_148⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_149⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_149⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_149⟩,
   ⟨.Prod'asm_statement'0, 0, lookahead_set_196⟩,
   ⟨.Prod'assignment_expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'assignment_expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_150⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_150⟩,
   ⟨.Prod'compound_statement'0, 0, lookahead_set_196⟩,
   ⟨.Prod'compound_statement'1, 0, lookahead_set_196⟩,
   ⟨.Prod'conditional_expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'conditional_expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_151⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_151⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_151⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_152⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_152⟩,
   ⟨.Prod'expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'expression_statement'0, 0, lookahead_set_196⟩,
   ⟨.Prod'expression_statement'1, 0, lookahead_set_196⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_190⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_154⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_154⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'0, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'1, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'2, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'3, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'4, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'5, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'6, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'7, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'8, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'9, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'10, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'11, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'12, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'13, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_safe_'0, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'1, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'2, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'3, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'4, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'5, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'6, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'7, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'8, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'9, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'10, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'11, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'12, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'13, 0, lookahead_set_197⟩,
   ⟨.Prod'jump_statement'0, 0, lookahead_set_196⟩,
   ⟨.Prod'jump_statement'1, 0, lookahead_set_196⟩,
   ⟨.Prod'jump_statement'2, 0, lookahead_set_196⟩,
   ⟨.Prod'jump_statement'3, 0, lookahead_set_196⟩,
   ⟨.Prod'jump_statement'4, 0, lookahead_set_196⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'0, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'1, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'2, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'2, 2, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_safe_'0, 0, lookahead_set_197⟩,
   ⟨.Prod'labeled_statement_statement_safe_'1, 0, lookahead_set_197⟩,
   ⟨.Prod'labeled_statement_statement_safe_'2, 0, lookahead_set_197⟩,
   ⟨.Prod'labeled_statement_statement_safe_'2, 2, lookahead_set_197⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_155⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_155⟩,
   ⟨.Prod'logical_OR_expression'0, 0, lookahead_set_156⟩,
   ⟨.Prod'logical_OR_expression'1, 0, lookahead_set_156⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_150⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_190⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_157⟩,
   ⟨.Prod'selection_statement_dangerous'0, 0, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_dangerous'1, 0, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_dangerous'2, 0, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_safe'0, 0, lookahead_set_197⟩,
   ⟨.Prod'selection_statement_safe'1, 0, lookahead_set_197⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_158⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_158⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_158⟩,
   ⟨.Prod'statement_dangerous'0, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'1, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'2, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'3, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'4, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'5, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'6, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_safe'0, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'1, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'2, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'3, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'4, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'5, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'6, 0, lookahead_set_197⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_585`. -/
def items_of_state_585 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_200⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_200⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_201⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_201⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_201⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_202⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_202⟩,
   ⟨.Prod'conditional_expression'0, 0, lookahead_set_178⟩,
   ⟨.Prod'conditional_expression'1, 0, lookahead_set_178⟩,
   ⟨.Prod'constant_expression'0, 0, lookahead_set_178⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_203⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_203⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_203⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_204⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_204⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_205⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_206⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_206⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'1, 1, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_safe_'1, 1, lookahead_set_197⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_207⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_207⟩,
   ⟨.Prod'logical_OR_expression'0, 0, lookahead_set_208⟩,
   ⟨.Prod'logical_OR_expression'1, 0, lookahead_set_208⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_202⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_202⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_202⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_202⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_205⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_205⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_205⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_205⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_205⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_205⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_205⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_205⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_205⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_205⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_205⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_205⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_205⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_205⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_205⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_205⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_205⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_205⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_209⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_209⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_209⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_209⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_209⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_210⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_210⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_210⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_202⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_202⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_202⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_202⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_202⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_202⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_202⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_586`. -/
def items_of_state_586 : List (Item grammar) :=
  [⟨.Prod'labeled_statement_statement_dangerous_'1, 2, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_safe_'1, 2, lookahead_set_197⟩]

/-- Coq `items_of_state_587`. -/
def items_of_state_587 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_148⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_148⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_149⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_149⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_149⟩,
   ⟨.Prod'asm_statement'0, 0, lookahead_set_196⟩,
   ⟨.Prod'assignment_expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'assignment_expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_150⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_150⟩,
   ⟨.Prod'compound_statement'0, 0, lookahead_set_196⟩,
   ⟨.Prod'compound_statement'1, 0, lookahead_set_196⟩,
   ⟨.Prod'conditional_expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'conditional_expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_151⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_151⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_151⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_152⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_152⟩,
   ⟨.Prod'expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'expression_statement'0, 0, lookahead_set_196⟩,
   ⟨.Prod'expression_statement'1, 0, lookahead_set_196⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_190⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_154⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_154⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'0, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'1, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'2, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'3, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'4, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'5, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'6, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'7, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'8, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'9, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'10, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'11, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'12, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'13, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_safe_'0, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'1, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'2, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'3, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'4, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'5, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'6, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'7, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'8, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'9, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'10, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'11, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'12, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'13, 0, lookahead_set_197⟩,
   ⟨.Prod'jump_statement'0, 0, lookahead_set_196⟩,
   ⟨.Prod'jump_statement'1, 0, lookahead_set_196⟩,
   ⟨.Prod'jump_statement'2, 0, lookahead_set_196⟩,
   ⟨.Prod'jump_statement'3, 0, lookahead_set_196⟩,
   ⟨.Prod'jump_statement'4, 0, lookahead_set_196⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'0, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'1, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'1, 3, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'2, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_safe_'0, 0, lookahead_set_197⟩,
   ⟨.Prod'labeled_statement_statement_safe_'1, 0, lookahead_set_197⟩,
   ⟨.Prod'labeled_statement_statement_safe_'1, 3, lookahead_set_197⟩,
   ⟨.Prod'labeled_statement_statement_safe_'2, 0, lookahead_set_197⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_155⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_155⟩,
   ⟨.Prod'logical_OR_expression'0, 0, lookahead_set_156⟩,
   ⟨.Prod'logical_OR_expression'1, 0, lookahead_set_156⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_150⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_190⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_157⟩,
   ⟨.Prod'selection_statement_dangerous'0, 0, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_dangerous'1, 0, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_dangerous'2, 0, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_safe'0, 0, lookahead_set_197⟩,
   ⟨.Prod'selection_statement_safe'1, 0, lookahead_set_197⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_158⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_158⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_158⟩,
   ⟨.Prod'statement_dangerous'0, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'1, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'2, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'3, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'4, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'5, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'6, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_safe'0, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'1, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'2, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'3, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'4, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'5, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'6, 0, lookahead_set_197⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_588`. -/
def items_of_state_588 : List (Item grammar) :=
  [⟨.Prod'labeled_statement_statement_safe_'1, 4, lookahead_set_197⟩]

/-- Coq `items_of_state_589`. -/
def items_of_state_589 : List (Item grammar) :=
  [⟨.Prod'statement_safe'3, 1, lookahead_set_197⟩]

/-- Coq `items_of_state_590`. -/
def items_of_state_590 : List (Item grammar) :=
  [⟨.Prod'statement_safe'0, 1, lookahead_set_197⟩]

/-- Coq `items_of_state_591`. -/
def items_of_state_591 : List (Item grammar) :=
  [⟨.Prod'statement_dangerous'5, 1, lookahead_set_194⟩,
   ⟨.Prod'statement_safe'5, 1, lookahead_set_197⟩]

/-- Coq `items_of_state_592`. -/
def items_of_state_592 : List (Item grammar) :=
  [⟨.Prod'statement_safe'4, 1, lookahead_set_197⟩]

/-- Coq `items_of_state_593`. -/
def items_of_state_593 : List (Item grammar) :=
  [⟨.Prod'statement_dangerous'2, 1, lookahead_set_194⟩,
   ⟨.Prod'statement_safe'2, 1, lookahead_set_197⟩]

/-- Coq `items_of_state_594`. -/
def items_of_state_594 : List (Item grammar) :=
  [⟨.Prod'statement_dangerous'1, 1, lookahead_set_194⟩,
   ⟨.Prod'statement_safe'1, 1, lookahead_set_197⟩]

/-- Coq `items_of_state_595`. -/
def items_of_state_595 : List (Item grammar) :=
  [⟨.Prod'statement_dangerous'6, 1, lookahead_set_194⟩,
   ⟨.Prod'statement_safe'6, 1, lookahead_set_197⟩]

/-- Coq `items_of_state_596`. -/
def items_of_state_596 : List (Item grammar) :=
  [⟨.Prod'labeled_statement_statement_safe_'2, 3, lookahead_set_197⟩]

/-- Coq `items_of_state_597`. -/
def items_of_state_597 : List (Item grammar) :=
  [⟨.Prod'iteration_statement_statement_safe_'13, 6, lookahead_set_197⟩]

/-- Coq `items_of_state_598`. -/
def items_of_state_598 : List (Item grammar) :=
  [⟨.Prod'expression'1, 1, lookahead_set_28⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'7, 5, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_safe_'7, 5, lookahead_set_197⟩]

/-- Coq `items_of_state_599`. -/
def items_of_state_599 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_148⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_148⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_149⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_149⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_149⟩,
   ⟨.Prod'asm_statement'0, 0, lookahead_set_196⟩,
   ⟨.Prod'assignment_expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'assignment_expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_150⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_150⟩,
   ⟨.Prod'compound_statement'0, 0, lookahead_set_196⟩,
   ⟨.Prod'compound_statement'1, 0, lookahead_set_196⟩,
   ⟨.Prod'conditional_expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'conditional_expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_151⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_151⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_151⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_152⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_152⟩,
   ⟨.Prod'expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'expression_statement'0, 0, lookahead_set_196⟩,
   ⟨.Prod'expression_statement'1, 0, lookahead_set_196⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_190⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_154⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_154⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'0, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'1, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'2, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'3, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'4, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'5, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'6, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'7, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'7, 6, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'8, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'9, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'10, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'11, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'12, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'13, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_safe_'0, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'1, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'2, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'3, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'4, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'5, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'6, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'7, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'7, 6, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'8, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'9, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'10, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'11, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'12, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'13, 0, lookahead_set_197⟩,
   ⟨.Prod'jump_statement'0, 0, lookahead_set_196⟩,
   ⟨.Prod'jump_statement'1, 0, lookahead_set_196⟩,
   ⟨.Prod'jump_statement'2, 0, lookahead_set_196⟩,
   ⟨.Prod'jump_statement'3, 0, lookahead_set_196⟩,
   ⟨.Prod'jump_statement'4, 0, lookahead_set_196⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'0, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'1, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'2, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_safe_'0, 0, lookahead_set_197⟩,
   ⟨.Prod'labeled_statement_statement_safe_'1, 0, lookahead_set_197⟩,
   ⟨.Prod'labeled_statement_statement_safe_'2, 0, lookahead_set_197⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_155⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_155⟩,
   ⟨.Prod'logical_OR_expression'0, 0, lookahead_set_156⟩,
   ⟨.Prod'logical_OR_expression'1, 0, lookahead_set_156⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_150⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_190⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_157⟩,
   ⟨.Prod'selection_statement_dangerous'0, 0, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_dangerous'1, 0, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_dangerous'2, 0, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_safe'0, 0, lookahead_set_197⟩,
   ⟨.Prod'selection_statement_safe'1, 0, lookahead_set_197⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_158⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_158⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_158⟩,
   ⟨.Prod'statement_dangerous'0, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'1, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'2, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'3, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'4, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'5, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'6, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_safe'0, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'1, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'2, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'3, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'4, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'5, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'6, 0, lookahead_set_197⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_600`. -/
def items_of_state_600 : List (Item grammar) :=
  [⟨.Prod'iteration_statement_statement_safe_'7, 7, lookahead_set_197⟩]

/-- Coq `items_of_state_601`. -/
def items_of_state_601 : List (Item grammar) :=
  [⟨.Prod'expression'1, 1, lookahead_set_109⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'4, 4, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'10, 4, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_safe_'4, 4, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'10, 4, lookahead_set_197⟩]

/-- Coq `items_of_state_602`. -/
def items_of_state_602 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_26⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_26⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_27⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_27⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_27⟩,
   ⟨.Prod'assignment_expression'0, 0, lookahead_set_28⟩,
   ⟨.Prod'assignment_expression'1, 0, lookahead_set_28⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_30⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_30⟩,
   ⟨.Prod'conditional_expression'0, 0, lookahead_set_28⟩,
   ⟨.Prod'conditional_expression'1, 0, lookahead_set_28⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_31⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_31⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_31⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_32⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_32⟩,
   ⟨.Prod'expression'0, 0, lookahead_set_28⟩,
   ⟨.Prod'expression'1, 0, lookahead_set_28⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_33⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_34⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_34⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'4, 5, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'10, 5, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_safe_'4, 5, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'10, 5, lookahead_set_197⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_35⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_35⟩,
   ⟨.Prod'logical_OR_expression'0, 0, lookahead_set_36⟩,
   ⟨.Prod'logical_OR_expression'1, 0, lookahead_set_36⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_30⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_30⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_30⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_30⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_33⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_37⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_38⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_38⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_38⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_603`. -/
def items_of_state_603 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_148⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_148⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_149⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_149⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_149⟩,
   ⟨.Prod'asm_statement'0, 0, lookahead_set_196⟩,
   ⟨.Prod'assignment_expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'assignment_expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_150⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_150⟩,
   ⟨.Prod'compound_statement'0, 0, lookahead_set_196⟩,
   ⟨.Prod'compound_statement'1, 0, lookahead_set_196⟩,
   ⟨.Prod'conditional_expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'conditional_expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_151⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_151⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_151⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_152⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_152⟩,
   ⟨.Prod'expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'expression_statement'0, 0, lookahead_set_196⟩,
   ⟨.Prod'expression_statement'1, 0, lookahead_set_196⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_190⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_154⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_154⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'0, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'1, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'2, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'3, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'4, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'5, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'6, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'7, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'8, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'9, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'10, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'10, 6, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'11, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'12, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'13, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_safe_'0, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'1, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'2, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'3, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'4, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'5, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'6, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'7, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'8, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'9, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'10, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'10, 6, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'11, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'12, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'13, 0, lookahead_set_197⟩,
   ⟨.Prod'jump_statement'0, 0, lookahead_set_196⟩,
   ⟨.Prod'jump_statement'1, 0, lookahead_set_196⟩,
   ⟨.Prod'jump_statement'2, 0, lookahead_set_196⟩,
   ⟨.Prod'jump_statement'3, 0, lookahead_set_196⟩,
   ⟨.Prod'jump_statement'4, 0, lookahead_set_196⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'0, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'1, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'2, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_safe_'0, 0, lookahead_set_197⟩,
   ⟨.Prod'labeled_statement_statement_safe_'1, 0, lookahead_set_197⟩,
   ⟨.Prod'labeled_statement_statement_safe_'2, 0, lookahead_set_197⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_155⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_155⟩,
   ⟨.Prod'logical_OR_expression'0, 0, lookahead_set_156⟩,
   ⟨.Prod'logical_OR_expression'1, 0, lookahead_set_156⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_150⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_190⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_157⟩,
   ⟨.Prod'selection_statement_dangerous'0, 0, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_dangerous'1, 0, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_dangerous'2, 0, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_safe'0, 0, lookahead_set_197⟩,
   ⟨.Prod'selection_statement_safe'1, 0, lookahead_set_197⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_158⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_158⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_158⟩,
   ⟨.Prod'statement_dangerous'0, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'1, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'2, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'3, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'4, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'5, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'6, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_safe'0, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'1, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'2, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'3, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'4, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'5, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'6, 0, lookahead_set_197⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_604`. -/
def items_of_state_604 : List (Item grammar) :=
  [⟨.Prod'iteration_statement_statement_safe_'10, 7, lookahead_set_197⟩]

/-- Coq `items_of_state_605`. -/
def items_of_state_605 : List (Item grammar) :=
  [⟨.Prod'expression'1, 1, lookahead_set_28⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'4, 6, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_safe_'4, 6, lookahead_set_197⟩]

/-- Coq `items_of_state_606`. -/
def items_of_state_606 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_148⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_148⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_149⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_149⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_149⟩,
   ⟨.Prod'asm_statement'0, 0, lookahead_set_196⟩,
   ⟨.Prod'assignment_expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'assignment_expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_150⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_150⟩,
   ⟨.Prod'compound_statement'0, 0, lookahead_set_196⟩,
   ⟨.Prod'compound_statement'1, 0, lookahead_set_196⟩,
   ⟨.Prod'conditional_expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'conditional_expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_151⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_151⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_151⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_152⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_152⟩,
   ⟨.Prod'expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'expression_statement'0, 0, lookahead_set_196⟩,
   ⟨.Prod'expression_statement'1, 0, lookahead_set_196⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_190⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_154⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_154⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'0, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'1, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'2, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'3, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'4, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'4, 7, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'5, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'6, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'7, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'8, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'9, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'10, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'11, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'12, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'13, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_safe_'0, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'1, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'2, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'3, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'4, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'4, 7, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'5, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'6, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'7, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'8, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'9, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'10, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'11, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'12, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'13, 0, lookahead_set_197⟩,
   ⟨.Prod'jump_statement'0, 0, lookahead_set_196⟩,
   ⟨.Prod'jump_statement'1, 0, lookahead_set_196⟩,
   ⟨.Prod'jump_statement'2, 0, lookahead_set_196⟩,
   ⟨.Prod'jump_statement'3, 0, lookahead_set_196⟩,
   ⟨.Prod'jump_statement'4, 0, lookahead_set_196⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'0, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'1, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'2, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_safe_'0, 0, lookahead_set_197⟩,
   ⟨.Prod'labeled_statement_statement_safe_'1, 0, lookahead_set_197⟩,
   ⟨.Prod'labeled_statement_statement_safe_'2, 0, lookahead_set_197⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_155⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_155⟩,
   ⟨.Prod'logical_OR_expression'0, 0, lookahead_set_156⟩,
   ⟨.Prod'logical_OR_expression'1, 0, lookahead_set_156⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_150⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_190⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_157⟩,
   ⟨.Prod'selection_statement_dangerous'0, 0, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_dangerous'1, 0, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_dangerous'2, 0, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_safe'0, 0, lookahead_set_197⟩,
   ⟨.Prod'selection_statement_safe'1, 0, lookahead_set_197⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_158⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_158⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_158⟩,
   ⟨.Prod'statement_dangerous'0, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'1, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'2, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'3, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'4, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'5, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'6, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_safe'0, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'1, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'2, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'3, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'4, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'5, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'6, 0, lookahead_set_197⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_607`. -/
def items_of_state_607 : List (Item grammar) :=
  [⟨.Prod'iteration_statement_statement_safe_'4, 8, lookahead_set_197⟩]

/-- Coq `items_of_state_608`. -/
def items_of_state_608 : List (Item grammar) :=
  [⟨.Prod'expression'1, 1, lookahead_set_109⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'2, 3, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'5, 3, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'8, 3, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'11, 3, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_safe_'2, 3, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'5, 3, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'8, 3, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'11, 3, lookahead_set_197⟩]

/-- Coq `items_of_state_609`. -/
def items_of_state_609 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_148⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_148⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_149⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_149⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_149⟩,
   ⟨.Prod'assignment_expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'assignment_expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_150⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_150⟩,
   ⟨.Prod'conditional_expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'conditional_expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_151⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_151⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_151⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_152⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_152⟩,
   ⟨.Prod'expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_190⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_154⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_154⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'2, 4, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'5, 4, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'8, 4, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'11, 4, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_safe_'2, 4, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'5, 4, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'8, 4, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'11, 4, lookahead_set_197⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_155⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_155⟩,
   ⟨.Prod'logical_OR_expression'0, 0, lookahead_set_156⟩,
   ⟨.Prod'logical_OR_expression'1, 0, lookahead_set_156⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_150⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_190⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_157⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_158⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_158⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_158⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_610`. -/
def items_of_state_610 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_26⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_26⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_27⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_27⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_27⟩,
   ⟨.Prod'assignment_expression'0, 0, lookahead_set_28⟩,
   ⟨.Prod'assignment_expression'1, 0, lookahead_set_28⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_30⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_30⟩,
   ⟨.Prod'conditional_expression'0, 0, lookahead_set_28⟩,
   ⟨.Prod'conditional_expression'1, 0, lookahead_set_28⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_31⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_31⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_31⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_32⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_32⟩,
   ⟨.Prod'expression'0, 0, lookahead_set_28⟩,
   ⟨.Prod'expression'1, 0, lookahead_set_28⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_33⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_34⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_34⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'5, 5, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'11, 5, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_safe_'5, 5, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'11, 5, lookahead_set_197⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_35⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_35⟩,
   ⟨.Prod'logical_OR_expression'0, 0, lookahead_set_36⟩,
   ⟨.Prod'logical_OR_expression'1, 0, lookahead_set_36⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_30⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_30⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_30⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_30⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_33⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_37⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_38⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_38⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_38⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_611`. -/
def items_of_state_611 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_148⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_148⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_149⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_149⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_149⟩,
   ⟨.Prod'asm_statement'0, 0, lookahead_set_196⟩,
   ⟨.Prod'assignment_expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'assignment_expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_150⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_150⟩,
   ⟨.Prod'compound_statement'0, 0, lookahead_set_196⟩,
   ⟨.Prod'compound_statement'1, 0, lookahead_set_196⟩,
   ⟨.Prod'conditional_expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'conditional_expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_151⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_151⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_151⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_152⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_152⟩,
   ⟨.Prod'expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'expression_statement'0, 0, lookahead_set_196⟩,
   ⟨.Prod'expression_statement'1, 0, lookahead_set_196⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_190⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_154⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_154⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'0, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'1, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'2, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'3, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'4, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'5, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'6, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'7, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'8, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'9, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'10, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'11, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'11, 6, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'12, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'13, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_safe_'0, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'1, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'2, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'3, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'4, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'5, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'6, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'7, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'8, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'9, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'10, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'11, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'11, 6, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'12, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'13, 0, lookahead_set_197⟩,
   ⟨.Prod'jump_statement'0, 0, lookahead_set_196⟩,
   ⟨.Prod'jump_statement'1, 0, lookahead_set_196⟩,
   ⟨.Prod'jump_statement'2, 0, lookahead_set_196⟩,
   ⟨.Prod'jump_statement'3, 0, lookahead_set_196⟩,
   ⟨.Prod'jump_statement'4, 0, lookahead_set_196⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'0, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'1, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'2, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_safe_'0, 0, lookahead_set_197⟩,
   ⟨.Prod'labeled_statement_statement_safe_'1, 0, lookahead_set_197⟩,
   ⟨.Prod'labeled_statement_statement_safe_'2, 0, lookahead_set_197⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_155⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_155⟩,
   ⟨.Prod'logical_OR_expression'0, 0, lookahead_set_156⟩,
   ⟨.Prod'logical_OR_expression'1, 0, lookahead_set_156⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_150⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_190⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_157⟩,
   ⟨.Prod'selection_statement_dangerous'0, 0, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_dangerous'1, 0, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_dangerous'2, 0, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_safe'0, 0, lookahead_set_197⟩,
   ⟨.Prod'selection_statement_safe'1, 0, lookahead_set_197⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_158⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_158⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_158⟩,
   ⟨.Prod'statement_dangerous'0, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'1, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'2, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'3, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'4, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'5, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'6, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_safe'0, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'1, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'2, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'3, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'4, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'5, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'6, 0, lookahead_set_197⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_612`. -/
def items_of_state_612 : List (Item grammar) :=
  [⟨.Prod'iteration_statement_statement_safe_'11, 7, lookahead_set_197⟩]

/-- Coq `items_of_state_613`. -/
def items_of_state_613 : List (Item grammar) :=
  [⟨.Prod'expression'1, 1, lookahead_set_28⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'5, 6, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_safe_'5, 6, lookahead_set_197⟩]

/-- Coq `items_of_state_614`. -/
def items_of_state_614 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_148⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_148⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_149⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_149⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_149⟩,
   ⟨.Prod'asm_statement'0, 0, lookahead_set_196⟩,
   ⟨.Prod'assignment_expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'assignment_expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_150⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_150⟩,
   ⟨.Prod'compound_statement'0, 0, lookahead_set_196⟩,
   ⟨.Prod'compound_statement'1, 0, lookahead_set_196⟩,
   ⟨.Prod'conditional_expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'conditional_expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_151⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_151⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_151⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_152⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_152⟩,
   ⟨.Prod'expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'expression_statement'0, 0, lookahead_set_196⟩,
   ⟨.Prod'expression_statement'1, 0, lookahead_set_196⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_190⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_154⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_154⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'0, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'1, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'2, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'3, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'4, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'5, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'5, 7, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'6, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'7, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'8, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'9, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'10, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'11, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'12, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'13, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_safe_'0, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'1, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'2, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'3, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'4, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'5, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'5, 7, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'6, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'7, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'8, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'9, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'10, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'11, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'12, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'13, 0, lookahead_set_197⟩,
   ⟨.Prod'jump_statement'0, 0, lookahead_set_196⟩,
   ⟨.Prod'jump_statement'1, 0, lookahead_set_196⟩,
   ⟨.Prod'jump_statement'2, 0, lookahead_set_196⟩,
   ⟨.Prod'jump_statement'3, 0, lookahead_set_196⟩,
   ⟨.Prod'jump_statement'4, 0, lookahead_set_196⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'0, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'1, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'2, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_safe_'0, 0, lookahead_set_197⟩,
   ⟨.Prod'labeled_statement_statement_safe_'1, 0, lookahead_set_197⟩,
   ⟨.Prod'labeled_statement_statement_safe_'2, 0, lookahead_set_197⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_155⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_155⟩,
   ⟨.Prod'logical_OR_expression'0, 0, lookahead_set_156⟩,
   ⟨.Prod'logical_OR_expression'1, 0, lookahead_set_156⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_150⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_190⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_157⟩,
   ⟨.Prod'selection_statement_dangerous'0, 0, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_dangerous'1, 0, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_dangerous'2, 0, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_safe'0, 0, lookahead_set_197⟩,
   ⟨.Prod'selection_statement_safe'1, 0, lookahead_set_197⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_158⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_158⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_158⟩,
   ⟨.Prod'statement_dangerous'0, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'1, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'2, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'3, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'4, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'5, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'6, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_safe'0, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'1, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'2, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'3, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'4, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'5, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'6, 0, lookahead_set_197⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_615`. -/
def items_of_state_615 : List (Item grammar) :=
  [⟨.Prod'iteration_statement_statement_safe_'5, 8, lookahead_set_197⟩]

/-- Coq `items_of_state_616`. -/
def items_of_state_616 : List (Item grammar) :=
  [⟨.Prod'expression'1, 1, lookahead_set_109⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'2, 5, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'8, 5, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_safe_'2, 5, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'8, 5, lookahead_set_197⟩]

/-- Coq `items_of_state_617`. -/
def items_of_state_617 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_26⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_26⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_27⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_27⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_27⟩,
   ⟨.Prod'assignment_expression'0, 0, lookahead_set_28⟩,
   ⟨.Prod'assignment_expression'1, 0, lookahead_set_28⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_30⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_30⟩,
   ⟨.Prod'conditional_expression'0, 0, lookahead_set_28⟩,
   ⟨.Prod'conditional_expression'1, 0, lookahead_set_28⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_31⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_31⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_31⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_32⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_32⟩,
   ⟨.Prod'expression'0, 0, lookahead_set_28⟩,
   ⟨.Prod'expression'1, 0, lookahead_set_28⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_33⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_34⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_34⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'2, 6, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'8, 6, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_safe_'2, 6, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'8, 6, lookahead_set_197⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_35⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_35⟩,
   ⟨.Prod'logical_OR_expression'0, 0, lookahead_set_36⟩,
   ⟨.Prod'logical_OR_expression'1, 0, lookahead_set_36⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_30⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_30⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_30⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_30⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_33⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_37⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_38⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_38⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_38⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_618`. -/
def items_of_state_618 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_148⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_148⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_149⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_149⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_149⟩,
   ⟨.Prod'asm_statement'0, 0, lookahead_set_196⟩,
   ⟨.Prod'assignment_expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'assignment_expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_150⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_150⟩,
   ⟨.Prod'compound_statement'0, 0, lookahead_set_196⟩,
   ⟨.Prod'compound_statement'1, 0, lookahead_set_196⟩,
   ⟨.Prod'conditional_expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'conditional_expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_151⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_151⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_151⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_152⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_152⟩,
   ⟨.Prod'expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'expression_statement'0, 0, lookahead_set_196⟩,
   ⟨.Prod'expression_statement'1, 0, lookahead_set_196⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_190⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_154⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_154⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'0, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'1, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'2, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'3, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'4, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'5, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'6, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'7, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'8, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'8, 7, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'9, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'10, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'11, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'12, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'13, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_safe_'0, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'1, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'2, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'3, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'4, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'5, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'6, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'7, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'8, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'8, 7, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'9, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'10, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'11, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'12, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'13, 0, lookahead_set_197⟩,
   ⟨.Prod'jump_statement'0, 0, lookahead_set_196⟩,
   ⟨.Prod'jump_statement'1, 0, lookahead_set_196⟩,
   ⟨.Prod'jump_statement'2, 0, lookahead_set_196⟩,
   ⟨.Prod'jump_statement'3, 0, lookahead_set_196⟩,
   ⟨.Prod'jump_statement'4, 0, lookahead_set_196⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'0, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'1, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'2, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_safe_'0, 0, lookahead_set_197⟩,
   ⟨.Prod'labeled_statement_statement_safe_'1, 0, lookahead_set_197⟩,
   ⟨.Prod'labeled_statement_statement_safe_'2, 0, lookahead_set_197⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_155⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_155⟩,
   ⟨.Prod'logical_OR_expression'0, 0, lookahead_set_156⟩,
   ⟨.Prod'logical_OR_expression'1, 0, lookahead_set_156⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_150⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_190⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_157⟩,
   ⟨.Prod'selection_statement_dangerous'0, 0, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_dangerous'1, 0, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_dangerous'2, 0, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_safe'0, 0, lookahead_set_197⟩,
   ⟨.Prod'selection_statement_safe'1, 0, lookahead_set_197⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_158⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_158⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_158⟩,
   ⟨.Prod'statement_dangerous'0, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'1, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'2, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'3, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'4, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'5, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'6, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_safe'0, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'1, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'2, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'3, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'4, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'5, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'6, 0, lookahead_set_197⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_619`. -/
def items_of_state_619 : List (Item grammar) :=
  [⟨.Prod'iteration_statement_statement_safe_'8, 8, lookahead_set_197⟩]

/-- Coq `items_of_state_620`. -/
def items_of_state_620 : List (Item grammar) :=
  [⟨.Prod'expression'1, 1, lookahead_set_28⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'2, 7, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_safe_'2, 7, lookahead_set_197⟩]

/-- Coq `items_of_state_621`. -/
def items_of_state_621 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_148⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_148⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_149⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_149⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_149⟩,
   ⟨.Prod'asm_statement'0, 0, lookahead_set_196⟩,
   ⟨.Prod'assignment_expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'assignment_expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_150⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_150⟩,
   ⟨.Prod'compound_statement'0, 0, lookahead_set_196⟩,
   ⟨.Prod'compound_statement'1, 0, lookahead_set_196⟩,
   ⟨.Prod'conditional_expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'conditional_expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_151⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_151⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_151⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_152⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_152⟩,
   ⟨.Prod'expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'expression_statement'0, 0, lookahead_set_196⟩,
   ⟨.Prod'expression_statement'1, 0, lookahead_set_196⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_190⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_154⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_154⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'0, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'1, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'2, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'2, 8, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'3, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'4, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'5, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'6, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'7, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'8, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'9, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'10, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'11, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'12, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'13, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_safe_'0, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'1, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'2, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'2, 8, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'3, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'4, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'5, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'6, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'7, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'8, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'9, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'10, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'11, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'12, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'13, 0, lookahead_set_197⟩,
   ⟨.Prod'jump_statement'0, 0, lookahead_set_196⟩,
   ⟨.Prod'jump_statement'1, 0, lookahead_set_196⟩,
   ⟨.Prod'jump_statement'2, 0, lookahead_set_196⟩,
   ⟨.Prod'jump_statement'3, 0, lookahead_set_196⟩,
   ⟨.Prod'jump_statement'4, 0, lookahead_set_196⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'0, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'1, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'2, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_safe_'0, 0, lookahead_set_197⟩,
   ⟨.Prod'labeled_statement_statement_safe_'1, 0, lookahead_set_197⟩,
   ⟨.Prod'labeled_statement_statement_safe_'2, 0, lookahead_set_197⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_155⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_155⟩,
   ⟨.Prod'logical_OR_expression'0, 0, lookahead_set_156⟩,
   ⟨.Prod'logical_OR_expression'1, 0, lookahead_set_156⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_150⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_190⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_157⟩,
   ⟨.Prod'selection_statement_dangerous'0, 0, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_dangerous'1, 0, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_dangerous'2, 0, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_safe'0, 0, lookahead_set_197⟩,
   ⟨.Prod'selection_statement_safe'1, 0, lookahead_set_197⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_158⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_158⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_158⟩,
   ⟨.Prod'statement_dangerous'0, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'1, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'2, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'3, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'4, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'5, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'6, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_safe'0, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'1, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'2, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'3, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'4, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'5, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'6, 0, lookahead_set_197⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_622`. -/
def items_of_state_622 : List (Item grammar) :=
  [⟨.Prod'iteration_statement_statement_safe_'2, 9, lookahead_set_197⟩]

/-- Coq `items_of_state_623`. -/
def items_of_state_623 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_148⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_148⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_149⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_149⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_149⟩,
   ⟨.Prod'assignment_expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'assignment_expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_150⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_150⟩,
   ⟨.Prod'conditional_expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'conditional_expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_151⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_151⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_151⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_152⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_152⟩,
   ⟨.Prod'expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_190⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_154⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_154⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'3, 3, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'6, 3, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'9, 3, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'12, 3, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_safe_'3, 3, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'6, 3, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'9, 3, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'12, 3, lookahead_set_197⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_155⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_155⟩,
   ⟨.Prod'logical_OR_expression'0, 0, lookahead_set_156⟩,
   ⟨.Prod'logical_OR_expression'1, 0, lookahead_set_156⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_150⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_190⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_157⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_158⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_158⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_158⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_624`. -/
def items_of_state_624 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_26⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_26⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_27⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_27⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_27⟩,
   ⟨.Prod'assignment_expression'0, 0, lookahead_set_28⟩,
   ⟨.Prod'assignment_expression'1, 0, lookahead_set_28⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_30⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_30⟩,
   ⟨.Prod'conditional_expression'0, 0, lookahead_set_28⟩,
   ⟨.Prod'conditional_expression'1, 0, lookahead_set_28⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_31⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_31⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_31⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_32⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_32⟩,
   ⟨.Prod'expression'0, 0, lookahead_set_28⟩,
   ⟨.Prod'expression'1, 0, lookahead_set_28⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_33⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_34⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_34⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'6, 4, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'12, 4, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_safe_'6, 4, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'12, 4, lookahead_set_197⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_35⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_35⟩,
   ⟨.Prod'logical_OR_expression'0, 0, lookahead_set_36⟩,
   ⟨.Prod'logical_OR_expression'1, 0, lookahead_set_36⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_30⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_30⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_30⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_30⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_33⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_37⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_38⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_38⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_38⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_625`. -/
def items_of_state_625 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_148⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_148⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_149⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_149⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_149⟩,
   ⟨.Prod'asm_statement'0, 0, lookahead_set_196⟩,
   ⟨.Prod'assignment_expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'assignment_expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_150⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_150⟩,
   ⟨.Prod'compound_statement'0, 0, lookahead_set_196⟩,
   ⟨.Prod'compound_statement'1, 0, lookahead_set_196⟩,
   ⟨.Prod'conditional_expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'conditional_expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_151⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_151⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_151⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_152⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_152⟩,
   ⟨.Prod'expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'expression_statement'0, 0, lookahead_set_196⟩,
   ⟨.Prod'expression_statement'1, 0, lookahead_set_196⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_190⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_154⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_154⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'0, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'1, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'2, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'3, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'4, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'5, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'6, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'7, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'8, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'9, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'10, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'11, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'12, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'12, 5, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'13, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_safe_'0, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'1, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'2, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'3, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'4, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'5, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'6, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'7, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'8, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'9, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'10, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'11, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'12, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'12, 5, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'13, 0, lookahead_set_197⟩,
   ⟨.Prod'jump_statement'0, 0, lookahead_set_196⟩,
   ⟨.Prod'jump_statement'1, 0, lookahead_set_196⟩,
   ⟨.Prod'jump_statement'2, 0, lookahead_set_196⟩,
   ⟨.Prod'jump_statement'3, 0, lookahead_set_196⟩,
   ⟨.Prod'jump_statement'4, 0, lookahead_set_196⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'0, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'1, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'2, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_safe_'0, 0, lookahead_set_197⟩,
   ⟨.Prod'labeled_statement_statement_safe_'1, 0, lookahead_set_197⟩,
   ⟨.Prod'labeled_statement_statement_safe_'2, 0, lookahead_set_197⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_155⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_155⟩,
   ⟨.Prod'logical_OR_expression'0, 0, lookahead_set_156⟩,
   ⟨.Prod'logical_OR_expression'1, 0, lookahead_set_156⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_150⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_190⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_157⟩,
   ⟨.Prod'selection_statement_dangerous'0, 0, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_dangerous'1, 0, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_dangerous'2, 0, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_safe'0, 0, lookahead_set_197⟩,
   ⟨.Prod'selection_statement_safe'1, 0, lookahead_set_197⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_158⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_158⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_158⟩,
   ⟨.Prod'statement_dangerous'0, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'1, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'2, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'3, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'4, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'5, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'6, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_safe'0, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'1, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'2, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'3, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'4, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'5, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'6, 0, lookahead_set_197⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_626`. -/
def items_of_state_626 : List (Item grammar) :=
  [⟨.Prod'iteration_statement_statement_safe_'12, 6, lookahead_set_197⟩]

/-- Coq `items_of_state_627`. -/
def items_of_state_627 : List (Item grammar) :=
  [⟨.Prod'expression'1, 1, lookahead_set_28⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'6, 5, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_safe_'6, 5, lookahead_set_197⟩]

/-- Coq `items_of_state_628`. -/
def items_of_state_628 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_148⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_148⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_149⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_149⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_149⟩,
   ⟨.Prod'asm_statement'0, 0, lookahead_set_196⟩,
   ⟨.Prod'assignment_expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'assignment_expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_150⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_150⟩,
   ⟨.Prod'compound_statement'0, 0, lookahead_set_196⟩,
   ⟨.Prod'compound_statement'1, 0, lookahead_set_196⟩,
   ⟨.Prod'conditional_expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'conditional_expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_151⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_151⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_151⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_152⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_152⟩,
   ⟨.Prod'expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'expression_statement'0, 0, lookahead_set_196⟩,
   ⟨.Prod'expression_statement'1, 0, lookahead_set_196⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_190⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_154⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_154⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'0, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'1, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'2, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'3, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'4, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'5, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'6, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'6, 6, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'7, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'8, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'9, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'10, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'11, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'12, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'13, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_safe_'0, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'1, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'2, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'3, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'4, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'5, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'6, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'6, 6, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'7, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'8, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'9, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'10, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'11, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'12, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'13, 0, lookahead_set_197⟩,
   ⟨.Prod'jump_statement'0, 0, lookahead_set_196⟩,
   ⟨.Prod'jump_statement'1, 0, lookahead_set_196⟩,
   ⟨.Prod'jump_statement'2, 0, lookahead_set_196⟩,
   ⟨.Prod'jump_statement'3, 0, lookahead_set_196⟩,
   ⟨.Prod'jump_statement'4, 0, lookahead_set_196⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'0, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'1, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'2, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_safe_'0, 0, lookahead_set_197⟩,
   ⟨.Prod'labeled_statement_statement_safe_'1, 0, lookahead_set_197⟩,
   ⟨.Prod'labeled_statement_statement_safe_'2, 0, lookahead_set_197⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_155⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_155⟩,
   ⟨.Prod'logical_OR_expression'0, 0, lookahead_set_156⟩,
   ⟨.Prod'logical_OR_expression'1, 0, lookahead_set_156⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_150⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_190⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_157⟩,
   ⟨.Prod'selection_statement_dangerous'0, 0, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_dangerous'1, 0, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_dangerous'2, 0, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_safe'0, 0, lookahead_set_197⟩,
   ⟨.Prod'selection_statement_safe'1, 0, lookahead_set_197⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_158⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_158⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_158⟩,
   ⟨.Prod'statement_dangerous'0, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'1, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'2, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'3, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'4, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'5, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'6, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_safe'0, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'1, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'2, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'3, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'4, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'5, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'6, 0, lookahead_set_197⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_629`. -/
def items_of_state_629 : List (Item grammar) :=
  [⟨.Prod'iteration_statement_statement_safe_'6, 7, lookahead_set_197⟩]

/-- Coq `items_of_state_630`. -/
def items_of_state_630 : List (Item grammar) :=
  [⟨.Prod'expression'1, 1, lookahead_set_109⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'3, 4, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'9, 4, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_safe_'3, 4, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'9, 4, lookahead_set_197⟩]

/-- Coq `items_of_state_631`. -/
def items_of_state_631 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_26⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_26⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_27⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_27⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_27⟩,
   ⟨.Prod'assignment_expression'0, 0, lookahead_set_28⟩,
   ⟨.Prod'assignment_expression'1, 0, lookahead_set_28⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_30⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_30⟩,
   ⟨.Prod'conditional_expression'0, 0, lookahead_set_28⟩,
   ⟨.Prod'conditional_expression'1, 0, lookahead_set_28⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_31⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_31⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_31⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_32⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_32⟩,
   ⟨.Prod'expression'0, 0, lookahead_set_28⟩,
   ⟨.Prod'expression'1, 0, lookahead_set_28⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_33⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_34⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_34⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'3, 5, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'9, 5, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_safe_'3, 5, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'9, 5, lookahead_set_197⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_35⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_35⟩,
   ⟨.Prod'logical_OR_expression'0, 0, lookahead_set_36⟩,
   ⟨.Prod'logical_OR_expression'1, 0, lookahead_set_36⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_30⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_30⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_30⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_30⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_33⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_33⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_33⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_37⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_37⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_38⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_38⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_38⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_41⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_632`. -/
def items_of_state_632 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_148⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_148⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_149⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_149⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_149⟩,
   ⟨.Prod'asm_statement'0, 0, lookahead_set_196⟩,
   ⟨.Prod'assignment_expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'assignment_expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_150⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_150⟩,
   ⟨.Prod'compound_statement'0, 0, lookahead_set_196⟩,
   ⟨.Prod'compound_statement'1, 0, lookahead_set_196⟩,
   ⟨.Prod'conditional_expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'conditional_expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_151⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_151⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_151⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_152⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_152⟩,
   ⟨.Prod'expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'expression_statement'0, 0, lookahead_set_196⟩,
   ⟨.Prod'expression_statement'1, 0, lookahead_set_196⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_190⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_154⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_154⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'0, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'1, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'2, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'3, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'4, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'5, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'6, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'7, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'8, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'9, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'9, 6, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'10, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'11, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'12, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'13, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_safe_'0, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'1, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'2, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'3, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'4, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'5, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'6, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'7, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'8, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'9, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'9, 6, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'10, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'11, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'12, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'13, 0, lookahead_set_197⟩,
   ⟨.Prod'jump_statement'0, 0, lookahead_set_196⟩,
   ⟨.Prod'jump_statement'1, 0, lookahead_set_196⟩,
   ⟨.Prod'jump_statement'2, 0, lookahead_set_196⟩,
   ⟨.Prod'jump_statement'3, 0, lookahead_set_196⟩,
   ⟨.Prod'jump_statement'4, 0, lookahead_set_196⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'0, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'1, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'2, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_safe_'0, 0, lookahead_set_197⟩,
   ⟨.Prod'labeled_statement_statement_safe_'1, 0, lookahead_set_197⟩,
   ⟨.Prod'labeled_statement_statement_safe_'2, 0, lookahead_set_197⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_155⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_155⟩,
   ⟨.Prod'logical_OR_expression'0, 0, lookahead_set_156⟩,
   ⟨.Prod'logical_OR_expression'1, 0, lookahead_set_156⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_150⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_190⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_157⟩,
   ⟨.Prod'selection_statement_dangerous'0, 0, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_dangerous'1, 0, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_dangerous'2, 0, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_safe'0, 0, lookahead_set_197⟩,
   ⟨.Prod'selection_statement_safe'1, 0, lookahead_set_197⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_158⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_158⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_158⟩,
   ⟨.Prod'statement_dangerous'0, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'1, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'2, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'3, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'4, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'5, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'6, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_safe'0, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'1, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'2, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'3, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'4, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'5, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'6, 0, lookahead_set_197⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_633`. -/
def items_of_state_633 : List (Item grammar) :=
  [⟨.Prod'iteration_statement_statement_safe_'9, 7, lookahead_set_197⟩]

/-- Coq `items_of_state_634`. -/
def items_of_state_634 : List (Item grammar) :=
  [⟨.Prod'expression'1, 1, lookahead_set_28⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'3, 6, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_safe_'3, 6, lookahead_set_197⟩]

/-- Coq `items_of_state_635`. -/
def items_of_state_635 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_148⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_148⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_149⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_149⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_149⟩,
   ⟨.Prod'asm_statement'0, 0, lookahead_set_196⟩,
   ⟨.Prod'assignment_expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'assignment_expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_150⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_150⟩,
   ⟨.Prod'compound_statement'0, 0, lookahead_set_196⟩,
   ⟨.Prod'compound_statement'1, 0, lookahead_set_196⟩,
   ⟨.Prod'conditional_expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'conditional_expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_151⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_151⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_151⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_152⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_152⟩,
   ⟨.Prod'expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'expression_statement'0, 0, lookahead_set_196⟩,
   ⟨.Prod'expression_statement'1, 0, lookahead_set_196⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_190⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_154⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_154⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'0, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'1, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'2, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'3, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'3, 7, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'4, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'5, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'6, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'7, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'8, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'9, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'10, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'11, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'12, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'13, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_safe_'0, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'1, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'2, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'3, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'3, 7, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'4, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'5, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'6, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'7, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'8, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'9, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'10, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'11, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'12, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'13, 0, lookahead_set_197⟩,
   ⟨.Prod'jump_statement'0, 0, lookahead_set_196⟩,
   ⟨.Prod'jump_statement'1, 0, lookahead_set_196⟩,
   ⟨.Prod'jump_statement'2, 0, lookahead_set_196⟩,
   ⟨.Prod'jump_statement'3, 0, lookahead_set_196⟩,
   ⟨.Prod'jump_statement'4, 0, lookahead_set_196⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'0, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'1, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'2, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_safe_'0, 0, lookahead_set_197⟩,
   ⟨.Prod'labeled_statement_statement_safe_'1, 0, lookahead_set_197⟩,
   ⟨.Prod'labeled_statement_statement_safe_'2, 0, lookahead_set_197⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_155⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_155⟩,
   ⟨.Prod'logical_OR_expression'0, 0, lookahead_set_156⟩,
   ⟨.Prod'logical_OR_expression'1, 0, lookahead_set_156⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_150⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_190⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_157⟩,
   ⟨.Prod'selection_statement_dangerous'0, 0, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_dangerous'1, 0, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_dangerous'2, 0, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_safe'0, 0, lookahead_set_197⟩,
   ⟨.Prod'selection_statement_safe'1, 0, lookahead_set_197⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_158⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_158⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_158⟩,
   ⟨.Prod'statement_dangerous'0, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'1, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'2, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'3, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'4, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'5, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'6, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_safe'0, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'1, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'2, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'3, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'4, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'5, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'6, 0, lookahead_set_197⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_636`. -/
def items_of_state_636 : List (Item grammar) :=
  [⟨.Prod'iteration_statement_statement_safe_'3, 8, lookahead_set_197⟩]

/-- Coq `items_of_state_637`. -/
def items_of_state_637 : List (Item grammar) :=
  [⟨.Prod'selection_statement_dangerous'1, 5, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_safe'0, 5, lookahead_set_197⟩]

/-- Coq `items_of_state_638`. -/
def items_of_state_638 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_148⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_148⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_149⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_149⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_149⟩,
   ⟨.Prod'asm_statement'0, 0, lookahead_set_196⟩,
   ⟨.Prod'assignment_expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'assignment_expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_150⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_150⟩,
   ⟨.Prod'compound_statement'0, 0, lookahead_set_196⟩,
   ⟨.Prod'compound_statement'1, 0, lookahead_set_196⟩,
   ⟨.Prod'conditional_expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'conditional_expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_151⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_151⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_151⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_152⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_152⟩,
   ⟨.Prod'expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'expression_statement'0, 0, lookahead_set_196⟩,
   ⟨.Prod'expression_statement'1, 0, lookahead_set_196⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_190⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_154⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_154⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'0, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'1, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'2, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'3, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'4, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'5, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'6, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'7, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'8, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'9, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'10, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'11, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'12, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'13, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_safe_'0, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'1, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'2, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'3, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'4, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'5, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'6, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'7, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'8, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'9, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'10, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'11, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'12, 0, lookahead_set_197⟩,
   ⟨.Prod'iteration_statement_statement_safe_'13, 0, lookahead_set_197⟩,
   ⟨.Prod'jump_statement'0, 0, lookahead_set_196⟩,
   ⟨.Prod'jump_statement'1, 0, lookahead_set_196⟩,
   ⟨.Prod'jump_statement'2, 0, lookahead_set_196⟩,
   ⟨.Prod'jump_statement'3, 0, lookahead_set_196⟩,
   ⟨.Prod'jump_statement'4, 0, lookahead_set_196⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'0, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'1, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'2, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_safe_'0, 0, lookahead_set_197⟩,
   ⟨.Prod'labeled_statement_statement_safe_'1, 0, lookahead_set_197⟩,
   ⟨.Prod'labeled_statement_statement_safe_'2, 0, lookahead_set_197⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_155⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_155⟩,
   ⟨.Prod'logical_OR_expression'0, 0, lookahead_set_156⟩,
   ⟨.Prod'logical_OR_expression'1, 0, lookahead_set_156⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_150⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_190⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_157⟩,
   ⟨.Prod'selection_statement_dangerous'0, 0, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_dangerous'1, 0, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_dangerous'1, 6, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_dangerous'2, 0, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_safe'0, 0, lookahead_set_197⟩,
   ⟨.Prod'selection_statement_safe'0, 6, lookahead_set_197⟩,
   ⟨.Prod'selection_statement_safe'1, 0, lookahead_set_197⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_158⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_158⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_158⟩,
   ⟨.Prod'statement_dangerous'0, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'1, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'2, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'3, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'4, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'5, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'6, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_safe'0, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'1, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'2, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'3, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'4, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'5, 0, lookahead_set_197⟩,
   ⟨.Prod'statement_safe'6, 0, lookahead_set_197⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_639`. -/
def items_of_state_639 : List (Item grammar) :=
  [⟨.Prod'selection_statement_safe'0, 7, lookahead_set_197⟩]

/-- Coq `items_of_state_640`. -/
def items_of_state_640 : List (Item grammar) :=
  [⟨.Prod'selection_statement_dangerous'1, 7, lookahead_set_194⟩]

/-- Coq `items_of_state_641`. -/
def items_of_state_641 : List (Item grammar) :=
  [⟨.Prod'selection_statement_dangerous'0, 5, lookahead_set_194⟩]

/-- Coq `items_of_state_642`. -/
def items_of_state_642 : List (Item grammar) :=
  [⟨.Prod'labeled_statement_statement_safe_'0, 3, lookahead_set_197⟩]

/-- Coq `items_of_state_643`. -/
def items_of_state_643 : List (Item grammar) :=
  [⟨.Prod'labeled_statement_statement_dangerous_'0, 3, lookahead_set_194⟩]

/-- Coq `items_of_state_644`. -/
def items_of_state_644 : List (Item grammar) :=
  [⟨.Prod'selection_statement_safe'1, 5, lookahead_set_197⟩]

/-- Coq `items_of_state_645`. -/
def items_of_state_645 : List (Item grammar) :=
  [⟨.Prod'selection_statement_dangerous'2, 5, lookahead_set_194⟩]

/-- Coq `items_of_state_646`. -/
def items_of_state_646 : List (Item grammar) :=
  [⟨.Prod'iteration_statement_statement_safe_'0, 5, lookahead_set_197⟩]

/-- Coq `items_of_state_647`. -/
def items_of_state_647 : List (Item grammar) :=
  [⟨.Prod'iteration_statement_statement_dangerous_'0, 5, lookahead_set_194⟩]

/-- Coq `items_of_state_648`. -/
def items_of_state_648 : List (Item grammar) :=
  [⟨.Prod'selection_statement_dangerous'1, 5, lookahead_set_194⟩]

/-- Coq `items_of_state_649`. -/
def items_of_state_649 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_148⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_148⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_149⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_149⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_149⟩,
   ⟨.Prod'asm_statement'0, 0, lookahead_set_194⟩,
   ⟨.Prod'assignment_expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'assignment_expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_150⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_150⟩,
   ⟨.Prod'compound_statement'0, 0, lookahead_set_194⟩,
   ⟨.Prod'compound_statement'1, 0, lookahead_set_194⟩,
   ⟨.Prod'conditional_expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'conditional_expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_151⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_151⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_151⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_152⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_152⟩,
   ⟨.Prod'expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'expression_statement'0, 0, lookahead_set_194⟩,
   ⟨.Prod'expression_statement'1, 0, lookahead_set_194⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_190⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_154⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_154⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'0, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'1, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'2, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'3, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'4, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'5, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'6, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'7, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'8, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'9, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'10, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'11, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'12, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'13, 0, lookahead_set_194⟩,
   ⟨.Prod'jump_statement'0, 0, lookahead_set_194⟩,
   ⟨.Prod'jump_statement'1, 0, lookahead_set_194⟩,
   ⟨.Prod'jump_statement'2, 0, lookahead_set_194⟩,
   ⟨.Prod'jump_statement'3, 0, lookahead_set_194⟩,
   ⟨.Prod'jump_statement'4, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'0, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'1, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'2, 0, lookahead_set_194⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_155⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_155⟩,
   ⟨.Prod'logical_OR_expression'0, 0, lookahead_set_156⟩,
   ⟨.Prod'logical_OR_expression'1, 0, lookahead_set_156⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_150⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_190⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_157⟩,
   ⟨.Prod'selection_statement_dangerous'0, 0, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_dangerous'1, 0, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_dangerous'1, 6, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_dangerous'2, 0, lookahead_set_194⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_158⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_158⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_158⟩,
   ⟨.Prod'statement_dangerous'0, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'1, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'2, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'3, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'4, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'5, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'6, 0, lookahead_set_194⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_650`. -/
def items_of_state_650 : List (Item grammar) :=
  [⟨.Prod'compound_statement'1, 2, lookahead_set_195⟩]

/-- Coq `items_of_state_651`. -/
def items_of_state_651 : List (Item grammar) :=
  [⟨.Prod'block_item'2, 1, lookahead_set_194⟩]

/-- Coq `items_of_state_652`. -/
def items_of_state_652 : List (Item grammar) :=
  [⟨.Prod'block_item'1, 1, lookahead_set_194⟩]

/-- Coq `items_of_state_653`. -/
def items_of_state_653 : List (Item grammar) :=
  [⟨.Prod'block_item'0, 1, lookahead_set_194⟩]

/-- Coq `items_of_state_654`. -/
def items_of_state_654 : List (Item grammar) :=
  [⟨.Prod'AND_expression'0, 0, lookahead_set_148⟩,
   ⟨.Prod'AND_expression'1, 0, lookahead_set_148⟩,
   ⟨.Prod'additive_expression'0, 0, lookahead_set_149⟩,
   ⟨.Prod'additive_expression'1, 0, lookahead_set_149⟩,
   ⟨.Prod'additive_expression'2, 0, lookahead_set_149⟩,
   ⟨.Prod'asm_statement'0, 0, lookahead_set_194⟩,
   ⟨.Prod'assignment_expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'assignment_expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'attribute_specifier'0, 0, lookahead_set_1⟩,
   ⟨.Prod'attribute_specifier'1, 0, lookahead_set_1⟩,
   ⟨.Prod'attribute_specifier'2, 0, lookahead_set_1⟩,
   ⟨.Prod'attribute_specifier'3, 0, lookahead_set_1⟩,
   ⟨.Prod'block_item'0, 0, lookahead_set_194⟩,
   ⟨.Prod'block_item'1, 0, lookahead_set_194⟩,
   ⟨.Prod'block_item'2, 0, lookahead_set_194⟩,
   ⟨.Prod'block_item_list'1, 1, lookahead_set_194⟩,
   ⟨.Prod'cast_expression'0, 0, lookahead_set_150⟩,
   ⟨.Prod'cast_expression'1, 0, lookahead_set_150⟩,
   ⟨.Prod'compound_statement'0, 0, lookahead_set_194⟩,
   ⟨.Prod'compound_statement'0, 2, lookahead_set_195⟩,
   ⟨.Prod'compound_statement'1, 0, lookahead_set_194⟩,
   ⟨.Prod'conditional_expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'conditional_expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'declaration'0, 0, lookahead_set_194⟩,
   ⟨.Prod'declaration'1, 0, lookahead_set_194⟩,
   ⟨.Prod'declaration'2, 0, lookahead_set_194⟩,
   ⟨.Prod'declaration_specifiers'0, 0, lookahead_set_3⟩,
   ⟨.Prod'declaration_specifiers'1, 0, lookahead_set_3⟩,
   ⟨.Prod'declaration_specifiers'2, 0, lookahead_set_3⟩,
   ⟨.Prod'declaration_specifiers'3, 0, lookahead_set_3⟩,
   ⟨.Prod'declaration_specifiers'4, 0, lookahead_set_3⟩,
   ⟨.Prod'enum_specifier'0, 0, lookahead_set_4⟩,
   ⟨.Prod'enum_specifier'1, 0, lookahead_set_4⟩,
   ⟨.Prod'enum_specifier'2, 0, lookahead_set_4⟩,
   ⟨.Prod'enum_specifier'3, 0, lookahead_set_4⟩,
   ⟨.Prod'enum_specifier'4, 0, lookahead_set_4⟩,
   ⟨.Prod'equality_expression'0, 0, lookahead_set_151⟩,
   ⟨.Prod'equality_expression'1, 0, lookahead_set_151⟩,
   ⟨.Prod'equality_expression'2, 0, lookahead_set_151⟩,
   ⟨.Prod'exclusive_OR_expression'0, 0, lookahead_set_152⟩,
   ⟨.Prod'exclusive_OR_expression'1, 0, lookahead_set_152⟩,
   ⟨.Prod'expression'0, 0, lookahead_set_109⟩,
   ⟨.Prod'expression'1, 0, lookahead_set_109⟩,
   ⟨.Prod'expression_statement'0, 0, lookahead_set_194⟩,
   ⟨.Prod'expression_statement'1, 0, lookahead_set_194⟩,
   ⟨.Prod'function_specifier'0, 0, lookahead_set_1⟩,
   ⟨.Prod'function_specifier'1, 0, lookahead_set_1⟩,
   ⟨.Prod'generic_selection'0, 0, lookahead_set_190⟩,
   ⟨.Prod'inclusive_OR_expression'0, 0, lookahead_set_154⟩,
   ⟨.Prod'inclusive_OR_expression'1, 0, lookahead_set_154⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'0, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'1, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'2, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'3, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'4, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'5, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'6, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'7, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'8, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'9, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'10, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'11, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'12, 0, lookahead_set_194⟩,
   ⟨.Prod'iteration_statement_statement_dangerous_'13, 0, lookahead_set_194⟩,
   ⟨.Prod'jump_statement'0, 0, lookahead_set_194⟩,
   ⟨.Prod'jump_statement'1, 0, lookahead_set_194⟩,
   ⟨.Prod'jump_statement'2, 0, lookahead_set_194⟩,
   ⟨.Prod'jump_statement'3, 0, lookahead_set_194⟩,
   ⟨.Prod'jump_statement'4, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'0, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'1, 0, lookahead_set_194⟩,
   ⟨.Prod'labeled_statement_statement_dangerous_'2, 0, lookahead_set_194⟩,
   ⟨.Prod'logical_AND_expression'0, 0, lookahead_set_155⟩,
   ⟨.Prod'logical_AND_expression'1, 0, lookahead_set_155⟩,
   ⟨.Prod'logical_OR_expression'0, 0, lookahead_set_156⟩,
   ⟨.Prod'logical_OR_expression'1, 0, lookahead_set_156⟩,
   ⟨.Prod'multiplicative_expression'0, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'1, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'2, 0, lookahead_set_150⟩,
   ⟨.Prod'multiplicative_expression'3, 0, lookahead_set_150⟩,
   ⟨.Prod'postfix_expression'0, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'1, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'2, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'3, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'4, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'5, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'6, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'7, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'8, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'9, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'10, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'11, 0, lookahead_set_190⟩,
   ⟨.Prod'postfix_expression'12, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'0, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'1, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'2, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'3, 0, lookahead_set_190⟩,
   ⟨.Prod'primary_expression'4, 0, lookahead_set_190⟩,
   ⟨.Prod'relational_expression'0, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'1, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'2, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'3, 0, lookahead_set_157⟩,
   ⟨.Prod'relational_expression'4, 0, lookahead_set_157⟩,
   ⟨.Prod'selection_statement_dangerous'0, 0, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_dangerous'1, 0, lookahead_set_194⟩,
   ⟨.Prod'selection_statement_dangerous'2, 0, lookahead_set_194⟩,
   ⟨.Prod'shift_expression'0, 0, lookahead_set_158⟩,
   ⟨.Prod'shift_expression'1, 0, lookahead_set_158⟩,
   ⟨.Prod'shift_expression'2, 0, lookahead_set_158⟩,
   ⟨.Prod'statement_dangerous'0, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'1, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'2, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'3, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'4, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'5, 0, lookahead_set_194⟩,
   ⟨.Prod'statement_dangerous'6, 0, lookahead_set_194⟩,
   ⟨.Prod'static_assert_declaration'0, 0, lookahead_set_194⟩,
   ⟨.Prod'storage_class_specifier'0, 0, lookahead_set_1⟩,
   ⟨.Prod'storage_class_specifier'1, 0, lookahead_set_1⟩,
   ⟨.Prod'storage_class_specifier'2, 0, lookahead_set_1⟩,
   ⟨.Prod'storage_class_specifier'3, 0, lookahead_set_1⟩,
   ⟨.Prod'storage_class_specifier'4, 0, lookahead_set_1⟩,
   ⟨.Prod'struct_or_union'0, 0, lookahead_set_5⟩,
   ⟨.Prod'struct_or_union'1, 0, lookahead_set_5⟩,
   ⟨.Prod'struct_or_union_specifier'0, 0, lookahead_set_4⟩,
   ⟨.Prod'struct_or_union_specifier'1, 0, lookahead_set_4⟩,
   ⟨.Prod'struct_or_union_specifier'2, 0, lookahead_set_4⟩,
   ⟨.Prod'type_qualifier_noattr'0, 0, lookahead_set_1⟩,
   ⟨.Prod'type_qualifier_noattr'1, 0, lookahead_set_1⟩,
   ⟨.Prod'type_qualifier_noattr'2, 0, lookahead_set_1⟩,
   ⟨.Prod'type_specifier'0, 0, lookahead_set_4⟩,
   ⟨.Prod'type_specifier'1, 0, lookahead_set_4⟩,
   ⟨.Prod'type_specifier'2, 0, lookahead_set_4⟩,
   ⟨.Prod'type_specifier'3, 0, lookahead_set_4⟩,
   ⟨.Prod'type_specifier'4, 0, lookahead_set_4⟩,
   ⟨.Prod'type_specifier'5, 0, lookahead_set_4⟩,
   ⟨.Prod'type_specifier'6, 0, lookahead_set_4⟩,
   ⟨.Prod'type_specifier'7, 0, lookahead_set_4⟩,
   ⟨.Prod'type_specifier'8, 0, lookahead_set_4⟩,
   ⟨.Prod'type_specifier'9, 0, lookahead_set_4⟩,
   ⟨.Prod'type_specifier'10, 0, lookahead_set_4⟩,
   ⟨.Prod'type_specifier'11, 0, lookahead_set_4⟩,
   ⟨.Prod'type_specifier'12, 0, lookahead_set_4⟩,
   ⟨.Prod'type_specifier'13, 0, lookahead_set_4⟩,
   ⟨.Prod'unary_expression'0, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'1, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'2, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'3, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'4, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'5, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_expression'6, 0, lookahead_set_191⟩,
   ⟨.Prod'unary_operator'0, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'1, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'2, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'3, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'4, 0, lookahead_set_23⟩,
   ⟨.Prod'unary_operator'5, 0, lookahead_set_23⟩]

/-- Coq `items_of_state_655`. -/
def items_of_state_655 : List (Item grammar) :=
  [⟨.Prod'compound_statement'0, 3, lookahead_set_195⟩]

/-- Coq `items_of_state_656`. -/
def items_of_state_656 : List (Item grammar) :=
  [⟨.Prod'block_item_list'1, 2, lookahead_set_194⟩]

/-- Coq `items_of_state_657`. -/
def items_of_state_657 : List (Item grammar) :=
  [⟨.Prod'block_item_list'0, 1, lookahead_set_194⟩]

/-- Coq `items_of_state_658`. -/
def items_of_state_658 : List (Item grammar) :=
  [⟨.Prod'declaration_list'1, 2, lookahead_set_193⟩]

/-- Coq `items_of_state_659`. -/
def items_of_state_659 : List (Item grammar) :=
  [⟨.Prod'function_definition'0, 4, lookahead_set_2⟩]

/-- Coq `items_of_state_660`. -/
def items_of_state_660 : List (Item grammar) :=
  [⟨.Prod'declaration_list'0, 1, lookahead_set_193⟩]

/-- Coq `items_of_state_661`. -/
def items_of_state_661 : List (Item grammar) :=
  [⟨.Prod'attribute_specifier'0, 0, lookahead_set_192⟩,
   ⟨.Prod'attribute_specifier'1, 0, lookahead_set_192⟩,
   ⟨.Prod'attribute_specifier'2, 0, lookahead_set_192⟩,
   ⟨.Prod'attribute_specifier'3, 0, lookahead_set_192⟩,
   ⟨.Prod'attribute_specifier_list'0, 0, lookahead_set_184⟩,
   ⟨.Prod'attribute_specifier_list'1, 0, lookahead_set_184⟩,
   ⟨.Prod'attribute_specifier_list'1, 1, lookahead_set_184⟩,
   ⟨.Prod'declaration_specifiers'0, 0, lookahead_set_3⟩,
   ⟨.Prod'declaration_specifiers'1, 0, lookahead_set_3⟩,
   ⟨.Prod'declaration_specifiers'2, 0, lookahead_set_3⟩,
   ⟨.Prod'declaration_specifiers'3, 0, lookahead_set_3⟩,
   ⟨.Prod'declaration_specifiers'3, 1, lookahead_set_3⟩,
   ⟨.Prod'declaration_specifiers'4, 0, lookahead_set_3⟩,
   ⟨.Prod'enum_specifier'0, 0, lookahead_set_4⟩,
   ⟨.Prod'enum_specifier'1, 0, lookahead_set_4⟩,
   ⟨.Prod'enum_specifier'2, 0, lookahead_set_4⟩,
   ⟨.Prod'enum_specifier'3, 0, lookahead_set_4⟩,
   ⟨.Prod'enum_specifier'4, 0, lookahead_set_4⟩,
   ⟨.Prod'function_specifier'0, 0, lookahead_set_1⟩,
   ⟨.Prod'function_specifier'1, 0, lookahead_set_1⟩,
   ⟨.Prod'storage_class_specifier'0, 0, lookahead_set_1⟩,
   ⟨.Prod'storage_class_specifier'1, 0, lookahead_set_1⟩,
   ⟨.Prod'storage_class_specifier'2, 0, lookahead_set_1⟩,
   ⟨.Prod'storage_class_specifier'3, 0, lookahead_set_1⟩,
   ⟨.Prod'storage_class_specifier'4, 0, lookahead_set_1⟩,
   ⟨.Prod'struct_or_union'0, 0, lookahead_set_5⟩,
   ⟨.Prod'struct_or_union'1, 0, lookahead_set_5⟩,
   ⟨.Prod'struct_or_union_specifier'0, 0, lookahead_set_4⟩,
   ⟨.Prod'struct_or_union_specifier'1, 0, lookahead_set_4⟩,
   ⟨.Prod'struct_or_union_specifier'2, 0, lookahead_set_4⟩,
   ⟨.Prod'type_qualifier_noattr'0, 0, lookahead_set_1⟩,
   ⟨.Prod'type_qualifier_noattr'1, 0, lookahead_set_1⟩,
   ⟨.Prod'type_qualifier_noattr'2, 0, lookahead_set_1⟩,
   ⟨.Prod'type_specifier'0, 0, lookahead_set_4⟩,
   ⟨.Prod'type_specifier'1, 0, lookahead_set_4⟩,
   ⟨.Prod'type_specifier'2, 0, lookahead_set_4⟩,
   ⟨.Prod'type_specifier'3, 0, lookahead_set_4⟩,
   ⟨.Prod'type_specifier'4, 0, lookahead_set_4⟩,
   ⟨.Prod'type_specifier'5, 0, lookahead_set_4⟩,
   ⟨.Prod'type_specifier'6, 0, lookahead_set_4⟩,
   ⟨.Prod'type_specifier'7, 0, lookahead_set_4⟩,
   ⟨.Prod'type_specifier'8, 0, lookahead_set_4⟩,
   ⟨.Prod'type_specifier'9, 0, lookahead_set_4⟩,
   ⟨.Prod'type_specifier'10, 0, lookahead_set_4⟩,
   ⟨.Prod'type_specifier'11, 0, lookahead_set_4⟩,
   ⟨.Prod'type_specifier'12, 0, lookahead_set_4⟩,
   ⟨.Prod'type_specifier'13, 0, lookahead_set_4⟩]

/-- Coq `items_of_state_662`. -/
def items_of_state_662 : List (Item grammar) :=
  [⟨.Prod'compound_statement'0, 0, lookahead_set_2⟩,
   ⟨.Prod'compound_statement'1, 0, lookahead_set_2⟩,
   ⟨.Prod'function_definition'1, 2, lookahead_set_2⟩,
   ⟨.Prod'init_declarator'0, 1, lookahead_set_109⟩,
   ⟨.Prod'init_declarator'1, 1, lookahead_set_109⟩]

/-- Coq `items_of_state_663`. -/
def items_of_state_663 : List (Item grammar) :=
  [⟨.Prod'function_definition'1, 3, lookahead_set_2⟩]

/-- Coq `items_of_state_664`. -/
def items_of_state_664 : List (Item grammar) :=
  [⟨.Prod'external_declaration'1, 1, lookahead_set_2⟩]

/-- Coq `items_of_state_665`. -/
def items_of_state_665 : List (Item grammar) :=
  [⟨.Prod'translation_unit'0, 1, lookahead_set_2⟩]

/-- Coq `items_of_state` on non-initial states, keyed by state index. -/
def items_of_state_aux (n : Nat) : List (Item grammar) :=
  if n < 332 then
    if n < 166 then
      if n < 83 then
        if n < 41 then
          if n < 20 then
            if n < 10 then
              if n < 5 then
                if n < 2 then
                  if n < 1 then
                    items_of_state_665
                  else
                    items_of_state_664
                else
                  if n < 3 then
                    items_of_state_663
                  else
                    if n < 4 then
                      items_of_state_662
                    else
                      items_of_state_661
              else
                if n < 7 then
                  if n < 6 then
                    items_of_state_660
                  else
                    items_of_state_659
                else
                  if n < 8 then
                    items_of_state_658
                  else
                    if n < 9 then
                      items_of_state_657
                    else
                      items_of_state_656
            else
              if n < 15 then
                if n < 12 then
                  if n < 11 then
                    items_of_state_655
                  else
                    items_of_state_654
                else
                  if n < 13 then
                    items_of_state_653
                  else
                    if n < 14 then
                      items_of_state_652
                    else
                      items_of_state_651
              else
                if n < 17 then
                  if n < 16 then
                    items_of_state_650
                  else
                    items_of_state_649
                else
                  if n < 18 then
                    items_of_state_648
                  else
                    if n < 19 then
                      items_of_state_647
                    else
                      items_of_state_646
          else
            if n < 30 then
              if n < 25 then
                if n < 22 then
                  if n < 21 then
                    items_of_state_645
                  else
                    items_of_state_644
                else
                  if n < 23 then
                    items_of_state_643
                  else
                    if n < 24 then
                      items_of_state_642
                    else
                      items_of_state_641
              else
                if n < 27 then
                  if n < 26 then
                    items_of_state_640
                  else
                    items_of_state_639
                else
                  if n < 28 then
                    items_of_state_638
                  else
                    if n < 29 then
                      items_of_state_637
                    else
                      items_of_state_636
            else
              if n < 35 then
                if n < 32 then
                  if n < 31 then
                    items_of_state_635
                  else
                    items_of_state_634
                else
                  if n < 33 then
                    items_of_state_633
                  else
                    if n < 34 then
                      items_of_state_632
                    else
                      items_of_state_631
              else
                if n < 38 then
                  if n < 36 then
                    items_of_state_630
                  else
                    if n < 37 then
                      items_of_state_629
                    else
                      items_of_state_628
                else
                  if n < 39 then
                    items_of_state_627
                  else
                    if n < 40 then
                      items_of_state_626
                    else
                      items_of_state_625
        else
          if n < 62 then
            if n < 51 then
              if n < 46 then
                if n < 43 then
                  if n < 42 then
                    items_of_state_624
                  else
                    items_of_state_623
                else
                  if n < 44 then
                    items_of_state_622
                  else
                    if n < 45 then
                      items_of_state_621
                    else
                      items_of_state_620
              else
                if n < 48 then
                  if n < 47 then
                    items_of_state_619
                  else
                    items_of_state_618
                else
                  if n < 49 then
                    items_of_state_617
                  else
                    if n < 50 then
                      items_of_state_616
                    else
                      items_of_state_615
            else
              if n < 56 then
                if n < 53 then
                  if n < 52 then
                    items_of_state_614
                  else
                    items_of_state_613
                else
                  if n < 54 then
                    items_of_state_612
                  else
                    if n < 55 then
                      items_of_state_611
                    else
                      items_of_state_610
              else
                if n < 59 then
                  if n < 57 then
                    items_of_state_609
                  else
                    if n < 58 then
                      items_of_state_608
                    else
                      items_of_state_607
                else
                  if n < 60 then
                    items_of_state_606
                  else
                    if n < 61 then
                      items_of_state_605
                    else
                      items_of_state_604
          else
            if n < 72 then
              if n < 67 then
                if n < 64 then
                  if n < 63 then
                    items_of_state_603
                  else
                    items_of_state_602
                else
                  if n < 65 then
                    items_of_state_601
                  else
                    if n < 66 then
                      items_of_state_600
                    else
                      items_of_state_599
              else
                if n < 69 then
                  if n < 68 then
                    items_of_state_598
                  else
                    items_of_state_597
                else
                  if n < 70 then
                    items_of_state_596
                  else
                    if n < 71 then
                      items_of_state_595
                    else
                      items_of_state_594
            else
              if n < 77 then
                if n < 74 then
                  if n < 73 then
                    items_of_state_593
                  else
                    items_of_state_592
                else
                  if n < 75 then
                    items_of_state_591
                  else
                    if n < 76 then
                      items_of_state_590
                    else
                      items_of_state_589
              else
                if n < 80 then
                  if n < 78 then
                    items_of_state_588
                  else
                    if n < 79 then
                      items_of_state_587
                    else
                      items_of_state_586
                else
                  if n < 81 then
                    items_of_state_585
                  else
                    if n < 82 then
                      items_of_state_584
                    else
                      items_of_state_583
      else
        if n < 124 then
          if n < 103 then
            if n < 93 then
              if n < 88 then
                if n < 85 then
                  if n < 84 then
                    items_of_state_582
                  else
                    items_of_state_581
                else
                  if n < 86 then
                    items_of_state_580
                  else
                    if n < 87 then
                      items_of_state_579
                    else
                      items_of_state_578
              else
                if n < 90 then
                  if n < 89 then
                    items_of_state_577
                  else
                    items_of_state_576
                else
                  if n < 91 then
                    items_of_state_575
                  else
                    if n < 92 then
                      items_of_state_574
                    else
                      items_of_state_573
            else
              if n < 98 then
                if n < 95 then
                  if n < 94 then
                    items_of_state_572
                  else
                    items_of_state_571
                else
                  if n < 96 then
                    items_of_state_570
                  else
                    if n < 97 then
                      items_of_state_569
                    else
                      items_of_state_568
              else
                if n < 100 then
                  if n < 99 then
                    items_of_state_567
                  else
                    items_of_state_566
                else
                  if n < 101 then
                    items_of_state_565
                  else
                    if n < 102 then
                      items_of_state_564
                    else
                      items_of_state_563
          else
            if n < 113 then
              if n < 108 then
                if n < 105 then
                  if n < 104 then
                    items_of_state_562
                  else
                    items_of_state_561
                else
                  if n < 106 then
                    items_of_state_560
                  else
                    if n < 107 then
                      items_of_state_559
                    else
                      items_of_state_558
              else
                if n < 110 then
                  if n < 109 then
                    items_of_state_557
                  else
                    items_of_state_556
                else
                  if n < 111 then
                    items_of_state_555
                  else
                    if n < 112 then
                      items_of_state_554
                    else
                      items_of_state_553
            else
              if n < 118 then
                if n < 115 then
                  if n < 114 then
                    items_of_state_552
                  else
                    items_of_state_551
                else
                  if n < 116 then
                    items_of_state_550
                  else
                    if n < 117 then
                      items_of_state_549
                    else
                      items_of_state_548
              else
                if n < 121 then
                  if n < 119 then
                    items_of_state_547
                  else
                    if n < 120 then
                      items_of_state_546
                    else
                      items_of_state_545
                else
                  if n < 122 then
                    items_of_state_544
                  else
                    if n < 123 then
                      items_of_state_543
                    else
                      items_of_state_542
        else
          if n < 145 then
            if n < 134 then
              if n < 129 then
                if n < 126 then
                  if n < 125 then
                    items_of_state_541
                  else
                    items_of_state_540
                else
                  if n < 127 then
                    items_of_state_539
                  else
                    if n < 128 then
                      items_of_state_538
                    else
                      items_of_state_537
              else
                if n < 131 then
                  if n < 130 then
                    items_of_state_536
                  else
                    items_of_state_535
                else
                  if n < 132 then
                    items_of_state_534
                  else
                    if n < 133 then
                      items_of_state_533
                    else
                      items_of_state_532
            else
              if n < 139 then
                if n < 136 then
                  if n < 135 then
                    items_of_state_531
                  else
                    items_of_state_530
                else
                  if n < 137 then
                    items_of_state_529
                  else
                    if n < 138 then
                      items_of_state_528
                    else
                      items_of_state_527
              else
                if n < 142 then
                  if n < 140 then
                    items_of_state_526
                  else
                    if n < 141 then
                      items_of_state_525
                    else
                      items_of_state_524
                else
                  if n < 143 then
                    items_of_state_523
                  else
                    if n < 144 then
                      items_of_state_522
                    else
                      items_of_state_521
          else
            if n < 155 then
              if n < 150 then
                if n < 147 then
                  if n < 146 then
                    items_of_state_520
                  else
                    items_of_state_519
                else
                  if n < 148 then
                    items_of_state_518
                  else
                    if n < 149 then
                      items_of_state_517
                    else
                      items_of_state_516
              else
                if n < 152 then
                  if n < 151 then
                    items_of_state_515
                  else
                    items_of_state_514
                else
                  if n < 153 then
                    items_of_state_513
                  else
                    if n < 154 then
                      items_of_state_512
                    else
                      items_of_state_511
            else
              if n < 160 then
                if n < 157 then
                  if n < 156 then
                    items_of_state_510
                  else
                    items_of_state_509
                else
                  if n < 158 then
                    items_of_state_508
                  else
                    if n < 159 then
                      items_of_state_507
                    else
                      items_of_state_506
              else
                if n < 163 then
                  if n < 161 then
                    items_of_state_505
                  else
                    if n < 162 then
                      items_of_state_504
                    else
                      items_of_state_503
                else
                  if n < 164 then
                    items_of_state_502
                  else
                    if n < 165 then
                      items_of_state_501
                    else
                      items_of_state_500
    else
      if n < 249 then
        if n < 207 then
          if n < 186 then
            if n < 176 then
              if n < 171 then
                if n < 168 then
                  if n < 167 then
                    items_of_state_499
                  else
                    items_of_state_498
                else
                  if n < 169 then
                    items_of_state_497
                  else
                    if n < 170 then
                      items_of_state_496
                    else
                      items_of_state_495
              else
                if n < 173 then
                  if n < 172 then
                    items_of_state_494
                  else
                    items_of_state_493
                else
                  if n < 174 then
                    items_of_state_492
                  else
                    if n < 175 then
                      items_of_state_491
                    else
                      items_of_state_490
            else
              if n < 181 then
                if n < 178 then
                  if n < 177 then
                    items_of_state_489
                  else
                    items_of_state_488
                else
                  if n < 179 then
                    items_of_state_487
                  else
                    if n < 180 then
                      items_of_state_486
                    else
                      items_of_state_485
              else
                if n < 183 then
                  if n < 182 then
                    items_of_state_484
                  else
                    items_of_state_483
                else
                  if n < 184 then
                    items_of_state_482
                  else
                    if n < 185 then
                      items_of_state_481
                    else
                      items_of_state_480
          else
            if n < 196 then
              if n < 191 then
                if n < 188 then
                  if n < 187 then
                    items_of_state_479
                  else
                    items_of_state_478
                else
                  if n < 189 then
                    items_of_state_477
                  else
                    if n < 190 then
                      items_of_state_476
                    else
                      items_of_state_475
              else
                if n < 193 then
                  if n < 192 then
                    items_of_state_474
                  else
                    items_of_state_473
                else
                  if n < 194 then
                    items_of_state_472
                  else
                    if n < 195 then
                      items_of_state_471
                    else
                      items_of_state_470
            else
              if n < 201 then
                if n < 198 then
                  if n < 197 then
                    items_of_state_469
                  else
                    items_of_state_468
                else
                  if n < 199 then
                    items_of_state_467
                  else
                    if n < 200 then
                      items_of_state_466
                    else
                      items_of_state_465
              else
                if n < 204 then
                  if n < 202 then
                    items_of_state_464
                  else
                    if n < 203 then
                      items_of_state_463
                    else
                      items_of_state_462
                else
                  if n < 205 then
                    items_of_state_461
                  else
                    if n < 206 then
                      items_of_state_460
                    else
                      items_of_state_459
        else
          if n < 228 then
            if n < 217 then
              if n < 212 then
                if n < 209 then
                  if n < 208 then
                    items_of_state_458
                  else
                    items_of_state_457
                else
                  if n < 210 then
                    items_of_state_456
                  else
                    if n < 211 then
                      items_of_state_455
                    else
                      items_of_state_454
              else
                if n < 214 then
                  if n < 213 then
                    items_of_state_453
                  else
                    items_of_state_452
                else
                  if n < 215 then
                    items_of_state_451
                  else
                    if n < 216 then
                      items_of_state_450
                    else
                      items_of_state_449
            else
              if n < 222 then
                if n < 219 then
                  if n < 218 then
                    items_of_state_448
                  else
                    items_of_state_447
                else
                  if n < 220 then
                    items_of_state_446
                  else
                    if n < 221 then
                      items_of_state_445
                    else
                      items_of_state_444
              else
                if n < 225 then
                  if n < 223 then
                    items_of_state_443
                  else
                    if n < 224 then
                      items_of_state_442
                    else
                      items_of_state_441
                else
                  if n < 226 then
                    items_of_state_440
                  else
                    if n < 227 then
                      items_of_state_439
                    else
                      items_of_state_438
          else
            if n < 238 then
              if n < 233 then
                if n < 230 then
                  if n < 229 then
                    items_of_state_437
                  else
                    items_of_state_436
                else
                  if n < 231 then
                    items_of_state_435
                  else
                    if n < 232 then
                      items_of_state_434
                    else
                      items_of_state_433
              else
                if n < 235 then
                  if n < 234 then
                    items_of_state_432
                  else
                    items_of_state_431
                else
                  if n < 236 then
                    items_of_state_430
                  else
                    if n < 237 then
                      items_of_state_429
                    else
                      items_of_state_428
            else
              if n < 243 then
                if n < 240 then
                  if n < 239 then
                    items_of_state_427
                  else
                    items_of_state_426
                else
                  if n < 241 then
                    items_of_state_425
                  else
                    if n < 242 then
                      items_of_state_424
                    else
                      items_of_state_423
              else
                if n < 246 then
                  if n < 244 then
                    items_of_state_422
                  else
                    if n < 245 then
                      items_of_state_421
                    else
                      items_of_state_420
                else
                  if n < 247 then
                    items_of_state_419
                  else
                    if n < 248 then
                      items_of_state_418
                    else
                      items_of_state_417
      else
        if n < 290 then
          if n < 269 then
            if n < 259 then
              if n < 254 then
                if n < 251 then
                  if n < 250 then
                    items_of_state_416
                  else
                    items_of_state_415
                else
                  if n < 252 then
                    items_of_state_414
                  else
                    if n < 253 then
                      items_of_state_413
                    else
                      items_of_state_412
              else
                if n < 256 then
                  if n < 255 then
                    items_of_state_411
                  else
                    items_of_state_409
                else
                  if n < 257 then
                    items_of_state_408
                  else
                    if n < 258 then
                      items_of_state_407
                    else
                      items_of_state_406
            else
              if n < 264 then
                if n < 261 then
                  if n < 260 then
                    items_of_state_405
                  else
                    items_of_state_404
                else
                  if n < 262 then
                    items_of_state_403
                  else
                    if n < 263 then
                      items_of_state_402
                    else
                      items_of_state_401
              else
                if n < 266 then
                  if n < 265 then
                    items_of_state_400
                  else
                    items_of_state_399
                else
                  if n < 267 then
                    items_of_state_398
                  else
                    if n < 268 then
                      items_of_state_397
                    else
                      items_of_state_396
          else
            if n < 279 then
              if n < 274 then
                if n < 271 then
                  if n < 270 then
                    items_of_state_395
                  else
                    items_of_state_394
                else
                  if n < 272 then
                    items_of_state_393
                  else
                    if n < 273 then
                      items_of_state_392
                    else
                      items_of_state_391
              else
                if n < 276 then
                  if n < 275 then
                    items_of_state_390
                  else
                    items_of_state_389
                else
                  if n < 277 then
                    items_of_state_388
                  else
                    if n < 278 then
                      items_of_state_387
                    else
                      items_of_state_386
            else
              if n < 284 then
                if n < 281 then
                  if n < 280 then
                    items_of_state_385
                  else
                    items_of_state_384
                else
                  if n < 282 then
                    items_of_state_383
                  else
                    if n < 283 then
                      items_of_state_382
                    else
                      items_of_state_381
              else
                if n < 287 then
                  if n < 285 then
                    items_of_state_380
                  else
                    if n < 286 then
                      items_of_state_379
                    else
                      items_of_state_378
                else
                  if n < 288 then
                    items_of_state_377
                  else
                    if n < 289 then
                      items_of_state_376
                    else
                      items_of_state_375
        else
          if n < 311 then
            if n < 300 then
              if n < 295 then
                if n < 292 then
                  if n < 291 then
                    items_of_state_374
                  else
                    items_of_state_373
                else
                  if n < 293 then
                    items_of_state_372
                  else
                    if n < 294 then
                      items_of_state_371
                    else
                      items_of_state_370
              else
                if n < 297 then
                  if n < 296 then
                    items_of_state_369
                  else
                    items_of_state_368
                else
                  if n < 298 then
                    items_of_state_367
                  else
                    if n < 299 then
                      items_of_state_366
                    else
                      items_of_state_365
            else
              if n < 305 then
                if n < 302 then
                  if n < 301 then
                    items_of_state_364
                  else
                    items_of_state_363
                else
                  if n < 303 then
                    items_of_state_362
                  else
                    if n < 304 then
                      items_of_state_361
                    else
                      items_of_state_360
              else
                if n < 308 then
                  if n < 306 then
                    items_of_state_359
                  else
                    if n < 307 then
                      items_of_state_358
                    else
                      items_of_state_357
                else
                  if n < 309 then
                    items_of_state_356
                  else
                    if n < 310 then
                      items_of_state_355
                    else
                      items_of_state_354
          else
            if n < 321 then
              if n < 316 then
                if n < 313 then
                  if n < 312 then
                    items_of_state_353
                  else
                    items_of_state_352
                else
                  if n < 314 then
                    items_of_state_351
                  else
                    if n < 315 then
                      items_of_state_350
                    else
                      items_of_state_349
              else
                if n < 318 then
                  if n < 317 then
                    items_of_state_348
                  else
                    items_of_state_347
                else
                  if n < 319 then
                    items_of_state_346
                  else
                    if n < 320 then
                      items_of_state_345
                    else
                      items_of_state_344
            else
              if n < 326 then
                if n < 323 then
                  if n < 322 then
                    items_of_state_343
                  else
                    items_of_state_342
                else
                  if n < 324 then
                    items_of_state_341
                  else
                    if n < 325 then
                      items_of_state_340
                    else
                      items_of_state_339
              else
                if n < 329 then
                  if n < 327 then
                    items_of_state_338
                  else
                    if n < 328 then
                      items_of_state_337
                    else
                      items_of_state_336
                else
                  if n < 330 then
                    items_of_state_335
                  else
                    if n < 331 then
                      items_of_state_334
                    else
                      items_of_state_333
  else
    if n < 498 then
      if n < 415 then
        if n < 373 then
          if n < 352 then
            if n < 342 then
              if n < 337 then
                if n < 334 then
                  if n < 333 then
                    items_of_state_332
                  else
                    items_of_state_331
                else
                  if n < 335 then
                    items_of_state_330
                  else
                    if n < 336 then
                      items_of_state_329
                    else
                      items_of_state_328
              else
                if n < 339 then
                  if n < 338 then
                    items_of_state_327
                  else
                    items_of_state_326
                else
                  if n < 340 then
                    items_of_state_325
                  else
                    if n < 341 then
                      items_of_state_324
                    else
                      items_of_state_323
            else
              if n < 347 then
                if n < 344 then
                  if n < 343 then
                    items_of_state_322
                  else
                    items_of_state_321
                else
                  if n < 345 then
                    items_of_state_320
                  else
                    if n < 346 then
                      items_of_state_319
                    else
                      items_of_state_318
              else
                if n < 349 then
                  if n < 348 then
                    items_of_state_317
                  else
                    items_of_state_316
                else
                  if n < 350 then
                    items_of_state_315
                  else
                    if n < 351 then
                      items_of_state_314
                    else
                      items_of_state_313
          else
            if n < 362 then
              if n < 357 then
                if n < 354 then
                  if n < 353 then
                    items_of_state_312
                  else
                    items_of_state_311
                else
                  if n < 355 then
                    items_of_state_310
                  else
                    if n < 356 then
                      items_of_state_309
                    else
                      items_of_state_308
              else
                if n < 359 then
                  if n < 358 then
                    items_of_state_307
                  else
                    items_of_state_306
                else
                  if n < 360 then
                    items_of_state_305
                  else
                    if n < 361 then
                      items_of_state_304
                    else
                      items_of_state_303
            else
              if n < 367 then
                if n < 364 then
                  if n < 363 then
                    items_of_state_302
                  else
                    items_of_state_301
                else
                  if n < 365 then
                    items_of_state_300
                  else
                    if n < 366 then
                      items_of_state_299
                    else
                      items_of_state_298
              else
                if n < 370 then
                  if n < 368 then
                    items_of_state_297
                  else
                    if n < 369 then
                      items_of_state_296
                    else
                      items_of_state_295
                else
                  if n < 371 then
                    items_of_state_294
                  else
                    if n < 372 then
                      items_of_state_293
                    else
                      items_of_state_292
        else
          if n < 394 then
            if n < 383 then
              if n < 378 then
                if n < 375 then
                  if n < 374 then
                    items_of_state_291
                  else
                    items_of_state_290
                else
                  if n < 376 then
                    items_of_state_289
                  else
                    if n < 377 then
                      items_of_state_288
                    else
                      items_of_state_287
              else
                if n < 380 then
                  if n < 379 then
                    items_of_state_286
                  else
                    items_of_state_285
                else
                  if n < 381 then
                    items_of_state_284
                  else
                    if n < 382 then
                      items_of_state_283
                    else
                      items_of_state_282
            else
              if n < 388 then
                if n < 385 then
                  if n < 384 then
                    items_of_state_281
                  else
                    items_of_state_280
                else
                  if n < 386 then
                    items_of_state_279
                  else
                    if n < 387 then
                      items_of_state_278
                    else
                      items_of_state_277
              else
                if n < 391 then
                  if n < 389 then
                    items_of_state_276
                  else
                    if n < 390 then
                      items_of_state_275
                    else
                      items_of_state_274
                else
                  if n < 392 then
                    items_of_state_273
                  else
                    if n < 393 then
                      items_of_state_272
                    else
                      items_of_state_271
          else
            if n < 404 then
              if n < 399 then
                if n < 396 then
                  if n < 395 then
                    items_of_state_270
                  else
                    items_of_state_269
                else
                  if n < 397 then
                    items_of_state_268
                  else
                    if n < 398 then
                      items_of_state_267
                    else
                      items_of_state_266
              else
                if n < 401 then
                  if n < 400 then
                    items_of_state_265
                  else
                    items_of_state_264
                else
                  if n < 402 then
                    items_of_state_263
                  else
                    if n < 403 then
                      items_of_state_262
                    else
                      items_of_state_261
            else
              if n < 409 then
                if n < 406 then
                  if n < 405 then
                    items_of_state_260
                  else
                    items_of_state_259
                else
                  if n < 407 then
                    items_of_state_258
                  else
                    if n < 408 then
                      items_of_state_257
                    else
                      items_of_state_256
              else
                if n < 412 then
                  if n < 410 then
                    items_of_state_255
                  else
                    if n < 411 then
                      items_of_state_254
                    else
                      items_of_state_253
                else
                  if n < 413 then
                    items_of_state_252
                  else
                    if n < 414 then
                      items_of_state_251
                    else
                      items_of_state_250
      else
        if n < 456 then
          if n < 435 then
            if n < 425 then
              if n < 420 then
                if n < 417 then
                  if n < 416 then
                    items_of_state_249
                  else
                    items_of_state_248
                else
                  if n < 418 then
                    items_of_state_247
                  else
                    if n < 419 then
                      items_of_state_246
                    else
                      items_of_state_245
              else
                if n < 422 then
                  if n < 421 then
                    items_of_state_244
                  else
                    items_of_state_243
                else
                  if n < 423 then
                    items_of_state_242
                  else
                    if n < 424 then
                      items_of_state_241
                    else
                      items_of_state_240
            else
              if n < 430 then
                if n < 427 then
                  if n < 426 then
                    items_of_state_239
                  else
                    items_of_state_238
                else
                  if n < 428 then
                    items_of_state_237
                  else
                    if n < 429 then
                      items_of_state_236
                    else
                      items_of_state_235
              else
                if n < 432 then
                  if n < 431 then
                    items_of_state_234
                  else
                    items_of_state_233
                else
                  if n < 433 then
                    items_of_state_232
                  else
                    if n < 434 then
                      items_of_state_231
                    else
                      items_of_state_230
          else
            if n < 445 then
              if n < 440 then
                if n < 437 then
                  if n < 436 then
                    items_of_state_229
                  else
                    items_of_state_228
                else
                  if n < 438 then
                    items_of_state_227
                  else
                    if n < 439 then
                      items_of_state_226
                    else
                      items_of_state_225
              else
                if n < 442 then
                  if n < 441 then
                    items_of_state_224
                  else
                    items_of_state_223
                else
                  if n < 443 then
                    items_of_state_222
                  else
                    if n < 444 then
                      items_of_state_221
                    else
                      items_of_state_220
            else
              if n < 450 then
                if n < 447 then
                  if n < 446 then
                    items_of_state_219
                  else
                    items_of_state_218
                else
                  if n < 448 then
                    items_of_state_217
                  else
                    if n < 449 then
                      items_of_state_216
                    else
                      items_of_state_215
              else
                if n < 453 then
                  if n < 451 then
                    items_of_state_214
                  else
                    if n < 452 then
                      items_of_state_213
                    else
                      items_of_state_212
                else
                  if n < 454 then
                    items_of_state_211
                  else
                    if n < 455 then
                      items_of_state_210
                    else
                      items_of_state_209
        else
          if n < 477 then
            if n < 466 then
              if n < 461 then
                if n < 458 then
                  if n < 457 then
                    items_of_state_208
                  else
                    items_of_state_207
                else
                  if n < 459 then
                    items_of_state_206
                  else
                    if n < 460 then
                      items_of_state_205
                    else
                      items_of_state_204
              else
                if n < 463 then
                  if n < 462 then
                    items_of_state_203
                  else
                    items_of_state_202
                else
                  if n < 464 then
                    items_of_state_201
                  else
                    if n < 465 then
                      items_of_state_200
                    else
                      items_of_state_199
            else
              if n < 471 then
                if n < 468 then
                  if n < 467 then
                    items_of_state_198
                  else
                    items_of_state_197
                else
                  if n < 469 then
                    items_of_state_196
                  else
                    if n < 470 then
                      items_of_state_195
                    else
                      items_of_state_194
              else
                if n < 474 then
                  if n < 472 then
                    items_of_state_193
                  else
                    if n < 473 then
                      items_of_state_192
                    else
                      items_of_state_191
                else
                  if n < 475 then
                    items_of_state_190
                  else
                    if n < 476 then
                      items_of_state_189
                    else
                      items_of_state_188
          else
            if n < 487 then
              if n < 482 then
                if n < 479 then
                  if n < 478 then
                    items_of_state_187
                  else
                    items_of_state_186
                else
                  if n < 480 then
                    items_of_state_185
                  else
                    if n < 481 then
                      items_of_state_184
                    else
                      items_of_state_183
              else
                if n < 484 then
                  if n < 483 then
                    items_of_state_182
                  else
                    items_of_state_181
                else
                  if n < 485 then
                    items_of_state_180
                  else
                    if n < 486 then
                      items_of_state_179
                    else
                      items_of_state_178
            else
              if n < 492 then
                if n < 489 then
                  if n < 488 then
                    items_of_state_177
                  else
                    items_of_state_176
                else
                  if n < 490 then
                    items_of_state_175
                  else
                    if n < 491 then
                      items_of_state_174
                    else
                      items_of_state_173
              else
                if n < 495 then
                  if n < 493 then
                    items_of_state_172
                  else
                    if n < 494 then
                      items_of_state_171
                    else
                      items_of_state_170
                else
                  if n < 496 then
                    items_of_state_169
                  else
                    if n < 497 then
                      items_of_state_168
                    else
                      items_of_state_167
    else
      if n < 581 then
        if n < 539 then
          if n < 518 then
            if n < 508 then
              if n < 503 then
                if n < 500 then
                  if n < 499 then
                    items_of_state_166
                  else
                    items_of_state_165
                else
                  if n < 501 then
                    items_of_state_164
                  else
                    if n < 502 then
                      items_of_state_163
                    else
                      items_of_state_162
              else
                if n < 505 then
                  if n < 504 then
                    items_of_state_161
                  else
                    items_of_state_160
                else
                  if n < 506 then
                    items_of_state_159
                  else
                    if n < 507 then
                      items_of_state_158
                    else
                      items_of_state_157
            else
              if n < 513 then
                if n < 510 then
                  if n < 509 then
                    items_of_state_156
                  else
                    items_of_state_155
                else
                  if n < 511 then
                    items_of_state_154
                  else
                    if n < 512 then
                      items_of_state_153
                    else
                      items_of_state_152
              else
                if n < 515 then
                  if n < 514 then
                    items_of_state_151
                  else
                    items_of_state_150
                else
                  if n < 516 then
                    items_of_state_149
                  else
                    if n < 517 then
                      items_of_state_148
                    else
                      items_of_state_147
          else
            if n < 528 then
              if n < 523 then
                if n < 520 then
                  if n < 519 then
                    items_of_state_146
                  else
                    items_of_state_145
                else
                  if n < 521 then
                    items_of_state_144
                  else
                    if n < 522 then
                      items_of_state_143
                    else
                      items_of_state_142
              else
                if n < 525 then
                  if n < 524 then
                    items_of_state_141
                  else
                    items_of_state_140
                else
                  if n < 526 then
                    items_of_state_139
                  else
                    if n < 527 then
                      items_of_state_138
                    else
                      items_of_state_137
            else
              if n < 533 then
                if n < 530 then
                  if n < 529 then
                    items_of_state_136
                  else
                    items_of_state_135
                else
                  if n < 531 then
                    items_of_state_134
                  else
                    if n < 532 then
                      items_of_state_133
                    else
                      items_of_state_132
              else
                if n < 536 then
                  if n < 534 then
                    items_of_state_131
                  else
                    if n < 535 then
                      items_of_state_130
                    else
                      items_of_state_129
                else
                  if n < 537 then
                    items_of_state_128
                  else
                    if n < 538 then
                      items_of_state_127
                    else
                      items_of_state_126
        else
          if n < 560 then
            if n < 549 then
              if n < 544 then
                if n < 541 then
                  if n < 540 then
                    items_of_state_125
                  else
                    items_of_state_124
                else
                  if n < 542 then
                    items_of_state_123
                  else
                    if n < 543 then
                      items_of_state_122
                    else
                      items_of_state_121
              else
                if n < 546 then
                  if n < 545 then
                    items_of_state_120
                  else
                    items_of_state_119
                else
                  if n < 547 then
                    items_of_state_118
                  else
                    if n < 548 then
                      items_of_state_117
                    else
                      items_of_state_116
            else
              if n < 554 then
                if n < 551 then
                  if n < 550 then
                    items_of_state_115
                  else
                    items_of_state_114
                else
                  if n < 552 then
                    items_of_state_113
                  else
                    if n < 553 then
                      items_of_state_112
                    else
                      items_of_state_111
              else
                if n < 557 then
                  if n < 555 then
                    items_of_state_110
                  else
                    if n < 556 then
                      items_of_state_109
                    else
                      items_of_state_108
                else
                  if n < 558 then
                    items_of_state_107
                  else
                    if n < 559 then
                      items_of_state_106
                    else
                      items_of_state_105
          else
            if n < 570 then
              if n < 565 then
                if n < 562 then
                  if n < 561 then
                    items_of_state_104
                  else
                    items_of_state_103
                else
                  if n < 563 then
                    items_of_state_102
                  else
                    if n < 564 then
                      items_of_state_101
                    else
                      items_of_state_100
              else
                if n < 567 then
                  if n < 566 then
                    items_of_state_99
                  else
                    items_of_state_98
                else
                  if n < 568 then
                    items_of_state_97
                  else
                    if n < 569 then
                      items_of_state_96
                    else
                      items_of_state_95
            else
              if n < 575 then
                if n < 572 then
                  if n < 571 then
                    items_of_state_94
                  else
                    items_of_state_93
                else
                  if n < 573 then
                    items_of_state_92
                  else
                    if n < 574 then
                      items_of_state_91
                    else
                      items_of_state_90
              else
                if n < 578 then
                  if n < 576 then
                    items_of_state_89
                  else
                    if n < 577 then
                      items_of_state_88
                    else
                      items_of_state_87
                else
                  if n < 579 then
                    items_of_state_86
                  else
                    if n < 580 then
                      items_of_state_85
                    else
                      items_of_state_84
      else
        if n < 622 then
          if n < 601 then
            if n < 591 then
              if n < 586 then
                if n < 583 then
                  if n < 582 then
                    items_of_state_83
                  else
                    items_of_state_82
                else
                  if n < 584 then
                    items_of_state_81
                  else
                    if n < 585 then
                      items_of_state_80
                    else
                      items_of_state_79
              else
                if n < 588 then
                  if n < 587 then
                    items_of_state_78
                  else
                    items_of_state_77
                else
                  if n < 589 then
                    items_of_state_76
                  else
                    if n < 590 then
                      items_of_state_75
                    else
                      items_of_state_74
            else
              if n < 596 then
                if n < 593 then
                  if n < 592 then
                    items_of_state_73
                  else
                    items_of_state_72
                else
                  if n < 594 then
                    items_of_state_71
                  else
                    if n < 595 then
                      items_of_state_70
                    else
                      items_of_state_69
              else
                if n < 598 then
                  if n < 597 then
                    items_of_state_68
                  else
                    items_of_state_67
                else
                  if n < 599 then
                    items_of_state_66
                  else
                    if n < 600 then
                      items_of_state_65
                    else
                      items_of_state_64
          else
            if n < 611 then
              if n < 606 then
                if n < 603 then
                  if n < 602 then
                    items_of_state_63
                  else
                    items_of_state_62
                else
                  if n < 604 then
                    items_of_state_61
                  else
                    if n < 605 then
                      items_of_state_60
                    else
                      items_of_state_59
              else
                if n < 608 then
                  if n < 607 then
                    items_of_state_58
                  else
                    items_of_state_57
                else
                  if n < 609 then
                    items_of_state_56
                  else
                    if n < 610 then
                      items_of_state_55
                    else
                      items_of_state_54
            else
              if n < 616 then
                if n < 613 then
                  if n < 612 then
                    items_of_state_53
                  else
                    items_of_state_52
                else
                  if n < 614 then
                    items_of_state_51
                  else
                    if n < 615 then
                      items_of_state_50
                    else
                      items_of_state_49
              else
                if n < 619 then
                  if n < 617 then
                    items_of_state_48
                  else
                    if n < 618 then
                      items_of_state_47
                    else
                      items_of_state_46
                else
                  if n < 620 then
                    items_of_state_45
                  else
                    if n < 621 then
                      items_of_state_44
                    else
                      items_of_state_43
        else
          if n < 643 then
            if n < 632 then
              if n < 627 then
                if n < 624 then
                  if n < 623 then
                    items_of_state_42
                  else
                    items_of_state_41
                else
                  if n < 625 then
                    items_of_state_40
                  else
                    if n < 626 then
                      items_of_state_39
                    else
                      items_of_state_38
              else
                if n < 629 then
                  if n < 628 then
                    items_of_state_37
                  else
                    items_of_state_36
                else
                  if n < 630 then
                    items_of_state_35
                  else
                    if n < 631 then
                      items_of_state_34
                    else
                      items_of_state_33
            else
              if n < 637 then
                if n < 634 then
                  if n < 633 then
                    items_of_state_32
                  else
                    items_of_state_31
                else
                  if n < 635 then
                    items_of_state_30
                  else
                    if n < 636 then
                      items_of_state_29
                    else
                      items_of_state_28
              else
                if n < 640 then
                  if n < 638 then
                    items_of_state_27
                  else
                    if n < 639 then
                      items_of_state_26
                    else
                      items_of_state_25
                else
                  if n < 641 then
                    items_of_state_24
                  else
                    if n < 642 then
                      items_of_state_23
                    else
                      items_of_state_22
          else
            if n < 653 then
              if n < 648 then
                if n < 645 then
                  if n < 644 then
                    items_of_state_21
                  else
                    items_of_state_20
                else
                  if n < 646 then
                    items_of_state_19
                  else
                    if n < 647 then
                      items_of_state_18
                    else
                      items_of_state_17
              else
                if n < 650 then
                  if n < 649 then
                    items_of_state_16
                  else
                    items_of_state_15
                else
                  if n < 651 then
                    items_of_state_14
                  else
                    if n < 652 then
                      items_of_state_13
                    else
                      items_of_state_12
            else
              if n < 658 then
                if n < 655 then
                  if n < 654 then
                    items_of_state_11
                  else
                    items_of_state_10
                else
                  if n < 656 then
                    items_of_state_9
                  else
                    if n < 657 then
                      items_of_state_8
                    else
                      items_of_state_7
              else
                if n < 661 then
                  if n < 659 then
                    items_of_state_6
                  else
                    if n < 660 then
                      items_of_state_5
                    else
                      items_of_state_4
                else
                  if n < 662 then
                    items_of_state_3
                  else
                    if n < 663 then
                      items_of_state_2
                    else
                      items_of_state_1

/-- Coq `items_of_state`. -/
def items_of_state : state → List (Item grammar)
  | .Init .Init'0 => items_of_state_0
  | .Ninit n => items_of_state_aux n.val

end LCC.Cparser.Parser
