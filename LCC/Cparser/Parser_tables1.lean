/-
  LCC — Lean C Compiler
  GENERATED FILE — DO NOT EDIT.
  Regenerate with `tools/translate_parser.py` (translates the
  menhir-generated `cparser/Parser.v` of CompCert).

  Alphabets of the C grammar: tokens, terminals, nonterminals and
  their semantic types (Coq: the first half of module `Gram`).
-/

import LCC.MenhirLib.Main
import LCC.Cparser.Cabs

set_option linter.unusedVariables false

namespace LCC.Cparser.Parser

open LCC.MenhirLib

/-- Coq `token`: the tokens produced by the lexer. -/
inductive token : Type where
  | XOR_ASSIGN (v : (loc))
  | WHILE (v : (loc))
  | VOLATILE (v : (loc))
  | VOID (v : (loc))
  | VAR_NAME (v : ((string × loc)))
  | UNSIGNED (v : (loc))
  | UNION (v : (loc))
  | UNDERSCORE_BOOL (v : (loc))
  | TYPEDEF_NAME (v : ((string × loc)))
  | TYPEDEF (v : (loc))
  | TILDE (v : (loc))
  | SWITCH (v : (loc))
  | SUB_ASSIGN (v : (loc))
  | STRUCT (v : (loc))
  | STRING_LITERAL (v : (((encoding × List char_code) × loc)))
  | STATIC_ASSERT (v : (loc))
  | STATIC (v : (loc))
  | STAR (v : (loc))
  | SLASH (v : (loc))
  | SIZEOF (v : (loc))
  | SIGNED (v : (loc))
  | SHORT (v : (loc))
  | SEMICOLON (v : (loc))
  | RPAREN (v : (loc))
  | RIGHT_ASSIGN (v : (loc))
  | RIGHT (v : (loc))
  | RETURN (v : (loc))
  | RESTRICT (v : (loc))
  | REGISTER (v : (loc))
  | RBRACK (v : (loc))
  | RBRACE (v : (loc))
  | QUESTION (v : (loc))
  | PTR (v : (loc))
  | PRAGMA (v : ((string × loc)))
  | PLUS (v : (loc))
  | PERCENT (v : (loc))
  | PACKED (v : (loc))
  | OTHER_NAME (v : ((string × loc)))
  | OR_ASSIGN (v : (loc))
  | NORETURN (v : (loc))
  | NEQ (v : (loc))
  | MUL_ASSIGN (v : (loc))
  | MOD_ASSIGN (v : (loc))
  | MINUS (v : (loc))
  | LT (v : (loc))
  | LPAREN (v : (loc))
  | LONG (v : (loc))
  | LEQ (v : (loc))
  | LEFT_ASSIGN (v : (loc))
  | LEFT (v : (loc))
  | LBRACK (v : (loc))
  | LBRACE (v : (loc))
  | INT (v : (loc))
  | INLINE (v : (loc))
  | INC (v : (loc))
  | IF_ (v : (loc))
  | HAT (v : (loc))
  | GT (v : (loc))
  | GOTO (v : (loc))
  | GEQ (v : (loc))
  | GENERIC (v : (loc))
  | FOR (v : (loc))
  | FLOAT16 (v : (loc))
  | FLOAT (v : (loc))
  | EXTERN (v : (loc))
  | EQEQ (v : (loc))
  | EQ (v : (loc))
  | EOF (v : (Unit))
  | ENUM (v : (loc))
  | ELSE (v : (loc))
  | ELLIPSIS (v : (loc))
  | DOUBLE (v : (loc))
  | DOT (v : (loc))
  | DO (v : (loc))
  | DIV_ASSIGN (v : (loc))
  | DEFAULT (v : (loc))
  | DEC (v : (loc))
  | CONTINUE (v : (loc))
  | CONSTANT (v : ((constant × loc)))
  | CONST (v : (loc))
  | COMMA (v : (loc))
  | COLON (v : (loc))
  | CHAR (v : (loc))
  | CASE (v : (loc))
  | BUILTIN_VA_ARG (v : (loc))
  | BUILTIN_OFFSETOF (v : (loc))
  | BREAK (v : (loc))
  | BARBAR (v : (loc))
  | BAR (v : (loc))
  | BANG (v : (loc))
  | AUTO (v : (loc))
  | ATTRIBUTE (v : (loc))
  | ASM (v : (loc))
  | AND_ASSIGN (v : (loc))
  | ANDAND (v : (loc))
  | AND (v : (loc))
  | ALIGNOF (v : (loc))
  | ALIGNAS (v : (loc))
  | ADD_ASSIGN (v : (loc))

/-- Coq `terminal'` (menhir-generated). -/
inductive terminal' : Type where
  | ADD_ASSIGN't
  | ALIGNAS't
  | ALIGNOF't
  | AND't
  | ANDAND't
  | AND_ASSIGN't
  | ASM't
  | ATTRIBUTE't
  | AUTO't
  | BANG't
  | BAR't
  | BARBAR't
  | BREAK't
  | BUILTIN_OFFSETOF't
  | BUILTIN_VA_ARG't
  | CASE't
  | CHAR't
  | COLON't
  | COMMA't
  | CONST't
  | CONSTANT't
  | CONTINUE't
  | DEC't
  | DEFAULT't
  | DIV_ASSIGN't
  | DO't
  | DOT't
  | DOUBLE't
  | ELLIPSIS't
  | ELSE't
  | ENUM't
  | EOF't
  | EQ't
  | EQEQ't
  | EXTERN't
  | FLOAT't
  | FLOAT16't
  | FOR't
  | GENERIC't
  | GEQ't
  | GOTO't
  | GT't
  | HAT't
  | IF_'t
  | INC't
  | INLINE't
  | INT't
  | LBRACE't
  | LBRACK't
  | LEFT't
  | LEFT_ASSIGN't
  | LEQ't
  | LONG't
  | LPAREN't
  | LT't
  | MINUS't
  | MOD_ASSIGN't
  | MUL_ASSIGN't
  | NEQ't
  | NORETURN't
  | OR_ASSIGN't
  | OTHER_NAME't
  | PACKED't
  | PERCENT't
  | PLUS't
  | PRAGMA't
  | PTR't
  | QUESTION't
  | RBRACE't
  | RBRACK't
  | REGISTER't
  | RESTRICT't
  | RETURN't
  | RIGHT't
  | RIGHT_ASSIGN't
  | RPAREN't
  | SEMICOLON't
  | SHORT't
  | SIGNED't
  | SIZEOF't
  | SLASH't
  | STAR't
  | STATIC't
  | STATIC_ASSERT't
  | STRING_LITERAL't
  | STRUCT't
  | SUB_ASSIGN't
  | SWITCH't
  | TILDE't
  | TYPEDEF't
  | TYPEDEF_NAME't
  | UNDERSCORE_BOOL't
  | UNION't
  | UNSIGNED't
  | VAR_NAME't
  | VOID't
  | VOLATILE't
  | WHILE't
  | XOR_ASSIGN't

/-- Coq `terminal`. -/
abbrev terminal := terminal'

/-- Coq `terminalNum.inj` (0-based: Lean's `Numbered` bound is exclusive). -/
def terminalInj : terminal → Nat
  | .ADD_ASSIGN't => 0
  | .ALIGNAS't => 1
  | .ALIGNOF't => 2
  | .AND't => 3
  | .ANDAND't => 4
  | .AND_ASSIGN't => 5
  | .ASM't => 6
  | .ATTRIBUTE't => 7
  | .AUTO't => 8
  | .BANG't => 9
  | .BAR't => 10
  | .BARBAR't => 11
  | .BREAK't => 12
  | .BUILTIN_OFFSETOF't => 13
  | .BUILTIN_VA_ARG't => 14
  | .CASE't => 15
  | .CHAR't => 16
  | .COLON't => 17
  | .COMMA't => 18
  | .CONST't => 19
  | .CONSTANT't => 20
  | .CONTINUE't => 21
  | .DEC't => 22
  | .DEFAULT't => 23
  | .DIV_ASSIGN't => 24
  | .DO't => 25
  | .DOT't => 26
  | .DOUBLE't => 27
  | .ELLIPSIS't => 28
  | .ELSE't => 29
  | .ENUM't => 30
  | .EOF't => 31
  | .EQ't => 32
  | .EQEQ't => 33
  | .EXTERN't => 34
  | .FLOAT't => 35
  | .FLOAT16't => 36
  | .FOR't => 37
  | .GENERIC't => 38
  | .GEQ't => 39
  | .GOTO't => 40
  | .GT't => 41
  | .HAT't => 42
  | .IF_'t => 43
  | .INC't => 44
  | .INLINE't => 45
  | .INT't => 46
  | .LBRACE't => 47
  | .LBRACK't => 48
  | .LEFT't => 49
  | .LEFT_ASSIGN't => 50
  | .LEQ't => 51
  | .LONG't => 52
  | .LPAREN't => 53
  | .LT't => 54
  | .MINUS't => 55
  | .MOD_ASSIGN't => 56
  | .MUL_ASSIGN't => 57
  | .NEQ't => 58
  | .NORETURN't => 59
  | .OR_ASSIGN't => 60
  | .OTHER_NAME't => 61
  | .PACKED't => 62
  | .PERCENT't => 63
  | .PLUS't => 64
  | .PRAGMA't => 65
  | .PTR't => 66
  | .QUESTION't => 67
  | .RBRACE't => 68
  | .RBRACK't => 69
  | .REGISTER't => 70
  | .RESTRICT't => 71
  | .RETURN't => 72
  | .RIGHT't => 73
  | .RIGHT_ASSIGN't => 74
  | .RPAREN't => 75
  | .SEMICOLON't => 76
  | .SHORT't => 77
  | .SIGNED't => 78
  | .SIZEOF't => 79
  | .SLASH't => 80
  | .STAR't => 81
  | .STATIC't => 82
  | .STATIC_ASSERT't => 83
  | .STRING_LITERAL't => 84
  | .STRUCT't => 85
  | .SUB_ASSIGN't => 86
  | .SWITCH't => 87
  | .TILDE't => 88
  | .TYPEDEF't => 89
  | .TYPEDEF_NAME't => 90
  | .UNDERSCORE_BOOL't => 91
  | .UNION't => 92
  | .UNSIGNED't => 93
  | .VAR_NAME't => 94
  | .VOID't => 95
  | .VOLATILE't => 96
  | .WHILE't => 97
  | .XOR_ASSIGN't => 98

/-- Coq `terminalNum.surj`, as a balanced search tree over `Nat`
    (kernel-friendly: `Nat.decLt` is GMP-accelerated). -/
def terminalSurj (n : Nat) : terminal :=
  if n < 49 then if n < 24 then if n < 12 then if n < 6 then if n < 3 then if n < 1 then .ADD_ASSIGN't else if n < 2 then .ALIGNAS't else .ALIGNOF't else if n < 4 then .AND't else if n < 5 then .ANDAND't else .AND_ASSIGN't else if n < 9 then if n < 7 then .ASM't else if n < 8 then .ATTRIBUTE't else .AUTO't else if n < 10 then .BANG't else if n < 11 then .BAR't else .BARBAR't else if n < 18 then if n < 15 then if n < 13 then .BREAK't else if n < 14 then .BUILTIN_OFFSETOF't else .BUILTIN_VA_ARG't else if n < 16 then .CASE't else if n < 17 then .CHAR't else .COLON't else if n < 21 then if n < 19 then .COMMA't else if n < 20 then .CONST't else .CONSTANT't else if n < 22 then .CONTINUE't else if n < 23 then .DEC't else .DEFAULT't else if n < 36 then if n < 30 then if n < 27 then if n < 25 then .DIV_ASSIGN't else if n < 26 then .DO't else .DOT't else if n < 28 then .DOUBLE't else if n < 29 then .ELLIPSIS't else .ELSE't else if n < 33 then if n < 31 then .ENUM't else if n < 32 then .EOF't else .EQ't else if n < 34 then .EQEQ't else if n < 35 then .EXTERN't else .FLOAT't else if n < 42 then if n < 39 then if n < 37 then .FLOAT16't else if n < 38 then .FOR't else .GENERIC't else if n < 40 then .GEQ't else if n < 41 then .GOTO't else .GT't else if n < 45 then if n < 43 then .HAT't else if n < 44 then .IF_'t else .INC't else if n < 47 then if n < 46 then .INLINE't else .INT't else if n < 48 then .LBRACE't else .LBRACK't else if n < 74 then if n < 61 then if n < 55 then if n < 52 then if n < 50 then .LEFT't else if n < 51 then .LEFT_ASSIGN't else .LEQ't else if n < 53 then .LONG't else if n < 54 then .LPAREN't else .LT't else if n < 58 then if n < 56 then .MINUS't else if n < 57 then .MOD_ASSIGN't else .MUL_ASSIGN't else if n < 59 then .NEQ't else if n < 60 then .NORETURN't else .OR_ASSIGN't else if n < 67 then if n < 64 then if n < 62 then .OTHER_NAME't else if n < 63 then .PACKED't else .PERCENT't else if n < 65 then .PLUS't else if n < 66 then .PRAGMA't else .PTR't else if n < 70 then if n < 68 then .QUESTION't else if n < 69 then .RBRACE't else .RBRACK't else if n < 72 then if n < 71 then .REGISTER't else .RESTRICT't else if n < 73 then .RETURN't else .RIGHT't else if n < 86 then if n < 80 then if n < 77 then if n < 75 then .RIGHT_ASSIGN't else if n < 76 then .RPAREN't else .SEMICOLON't else if n < 78 then .SHORT't else if n < 79 then .SIGNED't else .SIZEOF't else if n < 83 then if n < 81 then .SLASH't else if n < 82 then .STAR't else .STATIC't else if n < 84 then .STATIC_ASSERT't else if n < 85 then .STRING_LITERAL't else .STRUCT't else if n < 92 then if n < 89 then if n < 87 then .SUB_ASSIGN't else if n < 88 then .SWITCH't else .TILDE't else if n < 90 then .TYPEDEF't else if n < 91 then .TYPEDEF_NAME't else .UNDERSCORE_BOOL't else if n < 95 then if n < 93 then .UNION't else if n < 94 then .UNSIGNED't else .VAR_NAME't else if n < 97 then if n < 96 then .VOID't else .VOLATILE't else if n < 98 then .WHILE't else .XOR_ASSIGN't

/-- Coq `terminalNum`. -/
instance terminalNum : Numbered terminal where
  inj := terminalInj
  surj := terminalSurj
  surj_inj_compat x := by cases x <;> rfl
  inj_bound := 99
  inj_bound_spec x := by cases x <;> decide

/-- Coq `TerminalAlph`. -/
instance terminalAlph : Alphabet terminal := NumberedAlphabet

/-- Coq `nonterminal'` (menhir-generated). -/
inductive nonterminal' : Type where
  | AND_expression'nt
  | abstract_declarator'nt
  | additive_expression'nt
  | argument_expression_list'nt
  | asm_arguments'nt
  | asm_attributes'nt
  | asm_flags'nt
  | asm_op_name'nt
  | asm_operand'nt
  | asm_operands'nt
  | asm_operands_ne'nt
  | asm_statement'nt
  | assignment_expression'nt
  | assignment_operator'nt
  | attribute_specifier'nt
  | attribute_specifier_list'nt
  | block_item'nt
  | block_item_list'nt
  | c_initializer'nt
  | cast_expression'nt
  | compound_statement'nt
  | conditional_expression'nt
  | constant_expression'nt
  | declaration'nt
  | declaration_list'nt
  | declaration_specifiers'nt
  | declaration_specifiers_typespec_opt'nt
  | declarator'nt
  | declarator_noattrend'nt
  | designation'nt
  | designator'nt
  | designator_list'nt
  | direct_abstract_declarator'nt
  | direct_declarator'nt
  | enum_specifier'nt
  | enumeration_constant'nt
  | enumerator'nt
  | enumerator_list'nt
  | equality_expression'nt
  | exclusive_OR_expression'nt
  | expression'nt
  | expression_statement'nt
  | external_declaration'nt
  | function_definition'nt
  | function_specifier'nt
  | gcc_attribute'nt
  | gcc_attribute_list'nt
  | gcc_attribute_word'nt
  | generic_assoc_list'nt
  | generic_association'nt
  | generic_selection'nt
  | identifier_list'nt
  | inclusive_OR_expression'nt
  | init_declarator'nt
  | init_declarator_list'nt
  | initializer_list'nt
  | iteration_statement_statement_dangerous_'nt
  | iteration_statement_statement_safe_'nt
  | jump_statement'nt
  | labeled_statement_statement_dangerous_'nt
  | labeled_statement_statement_safe_'nt
  | logical_AND_expression'nt
  | logical_OR_expression'nt
  | multiplicative_expression'nt
  | parameter_declaration'nt
  | parameter_list'nt
  | parameter_type_list'nt
  | pointer'nt
  | postfix_expression'nt
  | primary_expression'nt
  | relational_expression'nt
  | selection_statement_dangerous'nt
  | selection_statement_safe'nt
  | shift_expression'nt
  | specifier_qualifier_list'nt
  | statement_dangerous'nt
  | statement_safe'nt
  | static_assert_declaration'nt
  | storage_class_specifier'nt
  | struct_declaration'nt
  | struct_declaration_list'nt
  | struct_declarator'nt
  | struct_declarator_list'nt
  | struct_or_union'nt
  | struct_or_union_specifier'nt
  | translation_unit'nt
  | translation_unit_file'nt
  | type_name'nt
  | type_qualifier'nt
  | type_qualifier_list'nt
  | type_qualifier_noattr'nt
  | type_specifier'nt
  | unary_expression'nt
  | unary_operator'nt

/-- Coq `nonterminal`. -/
abbrev nonterminal := nonterminal'

/-- Coq `nonterminalNum.inj` (0-based: Lean's `Numbered` bound is exclusive). -/
def nonterminalInj : nonterminal → Nat
  | .AND_expression'nt => 0
  | .abstract_declarator'nt => 1
  | .additive_expression'nt => 2
  | .argument_expression_list'nt => 3
  | .asm_arguments'nt => 4
  | .asm_attributes'nt => 5
  | .asm_flags'nt => 6
  | .asm_op_name'nt => 7
  | .asm_operand'nt => 8
  | .asm_operands'nt => 9
  | .asm_operands_ne'nt => 10
  | .asm_statement'nt => 11
  | .assignment_expression'nt => 12
  | .assignment_operator'nt => 13
  | .attribute_specifier'nt => 14
  | .attribute_specifier_list'nt => 15
  | .block_item'nt => 16
  | .block_item_list'nt => 17
  | .c_initializer'nt => 18
  | .cast_expression'nt => 19
  | .compound_statement'nt => 20
  | .conditional_expression'nt => 21
  | .constant_expression'nt => 22
  | .declaration'nt => 23
  | .declaration_list'nt => 24
  | .declaration_specifiers'nt => 25
  | .declaration_specifiers_typespec_opt'nt => 26
  | .declarator'nt => 27
  | .declarator_noattrend'nt => 28
  | .designation'nt => 29
  | .designator'nt => 30
  | .designator_list'nt => 31
  | .direct_abstract_declarator'nt => 32
  | .direct_declarator'nt => 33
  | .enum_specifier'nt => 34
  | .enumeration_constant'nt => 35
  | .enumerator'nt => 36
  | .enumerator_list'nt => 37
  | .equality_expression'nt => 38
  | .exclusive_OR_expression'nt => 39
  | .expression'nt => 40
  | .expression_statement'nt => 41
  | .external_declaration'nt => 42
  | .function_definition'nt => 43
  | .function_specifier'nt => 44
  | .gcc_attribute'nt => 45
  | .gcc_attribute_list'nt => 46
  | .gcc_attribute_word'nt => 47
  | .generic_assoc_list'nt => 48
  | .generic_association'nt => 49
  | .generic_selection'nt => 50
  | .identifier_list'nt => 51
  | .inclusive_OR_expression'nt => 52
  | .init_declarator'nt => 53
  | .init_declarator_list'nt => 54
  | .initializer_list'nt => 55
  | .iteration_statement_statement_dangerous_'nt => 56
  | .iteration_statement_statement_safe_'nt => 57
  | .jump_statement'nt => 58
  | .labeled_statement_statement_dangerous_'nt => 59
  | .labeled_statement_statement_safe_'nt => 60
  | .logical_AND_expression'nt => 61
  | .logical_OR_expression'nt => 62
  | .multiplicative_expression'nt => 63
  | .parameter_declaration'nt => 64
  | .parameter_list'nt => 65
  | .parameter_type_list'nt => 66
  | .pointer'nt => 67
  | .postfix_expression'nt => 68
  | .primary_expression'nt => 69
  | .relational_expression'nt => 70
  | .selection_statement_dangerous'nt => 71
  | .selection_statement_safe'nt => 72
  | .shift_expression'nt => 73
  | .specifier_qualifier_list'nt => 74
  | .statement_dangerous'nt => 75
  | .statement_safe'nt => 76
  | .static_assert_declaration'nt => 77
  | .storage_class_specifier'nt => 78
  | .struct_declaration'nt => 79
  | .struct_declaration_list'nt => 80
  | .struct_declarator'nt => 81
  | .struct_declarator_list'nt => 82
  | .struct_or_union'nt => 83
  | .struct_or_union_specifier'nt => 84
  | .translation_unit'nt => 85
  | .translation_unit_file'nt => 86
  | .type_name'nt => 87
  | .type_qualifier'nt => 88
  | .type_qualifier_list'nt => 89
  | .type_qualifier_noattr'nt => 90
  | .type_specifier'nt => 91
  | .unary_expression'nt => 92
  | .unary_operator'nt => 93

/-- Coq `nonterminalNum.surj`, as a balanced search tree over `Nat`
    (kernel-friendly: `Nat.decLt` is GMP-accelerated). -/
def nonterminalSurj (n : Nat) : nonterminal :=
  if n < 47 then if n < 23 then if n < 11 then if n < 5 then if n < 2 then if n < 1 then .AND_expression'nt else .abstract_declarator'nt else if n < 3 then .additive_expression'nt else if n < 4 then .argument_expression_list'nt else .asm_arguments'nt else if n < 8 then if n < 6 then .asm_attributes'nt else if n < 7 then .asm_flags'nt else .asm_op_name'nt else if n < 9 then .asm_operand'nt else if n < 10 then .asm_operands'nt else .asm_operands_ne'nt else if n < 17 then if n < 14 then if n < 12 then .asm_statement'nt else if n < 13 then .assignment_expression'nt else .assignment_operator'nt else if n < 15 then .attribute_specifier'nt else if n < 16 then .attribute_specifier_list'nt else .block_item'nt else if n < 20 then if n < 18 then .block_item_list'nt else if n < 19 then .c_initializer'nt else .cast_expression'nt else if n < 21 then .compound_statement'nt else if n < 22 then .conditional_expression'nt else .constant_expression'nt else if n < 35 then if n < 29 then if n < 26 then if n < 24 then .declaration'nt else if n < 25 then .declaration_list'nt else .declaration_specifiers'nt else if n < 27 then .declaration_specifiers_typespec_opt'nt else if n < 28 then .declarator'nt else .declarator_noattrend'nt else if n < 32 then if n < 30 then .designation'nt else if n < 31 then .designator'nt else .designator_list'nt else if n < 33 then .direct_abstract_declarator'nt else if n < 34 then .direct_declarator'nt else .enum_specifier'nt else if n < 41 then if n < 38 then if n < 36 then .enumeration_constant'nt else if n < 37 then .enumerator'nt else .enumerator_list'nt else if n < 39 then .equality_expression'nt else if n < 40 then .exclusive_OR_expression'nt else .expression'nt else if n < 44 then if n < 42 then .expression_statement'nt else if n < 43 then .external_declaration'nt else .function_definition'nt else if n < 45 then .function_specifier'nt else if n < 46 then .gcc_attribute'nt else .gcc_attribute_list'nt else if n < 70 then if n < 58 then if n < 52 then if n < 49 then if n < 48 then .gcc_attribute_word'nt else .generic_assoc_list'nt else if n < 50 then .generic_association'nt else if n < 51 then .generic_selection'nt else .identifier_list'nt else if n < 55 then if n < 53 then .inclusive_OR_expression'nt else if n < 54 then .init_declarator'nt else .init_declarator_list'nt else if n < 56 then .initializer_list'nt else if n < 57 then .iteration_statement_statement_dangerous_'nt else .iteration_statement_statement_safe_'nt else if n < 64 then if n < 61 then if n < 59 then .jump_statement'nt else if n < 60 then .labeled_statement_statement_dangerous_'nt else .labeled_statement_statement_safe_'nt else if n < 62 then .logical_AND_expression'nt else if n < 63 then .logical_OR_expression'nt else .multiplicative_expression'nt else if n < 67 then if n < 65 then .parameter_declaration'nt else if n < 66 then .parameter_list'nt else .parameter_type_list'nt else if n < 68 then .pointer'nt else if n < 69 then .postfix_expression'nt else .primary_expression'nt else if n < 82 then if n < 76 then if n < 73 then if n < 71 then .relational_expression'nt else if n < 72 then .selection_statement_dangerous'nt else .selection_statement_safe'nt else if n < 74 then .shift_expression'nt else if n < 75 then .specifier_qualifier_list'nt else .statement_dangerous'nt else if n < 79 then if n < 77 then .statement_safe'nt else if n < 78 then .static_assert_declaration'nt else .storage_class_specifier'nt else if n < 80 then .struct_declaration'nt else if n < 81 then .struct_declaration_list'nt else .struct_declarator'nt else if n < 88 then if n < 85 then if n < 83 then .struct_declarator_list'nt else if n < 84 then .struct_or_union'nt else .struct_or_union_specifier'nt else if n < 86 then .translation_unit'nt else if n < 87 then .translation_unit_file'nt else .type_name'nt else if n < 91 then if n < 89 then .type_qualifier'nt else if n < 90 then .type_qualifier_list'nt else .type_qualifier_noattr'nt else if n < 92 then .type_specifier'nt else if n < 93 then .unary_expression'nt else .unary_operator'nt

/-- Coq `nonterminalNum`. -/
instance nonterminalNum : Numbered nonterminal where
  inj := nonterminalInj
  surj := nonterminalSurj
  surj_inj_compat x := by cases x <;> rfl
  inj_bound := 94
  inj_bound_spec x := by cases x <;> decide

/-- Coq `NonterminalAlph`. -/
instance nonterminalAlph : Alphabet nonterminal := NumberedAlphabet

/-- Coq `Gram.symbol` (output of MenhirLib's `Symbol` functor). -/
abbrev symbol := Symbol terminal nonterminal

/-- Coq `terminal_semantic_type`. -/
def terminal_semantic_type : terminal → Type
  | .XOR_ASSIGN't => (loc)
  | .WHILE't => (loc)
  | .VOLATILE't => (loc)
  | .VOID't => (loc)
  | .VAR_NAME't => ((string × loc))
  | .UNSIGNED't => (loc)
  | .UNION't => (loc)
  | .UNDERSCORE_BOOL't => (loc)
  | .TYPEDEF_NAME't => ((string × loc))
  | .TYPEDEF't => (loc)
  | .TILDE't => (loc)
  | .SWITCH't => (loc)
  | .SUB_ASSIGN't => (loc)
  | .STRUCT't => (loc)
  | .STRING_LITERAL't => (((encoding × List char_code) × loc))
  | .STATIC_ASSERT't => (loc)
  | .STATIC't => (loc)
  | .STAR't => (loc)
  | .SLASH't => (loc)
  | .SIZEOF't => (loc)
  | .SIGNED't => (loc)
  | .SHORT't => (loc)
  | .SEMICOLON't => (loc)
  | .RPAREN't => (loc)
  | .RIGHT_ASSIGN't => (loc)
  | .RIGHT't => (loc)
  | .RETURN't => (loc)
  | .RESTRICT't => (loc)
  | .REGISTER't => (loc)
  | .RBRACK't => (loc)
  | .RBRACE't => (loc)
  | .QUESTION't => (loc)
  | .PTR't => (loc)
  | .PRAGMA't => ((string × loc))
  | .PLUS't => (loc)
  | .PERCENT't => (loc)
  | .PACKED't => (loc)
  | .OTHER_NAME't => ((string × loc))
  | .OR_ASSIGN't => (loc)
  | .NORETURN't => (loc)
  | .NEQ't => (loc)
  | .MUL_ASSIGN't => (loc)
  | .MOD_ASSIGN't => (loc)
  | .MINUS't => (loc)
  | .LT't => (loc)
  | .LPAREN't => (loc)
  | .LONG't => (loc)
  | .LEQ't => (loc)
  | .LEFT_ASSIGN't => (loc)
  | .LEFT't => (loc)
  | .LBRACK't => (loc)
  | .LBRACE't => (loc)
  | .INT't => (loc)
  | .INLINE't => (loc)
  | .INC't => (loc)
  | .IF_'t => (loc)
  | .HAT't => (loc)
  | .GT't => (loc)
  | .GOTO't => (loc)
  | .GEQ't => (loc)
  | .GENERIC't => (loc)
  | .FOR't => (loc)
  | .FLOAT16't => (loc)
  | .FLOAT't => (loc)
  | .EXTERN't => (loc)
  | .EQEQ't => (loc)
  | .EQ't => (loc)
  | .EOF't => (Unit)
  | .ENUM't => (loc)
  | .ELSE't => (loc)
  | .ELLIPSIS't => (loc)
  | .DOUBLE't => (loc)
  | .DOT't => (loc)
  | .DO't => (loc)
  | .DIV_ASSIGN't => (loc)
  | .DEFAULT't => (loc)
  | .DEC't => (loc)
  | .CONTINUE't => (loc)
  | .CONSTANT't => ((constant × loc))
  | .CONST't => (loc)
  | .COMMA't => (loc)
  | .COLON't => (loc)
  | .CHAR't => (loc)
  | .CASE't => (loc)
  | .BUILTIN_VA_ARG't => (loc)
  | .BUILTIN_OFFSETOF't => (loc)
  | .BREAK't => (loc)
  | .BARBAR't => (loc)
  | .BAR't => (loc)
  | .BANG't => (loc)
  | .AUTO't => (loc)
  | .ATTRIBUTE't => (loc)
  | .ASM't => (loc)
  | .AND_ASSIGN't => (loc)
  | .ANDAND't => (loc)
  | .AND't => (loc)
  | .ALIGNOF't => (loc)
  | .ALIGNAS't => (loc)
  | .ADD_ASSIGN't => (loc)

/-- Coq `nonterminal_semantic_type`. -/
def nonterminal_semantic_type : nonterminal → Type
  | .unary_operator'nt => ((unary_operator × loc))
  | .unary_expression'nt => ((expression × loc))
  | .type_specifier'nt => ((typeSpecifier × loc))
  | .type_qualifier_noattr'nt => ((cvspec × loc))
  | .type_qualifier_list'nt => (List cvspec)
  | .type_qualifier'nt => ((cvspec × loc))
  | .type_name'nt => ((List spec_elem × decl_type))
  | .translation_unit_file'nt => (List definition)
  | .translation_unit'nt => (List definition)
  | .struct_or_union_specifier'nt => ((typeSpecifier × loc))
  | .struct_or_union'nt => ((structOrUnion × loc))
  | .struct_declarator_list'nt => (List ((Option name × Option expression)))
  | .struct_declarator'nt => ((Option name × Option expression))
  | .struct_declaration_list'nt => (List field_group)
  | .struct_declaration'nt => (field_group)
  | .storage_class_specifier'nt => ((storage × loc))
  | .static_assert_declaration'nt => (((((expression × loc)) × ((constant × loc))) × loc))
  | .statement_safe'nt => (statement)
  | .statement_dangerous'nt => (statement)
  | .specifier_qualifier_list'nt => ((List spec_elem × loc))
  | .shift_expression'nt => ((expression × loc))
  | .selection_statement_safe'nt => (statement)
  | .selection_statement_dangerous'nt => (statement)
  | .relational_expression'nt => ((expression × loc))
  | .primary_expression'nt => ((expression × loc))
  | .postfix_expression'nt => ((expression × loc))
  | .pointer'nt => (((decl_type → decl_type) × loc))
  | .parameter_type_list'nt => ((List parameter × Bool))
  | .parameter_list'nt => (List parameter)
  | .parameter_declaration'nt => (parameter)
  | .multiplicative_expression'nt => ((expression × loc))
  | .logical_OR_expression'nt => ((expression × loc))
  | .logical_AND_expression'nt => ((expression × loc))
  | .labeled_statement_statement_safe_'nt => (statement)
  | .labeled_statement_statement_dangerous_'nt => (statement)
  | .jump_statement'nt => (statement)
  | .iteration_statement_statement_safe_'nt => (statement)
  | .iteration_statement_statement_dangerous_'nt => (statement)
  | .initializer_list'nt => (List ((List initwhat × init_expression)))
  | .init_declarator_list'nt => (List init_name)
  | .init_declarator'nt => (init_name)
  | .inclusive_OR_expression'nt => ((expression × loc))
  | .identifier_list'nt => (List string)
  | .generic_selection'nt => ((expression × loc))
  | .generic_association'nt => (generic_assoc)
  | .generic_assoc_list'nt => (List generic_assoc)
  | .gcc_attribute_word'nt => (gcc_attribute_word)
  | .gcc_attribute_list'nt => (List gcc_attribute)
  | .gcc_attribute'nt => (gcc_attribute)
  | .function_specifier'nt => ((funspec × loc))
  | .function_definition'nt => (definition)
  | .external_declaration'nt => (definition)
  | .expression_statement'nt => (statement)
  | .expression'nt => ((expression × loc))
  | .exclusive_OR_expression'nt => ((expression × loc))
  | .equality_expression'nt => ((expression × loc))
  | .enumerator_list'nt => (List (((string × Option expression) × loc)))
  | .enumerator'nt => (((string × Option expression) × loc))
  | .enumeration_constant'nt => ((string × loc))
  | .enum_specifier'nt => ((typeSpecifier × loc))
  | .direct_declarator'nt => (name)
  | .direct_abstract_declarator'nt => (decl_type)
  | .designator_list'nt => (List initwhat)
  | .designator'nt => (initwhat)
  | .designation'nt => (List initwhat)
  | .declarator_noattrend'nt => (name)
  | .declarator'nt => (name)
  | .declaration_specifiers_typespec_opt'nt => (List spec_elem)
  | .declaration_specifiers'nt => ((List spec_elem × loc))
  | .declaration_list'nt => (List definition)
  | .declaration'nt => (definition)
  | .constant_expression'nt => ((expression × loc))
  | .conditional_expression'nt => ((expression × loc))
  | .compound_statement'nt => (statement)
  | .cast_expression'nt => ((expression × loc))
  | .c_initializer'nt => (init_expression)
  | .block_item_list'nt => (List statement)
  | .block_item'nt => (statement)
  | .attribute_specifier_list'nt => (List attribute')
  | .attribute_specifier'nt => ((attribute' × loc))
  | .assignment_operator'nt => (binary_operator)
  | .assignment_expression'nt => ((expression × loc))
  | .asm_statement'nt => (statement)
  | .asm_operands_ne'nt => (List asm_operand)
  | .asm_operands'nt => (List asm_operand)
  | .asm_operand'nt => (asm_operand)
  | .asm_op_name'nt => (Option string)
  | .asm_flags'nt => (List asm_flag)
  | .asm_attributes'nt => (List cvspec)
  | .asm_arguments'nt => (((List asm_operand × List asm_operand) × List asm_flag))
  | .argument_expression_list'nt => (List expression)
  | .additive_expression'nt => ((expression × loc))
  | .abstract_declarator'nt => (decl_type)
  | .AND_expression'nt => ((expression × loc))

/-- Coq `symbol_semantic_type`. -/
def symbol_semantic_type : symbol → Type
  | .T t => terminal_semantic_type t
  | .NT nt => nonterminal_semantic_type nt

/-- Coq `token_term`. -/
def token_term : token → terminal
  | .XOR_ASSIGN _ => .XOR_ASSIGN't
  | .WHILE _ => .WHILE't
  | .VOLATILE _ => .VOLATILE't
  | .VOID _ => .VOID't
  | .VAR_NAME _ => .VAR_NAME't
  | .UNSIGNED _ => .UNSIGNED't
  | .UNION _ => .UNION't
  | .UNDERSCORE_BOOL _ => .UNDERSCORE_BOOL't
  | .TYPEDEF_NAME _ => .TYPEDEF_NAME't
  | .TYPEDEF _ => .TYPEDEF't
  | .TILDE _ => .TILDE't
  | .SWITCH _ => .SWITCH't
  | .SUB_ASSIGN _ => .SUB_ASSIGN't
  | .STRUCT _ => .STRUCT't
  | .STRING_LITERAL _ => .STRING_LITERAL't
  | .STATIC_ASSERT _ => .STATIC_ASSERT't
  | .STATIC _ => .STATIC't
  | .STAR _ => .STAR't
  | .SLASH _ => .SLASH't
  | .SIZEOF _ => .SIZEOF't
  | .SIGNED _ => .SIGNED't
  | .SHORT _ => .SHORT't
  | .SEMICOLON _ => .SEMICOLON't
  | .RPAREN _ => .RPAREN't
  | .RIGHT_ASSIGN _ => .RIGHT_ASSIGN't
  | .RIGHT _ => .RIGHT't
  | .RETURN _ => .RETURN't
  | .RESTRICT _ => .RESTRICT't
  | .REGISTER _ => .REGISTER't
  | .RBRACK _ => .RBRACK't
  | .RBRACE _ => .RBRACE't
  | .QUESTION _ => .QUESTION't
  | .PTR _ => .PTR't
  | .PRAGMA _ => .PRAGMA't
  | .PLUS _ => .PLUS't
  | .PERCENT _ => .PERCENT't
  | .PACKED _ => .PACKED't
  | .OTHER_NAME _ => .OTHER_NAME't
  | .OR_ASSIGN _ => .OR_ASSIGN't
  | .NORETURN _ => .NORETURN't
  | .NEQ _ => .NEQ't
  | .MUL_ASSIGN _ => .MUL_ASSIGN't
  | .MOD_ASSIGN _ => .MOD_ASSIGN't
  | .MINUS _ => .MINUS't
  | .LT _ => .LT't
  | .LPAREN _ => .LPAREN't
  | .LONG _ => .LONG't
  | .LEQ _ => .LEQ't
  | .LEFT_ASSIGN _ => .LEFT_ASSIGN't
  | .LEFT _ => .LEFT't
  | .LBRACK _ => .LBRACK't
  | .LBRACE _ => .LBRACE't
  | .INT _ => .INT't
  | .INLINE _ => .INLINE't
  | .INC _ => .INC't
  | .IF_ _ => .IF_'t
  | .HAT _ => .HAT't
  | .GT _ => .GT't
  | .GOTO _ => .GOTO't
  | .GEQ _ => .GEQ't
  | .GENERIC _ => .GENERIC't
  | .FOR _ => .FOR't
  | .FLOAT16 _ => .FLOAT16't
  | .FLOAT _ => .FLOAT't
  | .EXTERN _ => .EXTERN't
  | .EQEQ _ => .EQEQ't
  | .EQ _ => .EQ't
  | .EOF _ => .EOF't
  | .ENUM _ => .ENUM't
  | .ELSE _ => .ELSE't
  | .ELLIPSIS _ => .ELLIPSIS't
  | .DOUBLE _ => .DOUBLE't
  | .DOT _ => .DOT't
  | .DO _ => .DO't
  | .DIV_ASSIGN _ => .DIV_ASSIGN't
  | .DEFAULT _ => .DEFAULT't
  | .DEC _ => .DEC't
  | .CONTINUE _ => .CONTINUE't
  | .CONSTANT _ => .CONSTANT't
  | .CONST _ => .CONST't
  | .COMMA _ => .COMMA't
  | .COLON _ => .COLON't
  | .CHAR _ => .CHAR't
  | .CASE _ => .CASE't
  | .BUILTIN_VA_ARG _ => .BUILTIN_VA_ARG't
  | .BUILTIN_OFFSETOF _ => .BUILTIN_OFFSETOF't
  | .BREAK _ => .BREAK't
  | .BARBAR _ => .BARBAR't
  | .BAR _ => .BAR't
  | .BANG _ => .BANG't
  | .AUTO _ => .AUTO't
  | .ATTRIBUTE _ => .ATTRIBUTE't
  | .ASM _ => .ASM't
  | .AND_ASSIGN _ => .AND_ASSIGN't
  | .ANDAND _ => .ANDAND't
  | .AND _ => .AND't
  | .ALIGNOF _ => .ALIGNOF't
  | .ALIGNAS _ => .ALIGNAS't
  | .ADD_ASSIGN _ => .ADD_ASSIGN't

/-- Coq `token_sem`. -/
def token_sem (tok : token) : symbol_semantic_type (.T (token_term tok)) :=
  match tok with
  | .XOR_ASSIGN x => x
  | .WHILE x => x
  | .VOLATILE x => x
  | .VOID x => x
  | .VAR_NAME x => x
  | .UNSIGNED x => x
  | .UNION x => x
  | .UNDERSCORE_BOOL x => x
  | .TYPEDEF_NAME x => x
  | .TYPEDEF x => x
  | .TILDE x => x
  | .SWITCH x => x
  | .SUB_ASSIGN x => x
  | .STRUCT x => x
  | .STRING_LITERAL x => x
  | .STATIC_ASSERT x => x
  | .STATIC x => x
  | .STAR x => x
  | .SLASH x => x
  | .SIZEOF x => x
  | .SIGNED x => x
  | .SHORT x => x
  | .SEMICOLON x => x
  | .RPAREN x => x
  | .RIGHT_ASSIGN x => x
  | .RIGHT x => x
  | .RETURN x => x
  | .RESTRICT x => x
  | .REGISTER x => x
  | .RBRACK x => x
  | .RBRACE x => x
  | .QUESTION x => x
  | .PTR x => x
  | .PRAGMA x => x
  | .PLUS x => x
  | .PERCENT x => x
  | .PACKED x => x
  | .OTHER_NAME x => x
  | .OR_ASSIGN x => x
  | .NORETURN x => x
  | .NEQ x => x
  | .MUL_ASSIGN x => x
  | .MOD_ASSIGN x => x
  | .MINUS x => x
  | .LT x => x
  | .LPAREN x => x
  | .LONG x => x
  | .LEQ x => x
  | .LEFT_ASSIGN x => x
  | .LEFT x => x
  | .LBRACK x => x
  | .LBRACE x => x
  | .INT x => x
  | .INLINE x => x
  | .INC x => x
  | .IF_ x => x
  | .HAT x => x
  | .GT x => x
  | .GOTO x => x
  | .GEQ x => x
  | .GENERIC x => x
  | .FOR x => x
  | .FLOAT16 x => x
  | .FLOAT x => x
  | .EXTERN x => x
  | .EQEQ x => x
  | .EQ x => x
  | .EOF x => x
  | .ENUM x => x
  | .ELSE x => x
  | .ELLIPSIS x => x
  | .DOUBLE x => x
  | .DOT x => x
  | .DO x => x
  | .DIV_ASSIGN x => x
  | .DEFAULT x => x
  | .DEC x => x
  | .CONTINUE x => x
  | .CONSTANT x => x
  | .CONST x => x
  | .COMMA x => x
  | .COLON x => x
  | .CHAR x => x
  | .CASE x => x
  | .BUILTIN_VA_ARG x => x
  | .BUILTIN_OFFSETOF x => x
  | .BREAK x => x
  | .BARBAR x => x
  | .BAR x => x
  | .BANG x => x
  | .AUTO x => x
  | .ATTRIBUTE x => x
  | .ASM x => x
  | .AND_ASSIGN x => x
  | .ANDAND x => x
  | .AND x => x
  | .ALIGNOF x => x
  | .ALIGNAS x => x
  | .ADD_ASSIGN x => x

/-- Coq `production'` (menhir-generated). -/
inductive production' : Type where
  | Prod'unary_operator'5
  | Prod'unary_operator'4
  | Prod'unary_operator'3
  | Prod'unary_operator'2
  | Prod'unary_operator'1
  | Prod'unary_operator'0
  | Prod'unary_expression'6
  | Prod'unary_expression'5
  | Prod'unary_expression'4
  | Prod'unary_expression'3
  | Prod'unary_expression'2
  | Prod'unary_expression'1
  | Prod'unary_expression'0
  | Prod'type_specifier'13
  | Prod'type_specifier'12
  | Prod'type_specifier'11
  | Prod'type_specifier'10
  | Prod'type_specifier'9
  | Prod'type_specifier'8
  | Prod'type_specifier'7
  | Prod'type_specifier'6
  | Prod'type_specifier'5
  | Prod'type_specifier'4
  | Prod'type_specifier'3
  | Prod'type_specifier'2
  | Prod'type_specifier'1
  | Prod'type_specifier'0
  | Prod'type_qualifier_noattr'2
  | Prod'type_qualifier_noattr'1
  | Prod'type_qualifier_noattr'0
  | Prod'type_qualifier_list'1
  | Prod'type_qualifier_list'0
  | Prod'type_qualifier'1
  | Prod'type_qualifier'0
  | Prod'type_name'1
  | Prod'type_name'0
  | Prod'translation_unit_file'1
  | Prod'translation_unit_file'0
  | Prod'translation_unit'3
  | Prod'translation_unit'2
  | Prod'translation_unit'1
  | Prod'translation_unit'0
  | Prod'struct_or_union_specifier'2
  | Prod'struct_or_union_specifier'1
  | Prod'struct_or_union_specifier'0
  | Prod'struct_or_union'1
  | Prod'struct_or_union'0
  | Prod'struct_declarator_list'1
  | Prod'struct_declarator_list'0
  | Prod'struct_declarator'2
  | Prod'struct_declarator'1
  | Prod'struct_declarator'0
  | Prod'struct_declaration_list'1
  | Prod'struct_declaration_list'0
  | Prod'struct_declaration'2
  | Prod'struct_declaration'1
  | Prod'struct_declaration'0
  | Prod'storage_class_specifier'4
  | Prod'storage_class_specifier'3
  | Prod'storage_class_specifier'2
  | Prod'storage_class_specifier'1
  | Prod'storage_class_specifier'0
  | Prod'static_assert_declaration'0
  | Prod'statement_safe'6
  | Prod'statement_safe'5
  | Prod'statement_safe'4
  | Prod'statement_safe'3
  | Prod'statement_safe'2
  | Prod'statement_safe'1
  | Prod'statement_safe'0
  | Prod'statement_dangerous'6
  | Prod'statement_dangerous'5
  | Prod'statement_dangerous'4
  | Prod'statement_dangerous'3
  | Prod'statement_dangerous'2
  | Prod'statement_dangerous'1
  | Prod'statement_dangerous'0
  | Prod'specifier_qualifier_list'3
  | Prod'specifier_qualifier_list'2
  | Prod'specifier_qualifier_list'1
  | Prod'specifier_qualifier_list'0
  | Prod'shift_expression'2
  | Prod'shift_expression'1
  | Prod'shift_expression'0
  | Prod'selection_statement_safe'1
  | Prod'selection_statement_safe'0
  | Prod'selection_statement_dangerous'2
  | Prod'selection_statement_dangerous'1
  | Prod'selection_statement_dangerous'0
  | Prod'relational_expression'4
  | Prod'relational_expression'3
  | Prod'relational_expression'2
  | Prod'relational_expression'1
  | Prod'relational_expression'0
  | Prod'primary_expression'4
  | Prod'primary_expression'3
  | Prod'primary_expression'2
  | Prod'primary_expression'1
  | Prod'primary_expression'0
  | Prod'postfix_expression'12
  | Prod'postfix_expression'11
  | Prod'postfix_expression'10
  | Prod'postfix_expression'9
  | Prod'postfix_expression'8
  | Prod'postfix_expression'7
  | Prod'postfix_expression'6
  | Prod'postfix_expression'5
  | Prod'postfix_expression'4
  | Prod'postfix_expression'3
  | Prod'postfix_expression'2
  | Prod'postfix_expression'1
  | Prod'postfix_expression'0
  | Prod'pointer'3
  | Prod'pointer'2
  | Prod'pointer'1
  | Prod'pointer'0
  | Prod'parameter_type_list'1
  | Prod'parameter_type_list'0
  | Prod'parameter_list'1
  | Prod'parameter_list'0
  | Prod'parameter_declaration'2
  | Prod'parameter_declaration'1
  | Prod'parameter_declaration'0
  | Prod'multiplicative_expression'3
  | Prod'multiplicative_expression'2
  | Prod'multiplicative_expression'1
  | Prod'multiplicative_expression'0
  | Prod'logical_OR_expression'1
  | Prod'logical_OR_expression'0
  | Prod'logical_AND_expression'1
  | Prod'logical_AND_expression'0
  | Prod'labeled_statement_statement_safe_'2
  | Prod'labeled_statement_statement_safe_'1
  | Prod'labeled_statement_statement_safe_'0
  | Prod'labeled_statement_statement_dangerous_'2
  | Prod'labeled_statement_statement_dangerous_'1
  | Prod'labeled_statement_statement_dangerous_'0
  | Prod'jump_statement'4
  | Prod'jump_statement'3
  | Prod'jump_statement'2
  | Prod'jump_statement'1
  | Prod'jump_statement'0
  | Prod'iteration_statement_statement_safe_'13
  | Prod'iteration_statement_statement_safe_'12
  | Prod'iteration_statement_statement_safe_'11
  | Prod'iteration_statement_statement_safe_'10
  | Prod'iteration_statement_statement_safe_'9
  | Prod'iteration_statement_statement_safe_'8
  | Prod'iteration_statement_statement_safe_'7
  | Prod'iteration_statement_statement_safe_'6
  | Prod'iteration_statement_statement_safe_'5
  | Prod'iteration_statement_statement_safe_'4
  | Prod'iteration_statement_statement_safe_'3
  | Prod'iteration_statement_statement_safe_'2
  | Prod'iteration_statement_statement_safe_'1
  | Prod'iteration_statement_statement_safe_'0
  | Prod'iteration_statement_statement_dangerous_'13
  | Prod'iteration_statement_statement_dangerous_'12
  | Prod'iteration_statement_statement_dangerous_'11
  | Prod'iteration_statement_statement_dangerous_'10
  | Prod'iteration_statement_statement_dangerous_'9
  | Prod'iteration_statement_statement_dangerous_'8
  | Prod'iteration_statement_statement_dangerous_'7
  | Prod'iteration_statement_statement_dangerous_'6
  | Prod'iteration_statement_statement_dangerous_'5
  | Prod'iteration_statement_statement_dangerous_'4
  | Prod'iteration_statement_statement_dangerous_'3
  | Prod'iteration_statement_statement_dangerous_'2
  | Prod'iteration_statement_statement_dangerous_'1
  | Prod'iteration_statement_statement_dangerous_'0
  | Prod'initializer_list'3
  | Prod'initializer_list'2
  | Prod'initializer_list'1
  | Prod'initializer_list'0
  | Prod'init_declarator_list'1
  | Prod'init_declarator_list'0
  | Prod'init_declarator'1
  | Prod'init_declarator'0
  | Prod'inclusive_OR_expression'1
  | Prod'inclusive_OR_expression'0
  | Prod'identifier_list'1
  | Prod'identifier_list'0
  | Prod'generic_selection'0
  | Prod'generic_association'1
  | Prod'generic_association'0
  | Prod'generic_assoc_list'1
  | Prod'generic_assoc_list'0
  | Prod'gcc_attribute_word'2
  | Prod'gcc_attribute_word'1
  | Prod'gcc_attribute_word'0
  | Prod'gcc_attribute_list'1
  | Prod'gcc_attribute_list'0
  | Prod'gcc_attribute'3
  | Prod'gcc_attribute'2
  | Prod'gcc_attribute'1
  | Prod'gcc_attribute'0
  | Prod'function_specifier'1
  | Prod'function_specifier'0
  | Prod'function_definition'1
  | Prod'function_definition'0
  | Prod'external_declaration'2
  | Prod'external_declaration'1
  | Prod'external_declaration'0
  | Prod'expression_statement'1
  | Prod'expression_statement'0
  | Prod'expression'1
  | Prod'expression'0
  | Prod'exclusive_OR_expression'1
  | Prod'exclusive_OR_expression'0
  | Prod'equality_expression'2
  | Prod'equality_expression'1
  | Prod'equality_expression'0
  | Prod'enumerator_list'1
  | Prod'enumerator_list'0
  | Prod'enumerator'1
  | Prod'enumerator'0
  | Prod'enumeration_constant'0
  | Prod'enum_specifier'4
  | Prod'enum_specifier'3
  | Prod'enum_specifier'2
  | Prod'enum_specifier'1
  | Prod'enum_specifier'0
  | Prod'direct_declarator'11
  | Prod'direct_declarator'10
  | Prod'direct_declarator'9
  | Prod'direct_declarator'8
  | Prod'direct_declarator'7
  | Prod'direct_declarator'6
  | Prod'direct_declarator'5
  | Prod'direct_declarator'4
  | Prod'direct_declarator'3
  | Prod'direct_declarator'2
  | Prod'direct_declarator'1
  | Prod'direct_declarator'0
  | Prod'direct_abstract_declarator'18
  | Prod'direct_abstract_declarator'17
  | Prod'direct_abstract_declarator'16
  | Prod'direct_abstract_declarator'15
  | Prod'direct_abstract_declarator'14
  | Prod'direct_abstract_declarator'13
  | Prod'direct_abstract_declarator'12
  | Prod'direct_abstract_declarator'11
  | Prod'direct_abstract_declarator'10
  | Prod'direct_abstract_declarator'9
  | Prod'direct_abstract_declarator'8
  | Prod'direct_abstract_declarator'7
  | Prod'direct_abstract_declarator'6
  | Prod'direct_abstract_declarator'5
  | Prod'direct_abstract_declarator'4
  | Prod'direct_abstract_declarator'3
  | Prod'direct_abstract_declarator'2
  | Prod'direct_abstract_declarator'1
  | Prod'direct_abstract_declarator'0
  | Prod'designator_list'1
  | Prod'designator_list'0
  | Prod'designator'1
  | Prod'designator'0
  | Prod'designation'0
  | Prod'declarator_noattrend'1
  | Prod'declarator_noattrend'0
  | Prod'declarator'0
  | Prod'declaration_specifiers_typespec_opt'4
  | Prod'declaration_specifiers_typespec_opt'3
  | Prod'declaration_specifiers_typespec_opt'2
  | Prod'declaration_specifiers_typespec_opt'1
  | Prod'declaration_specifiers_typespec_opt'0
  | Prod'declaration_specifiers'4
  | Prod'declaration_specifiers'3
  | Prod'declaration_specifiers'2
  | Prod'declaration_specifiers'1
  | Prod'declaration_specifiers'0
  | Prod'declaration_list'1
  | Prod'declaration_list'0
  | Prod'declaration'2
  | Prod'declaration'1
  | Prod'declaration'0
  | Prod'constant_expression'0
  | Prod'conditional_expression'1
  | Prod'conditional_expression'0
  | Prod'compound_statement'1
  | Prod'compound_statement'0
  | Prod'cast_expression'1
  | Prod'cast_expression'0
  | Prod'c_initializer'2
  | Prod'c_initializer'1
  | Prod'c_initializer'0
  | Prod'block_item_list'1
  | Prod'block_item_list'0
  | Prod'block_item'2
  | Prod'block_item'1
  | Prod'block_item'0
  | Prod'attribute_specifier_list'1
  | Prod'attribute_specifier_list'0
  | Prod'attribute_specifier'3
  | Prod'attribute_specifier'2
  | Prod'attribute_specifier'1
  | Prod'attribute_specifier'0
  | Prod'assignment_operator'10
  | Prod'assignment_operator'9
  | Prod'assignment_operator'8
  | Prod'assignment_operator'7
  | Prod'assignment_operator'6
  | Prod'assignment_operator'5
  | Prod'assignment_operator'4
  | Prod'assignment_operator'3
  | Prod'assignment_operator'2
  | Prod'assignment_operator'1
  | Prod'assignment_operator'0
  | Prod'assignment_expression'1
  | Prod'assignment_expression'0
  | Prod'asm_statement'0
  | Prod'asm_operands_ne'1
  | Prod'asm_operands_ne'0
  | Prod'asm_operands'1
  | Prod'asm_operands'0
  | Prod'asm_operand'0
  | Prod'asm_op_name'1
  | Prod'asm_op_name'0
  | Prod'asm_flags'1
  | Prod'asm_flags'0
  | Prod'asm_attributes'2
  | Prod'asm_attributes'1
  | Prod'asm_attributes'0
  | Prod'asm_arguments'3
  | Prod'asm_arguments'2
  | Prod'asm_arguments'1
  | Prod'asm_arguments'0
  | Prod'argument_expression_list'1
  | Prod'argument_expression_list'0
  | Prod'additive_expression'2
  | Prod'additive_expression'1
  | Prod'additive_expression'0
  | Prod'abstract_declarator'2
  | Prod'abstract_declarator'1
  | Prod'abstract_declarator'0
  | Prod'AND_expression'1
  | Prod'AND_expression'0

/-- Coq `production`. -/
abbrev production := production'

/-- Coq `productionNum.inj` (0-based: Lean's `Numbered` bound is exclusive). -/
def productionInj : production → Nat
  | .Prod'unary_operator'5 => 0
  | .Prod'unary_operator'4 => 1
  | .Prod'unary_operator'3 => 2
  | .Prod'unary_operator'2 => 3
  | .Prod'unary_operator'1 => 4
  | .Prod'unary_operator'0 => 5
  | .Prod'unary_expression'6 => 6
  | .Prod'unary_expression'5 => 7
  | .Prod'unary_expression'4 => 8
  | .Prod'unary_expression'3 => 9
  | .Prod'unary_expression'2 => 10
  | .Prod'unary_expression'1 => 11
  | .Prod'unary_expression'0 => 12
  | .Prod'type_specifier'13 => 13
  | .Prod'type_specifier'12 => 14
  | .Prod'type_specifier'11 => 15
  | .Prod'type_specifier'10 => 16
  | .Prod'type_specifier'9 => 17
  | .Prod'type_specifier'8 => 18
  | .Prod'type_specifier'7 => 19
  | .Prod'type_specifier'6 => 20
  | .Prod'type_specifier'5 => 21
  | .Prod'type_specifier'4 => 22
  | .Prod'type_specifier'3 => 23
  | .Prod'type_specifier'2 => 24
  | .Prod'type_specifier'1 => 25
  | .Prod'type_specifier'0 => 26
  | .Prod'type_qualifier_noattr'2 => 27
  | .Prod'type_qualifier_noattr'1 => 28
  | .Prod'type_qualifier_noattr'0 => 29
  | .Prod'type_qualifier_list'1 => 30
  | .Prod'type_qualifier_list'0 => 31
  | .Prod'type_qualifier'1 => 32
  | .Prod'type_qualifier'0 => 33
  | .Prod'type_name'1 => 34
  | .Prod'type_name'0 => 35
  | .Prod'translation_unit_file'1 => 36
  | .Prod'translation_unit_file'0 => 37
  | .Prod'translation_unit'3 => 38
  | .Prod'translation_unit'2 => 39
  | .Prod'translation_unit'1 => 40
  | .Prod'translation_unit'0 => 41
  | .Prod'struct_or_union_specifier'2 => 42
  | .Prod'struct_or_union_specifier'1 => 43
  | .Prod'struct_or_union_specifier'0 => 44
  | .Prod'struct_or_union'1 => 45
  | .Prod'struct_or_union'0 => 46
  | .Prod'struct_declarator_list'1 => 47
  | .Prod'struct_declarator_list'0 => 48
  | .Prod'struct_declarator'2 => 49
  | .Prod'struct_declarator'1 => 50
  | .Prod'struct_declarator'0 => 51
  | .Prod'struct_declaration_list'1 => 52
  | .Prod'struct_declaration_list'0 => 53
  | .Prod'struct_declaration'2 => 54
  | .Prod'struct_declaration'1 => 55
  | .Prod'struct_declaration'0 => 56
  | .Prod'storage_class_specifier'4 => 57
  | .Prod'storage_class_specifier'3 => 58
  | .Prod'storage_class_specifier'2 => 59
  | .Prod'storage_class_specifier'1 => 60
  | .Prod'storage_class_specifier'0 => 61
  | .Prod'static_assert_declaration'0 => 62
  | .Prod'statement_safe'6 => 63
  | .Prod'statement_safe'5 => 64
  | .Prod'statement_safe'4 => 65
  | .Prod'statement_safe'3 => 66
  | .Prod'statement_safe'2 => 67
  | .Prod'statement_safe'1 => 68
  | .Prod'statement_safe'0 => 69
  | .Prod'statement_dangerous'6 => 70
  | .Prod'statement_dangerous'5 => 71
  | .Prod'statement_dangerous'4 => 72
  | .Prod'statement_dangerous'3 => 73
  | .Prod'statement_dangerous'2 => 74
  | .Prod'statement_dangerous'1 => 75
  | .Prod'statement_dangerous'0 => 76
  | .Prod'specifier_qualifier_list'3 => 77
  | .Prod'specifier_qualifier_list'2 => 78
  | .Prod'specifier_qualifier_list'1 => 79
  | .Prod'specifier_qualifier_list'0 => 80
  | .Prod'shift_expression'2 => 81
  | .Prod'shift_expression'1 => 82
  | .Prod'shift_expression'0 => 83
  | .Prod'selection_statement_safe'1 => 84
  | .Prod'selection_statement_safe'0 => 85
  | .Prod'selection_statement_dangerous'2 => 86
  | .Prod'selection_statement_dangerous'1 => 87
  | .Prod'selection_statement_dangerous'0 => 88
  | .Prod'relational_expression'4 => 89
  | .Prod'relational_expression'3 => 90
  | .Prod'relational_expression'2 => 91
  | .Prod'relational_expression'1 => 92
  | .Prod'relational_expression'0 => 93
  | .Prod'primary_expression'4 => 94
  | .Prod'primary_expression'3 => 95
  | .Prod'primary_expression'2 => 96
  | .Prod'primary_expression'1 => 97
  | .Prod'primary_expression'0 => 98
  | .Prod'postfix_expression'12 => 99
  | .Prod'postfix_expression'11 => 100
  | .Prod'postfix_expression'10 => 101
  | .Prod'postfix_expression'9 => 102
  | .Prod'postfix_expression'8 => 103
  | .Prod'postfix_expression'7 => 104
  | .Prod'postfix_expression'6 => 105
  | .Prod'postfix_expression'5 => 106
  | .Prod'postfix_expression'4 => 107
  | .Prod'postfix_expression'3 => 108
  | .Prod'postfix_expression'2 => 109
  | .Prod'postfix_expression'1 => 110
  | .Prod'postfix_expression'0 => 111
  | .Prod'pointer'3 => 112
  | .Prod'pointer'2 => 113
  | .Prod'pointer'1 => 114
  | .Prod'pointer'0 => 115
  | .Prod'parameter_type_list'1 => 116
  | .Prod'parameter_type_list'0 => 117
  | .Prod'parameter_list'1 => 118
  | .Prod'parameter_list'0 => 119
  | .Prod'parameter_declaration'2 => 120
  | .Prod'parameter_declaration'1 => 121
  | .Prod'parameter_declaration'0 => 122
  | .Prod'multiplicative_expression'3 => 123
  | .Prod'multiplicative_expression'2 => 124
  | .Prod'multiplicative_expression'1 => 125
  | .Prod'multiplicative_expression'0 => 126
  | .Prod'logical_OR_expression'1 => 127
  | .Prod'logical_OR_expression'0 => 128
  | .Prod'logical_AND_expression'1 => 129
  | .Prod'logical_AND_expression'0 => 130
  | .Prod'labeled_statement_statement_safe_'2 => 131
  | .Prod'labeled_statement_statement_safe_'1 => 132
  | .Prod'labeled_statement_statement_safe_'0 => 133
  | .Prod'labeled_statement_statement_dangerous_'2 => 134
  | .Prod'labeled_statement_statement_dangerous_'1 => 135
  | .Prod'labeled_statement_statement_dangerous_'0 => 136
  | .Prod'jump_statement'4 => 137
  | .Prod'jump_statement'3 => 138
  | .Prod'jump_statement'2 => 139
  | .Prod'jump_statement'1 => 140
  | .Prod'jump_statement'0 => 141
  | .Prod'iteration_statement_statement_safe_'13 => 142
  | .Prod'iteration_statement_statement_safe_'12 => 143
  | .Prod'iteration_statement_statement_safe_'11 => 144
  | .Prod'iteration_statement_statement_safe_'10 => 145
  | .Prod'iteration_statement_statement_safe_'9 => 146
  | .Prod'iteration_statement_statement_safe_'8 => 147
  | .Prod'iteration_statement_statement_safe_'7 => 148
  | .Prod'iteration_statement_statement_safe_'6 => 149
  | .Prod'iteration_statement_statement_safe_'5 => 150
  | .Prod'iteration_statement_statement_safe_'4 => 151
  | .Prod'iteration_statement_statement_safe_'3 => 152
  | .Prod'iteration_statement_statement_safe_'2 => 153
  | .Prod'iteration_statement_statement_safe_'1 => 154
  | .Prod'iteration_statement_statement_safe_'0 => 155
  | .Prod'iteration_statement_statement_dangerous_'13 => 156
  | .Prod'iteration_statement_statement_dangerous_'12 => 157
  | .Prod'iteration_statement_statement_dangerous_'11 => 158
  | .Prod'iteration_statement_statement_dangerous_'10 => 159
  | .Prod'iteration_statement_statement_dangerous_'9 => 160
  | .Prod'iteration_statement_statement_dangerous_'8 => 161
  | .Prod'iteration_statement_statement_dangerous_'7 => 162
  | .Prod'iteration_statement_statement_dangerous_'6 => 163
  | .Prod'iteration_statement_statement_dangerous_'5 => 164
  | .Prod'iteration_statement_statement_dangerous_'4 => 165
  | .Prod'iteration_statement_statement_dangerous_'3 => 166
  | .Prod'iteration_statement_statement_dangerous_'2 => 167
  | .Prod'iteration_statement_statement_dangerous_'1 => 168
  | .Prod'iteration_statement_statement_dangerous_'0 => 169
  | .Prod'initializer_list'3 => 170
  | .Prod'initializer_list'2 => 171
  | .Prod'initializer_list'1 => 172
  | .Prod'initializer_list'0 => 173
  | .Prod'init_declarator_list'1 => 174
  | .Prod'init_declarator_list'0 => 175
  | .Prod'init_declarator'1 => 176
  | .Prod'init_declarator'0 => 177
  | .Prod'inclusive_OR_expression'1 => 178
  | .Prod'inclusive_OR_expression'0 => 179
  | .Prod'identifier_list'1 => 180
  | .Prod'identifier_list'0 => 181
  | .Prod'generic_selection'0 => 182
  | .Prod'generic_association'1 => 183
  | .Prod'generic_association'0 => 184
  | .Prod'generic_assoc_list'1 => 185
  | .Prod'generic_assoc_list'0 => 186
  | .Prod'gcc_attribute_word'2 => 187
  | .Prod'gcc_attribute_word'1 => 188
  | .Prod'gcc_attribute_word'0 => 189
  | .Prod'gcc_attribute_list'1 => 190
  | .Prod'gcc_attribute_list'0 => 191
  | .Prod'gcc_attribute'3 => 192
  | .Prod'gcc_attribute'2 => 193
  | .Prod'gcc_attribute'1 => 194
  | .Prod'gcc_attribute'0 => 195
  | .Prod'function_specifier'1 => 196
  | .Prod'function_specifier'0 => 197
  | .Prod'function_definition'1 => 198
  | .Prod'function_definition'0 => 199
  | .Prod'external_declaration'2 => 200
  | .Prod'external_declaration'1 => 201
  | .Prod'external_declaration'0 => 202
  | .Prod'expression_statement'1 => 203
  | .Prod'expression_statement'0 => 204
  | .Prod'expression'1 => 205
  | .Prod'expression'0 => 206
  | .Prod'exclusive_OR_expression'1 => 207
  | .Prod'exclusive_OR_expression'0 => 208
  | .Prod'equality_expression'2 => 209
  | .Prod'equality_expression'1 => 210
  | .Prod'equality_expression'0 => 211
  | .Prod'enumerator_list'1 => 212
  | .Prod'enumerator_list'0 => 213
  | .Prod'enumerator'1 => 214
  | .Prod'enumerator'0 => 215
  | .Prod'enumeration_constant'0 => 216
  | .Prod'enum_specifier'4 => 217
  | .Prod'enum_specifier'3 => 218
  | .Prod'enum_specifier'2 => 219
  | .Prod'enum_specifier'1 => 220
  | .Prod'enum_specifier'0 => 221
  | .Prod'direct_declarator'11 => 222
  | .Prod'direct_declarator'10 => 223
  | .Prod'direct_declarator'9 => 224
  | .Prod'direct_declarator'8 => 225
  | .Prod'direct_declarator'7 => 226
  | .Prod'direct_declarator'6 => 227
  | .Prod'direct_declarator'5 => 228
  | .Prod'direct_declarator'4 => 229
  | .Prod'direct_declarator'3 => 230
  | .Prod'direct_declarator'2 => 231
  | .Prod'direct_declarator'1 => 232
  | .Prod'direct_declarator'0 => 233
  | .Prod'direct_abstract_declarator'18 => 234
  | .Prod'direct_abstract_declarator'17 => 235
  | .Prod'direct_abstract_declarator'16 => 236
  | .Prod'direct_abstract_declarator'15 => 237
  | .Prod'direct_abstract_declarator'14 => 238
  | .Prod'direct_abstract_declarator'13 => 239
  | .Prod'direct_abstract_declarator'12 => 240
  | .Prod'direct_abstract_declarator'11 => 241
  | .Prod'direct_abstract_declarator'10 => 242
  | .Prod'direct_abstract_declarator'9 => 243
  | .Prod'direct_abstract_declarator'8 => 244
  | .Prod'direct_abstract_declarator'7 => 245
  | .Prod'direct_abstract_declarator'6 => 246
  | .Prod'direct_abstract_declarator'5 => 247
  | .Prod'direct_abstract_declarator'4 => 248
  | .Prod'direct_abstract_declarator'3 => 249
  | .Prod'direct_abstract_declarator'2 => 250
  | .Prod'direct_abstract_declarator'1 => 251
  | .Prod'direct_abstract_declarator'0 => 252
  | .Prod'designator_list'1 => 253
  | .Prod'designator_list'0 => 254
  | .Prod'designator'1 => 255
  | .Prod'designator'0 => 256
  | .Prod'designation'0 => 257
  | .Prod'declarator_noattrend'1 => 258
  | .Prod'declarator_noattrend'0 => 259
  | .Prod'declarator'0 => 260
  | .Prod'declaration_specifiers_typespec_opt'4 => 261
  | .Prod'declaration_specifiers_typespec_opt'3 => 262
  | .Prod'declaration_specifiers_typespec_opt'2 => 263
  | .Prod'declaration_specifiers_typespec_opt'1 => 264
  | .Prod'declaration_specifiers_typespec_opt'0 => 265
  | .Prod'declaration_specifiers'4 => 266
  | .Prod'declaration_specifiers'3 => 267
  | .Prod'declaration_specifiers'2 => 268
  | .Prod'declaration_specifiers'1 => 269
  | .Prod'declaration_specifiers'0 => 270
  | .Prod'declaration_list'1 => 271
  | .Prod'declaration_list'0 => 272
  | .Prod'declaration'2 => 273
  | .Prod'declaration'1 => 274
  | .Prod'declaration'0 => 275
  | .Prod'constant_expression'0 => 276
  | .Prod'conditional_expression'1 => 277
  | .Prod'conditional_expression'0 => 278
  | .Prod'compound_statement'1 => 279
  | .Prod'compound_statement'0 => 280
  | .Prod'cast_expression'1 => 281
  | .Prod'cast_expression'0 => 282
  | .Prod'c_initializer'2 => 283
  | .Prod'c_initializer'1 => 284
  | .Prod'c_initializer'0 => 285
  | .Prod'block_item_list'1 => 286
  | .Prod'block_item_list'0 => 287
  | .Prod'block_item'2 => 288
  | .Prod'block_item'1 => 289
  | .Prod'block_item'0 => 290
  | .Prod'attribute_specifier_list'1 => 291
  | .Prod'attribute_specifier_list'0 => 292
  | .Prod'attribute_specifier'3 => 293
  | .Prod'attribute_specifier'2 => 294
  | .Prod'attribute_specifier'1 => 295
  | .Prod'attribute_specifier'0 => 296
  | .Prod'assignment_operator'10 => 297
  | .Prod'assignment_operator'9 => 298
  | .Prod'assignment_operator'8 => 299
  | .Prod'assignment_operator'7 => 300
  | .Prod'assignment_operator'6 => 301
  | .Prod'assignment_operator'5 => 302
  | .Prod'assignment_operator'4 => 303
  | .Prod'assignment_operator'3 => 304
  | .Prod'assignment_operator'2 => 305
  | .Prod'assignment_operator'1 => 306
  | .Prod'assignment_operator'0 => 307
  | .Prod'assignment_expression'1 => 308
  | .Prod'assignment_expression'0 => 309
  | .Prod'asm_statement'0 => 310
  | .Prod'asm_operands_ne'1 => 311
  | .Prod'asm_operands_ne'0 => 312
  | .Prod'asm_operands'1 => 313
  | .Prod'asm_operands'0 => 314
  | .Prod'asm_operand'0 => 315
  | .Prod'asm_op_name'1 => 316
  | .Prod'asm_op_name'0 => 317
  | .Prod'asm_flags'1 => 318
  | .Prod'asm_flags'0 => 319
  | .Prod'asm_attributes'2 => 320
  | .Prod'asm_attributes'1 => 321
  | .Prod'asm_attributes'0 => 322
  | .Prod'asm_arguments'3 => 323
  | .Prod'asm_arguments'2 => 324
  | .Prod'asm_arguments'1 => 325
  | .Prod'asm_arguments'0 => 326
  | .Prod'argument_expression_list'1 => 327
  | .Prod'argument_expression_list'0 => 328
  | .Prod'additive_expression'2 => 329
  | .Prod'additive_expression'1 => 330
  | .Prod'additive_expression'0 => 331
  | .Prod'abstract_declarator'2 => 332
  | .Prod'abstract_declarator'1 => 333
  | .Prod'abstract_declarator'0 => 334
  | .Prod'AND_expression'1 => 335
  | .Prod'AND_expression'0 => 336

/-- Coq `productionNum.surj`, as a balanced search tree over `Nat`
    (kernel-friendly: `Nat.decLt` is GMP-accelerated). -/
def productionSurj (n : Nat) : production :=
  if n < 168 then if n < 84 then if n < 42 then if n < 21 then if n < 10 then if n < 5 then if n < 2 then if n < 1 then .Prod'unary_operator'5 else .Prod'unary_operator'4 else if n < 3 then .Prod'unary_operator'3 else if n < 4 then .Prod'unary_operator'2 else .Prod'unary_operator'1 else if n < 7 then if n < 6 then .Prod'unary_operator'0 else .Prod'unary_expression'6 else if n < 8 then .Prod'unary_expression'5 else if n < 9 then .Prod'unary_expression'4 else .Prod'unary_expression'3 else if n < 15 then if n < 12 then if n < 11 then .Prod'unary_expression'2 else .Prod'unary_expression'1 else if n < 13 then .Prod'unary_expression'0 else if n < 14 then .Prod'type_specifier'13 else .Prod'type_specifier'12 else if n < 18 then if n < 16 then .Prod'type_specifier'11 else if n < 17 then .Prod'type_specifier'10 else .Prod'type_specifier'9 else if n < 19 then .Prod'type_specifier'8 else if n < 20 then .Prod'type_specifier'7 else .Prod'type_specifier'6 else if n < 31 then if n < 26 then if n < 23 then if n < 22 then .Prod'type_specifier'5 else .Prod'type_specifier'4 else if n < 24 then .Prod'type_specifier'3 else if n < 25 then .Prod'type_specifier'2 else .Prod'type_specifier'1 else if n < 28 then if n < 27 then .Prod'type_specifier'0 else .Prod'type_qualifier_noattr'2 else if n < 29 then .Prod'type_qualifier_noattr'1 else if n < 30 then .Prod'type_qualifier_noattr'0 else .Prod'type_qualifier_list'1 else if n < 36 then if n < 33 then if n < 32 then .Prod'type_qualifier_list'0 else .Prod'type_qualifier'1 else if n < 34 then .Prod'type_qualifier'0 else if n < 35 then .Prod'type_name'1 else .Prod'type_name'0 else if n < 39 then if n < 37 then .Prod'translation_unit_file'1 else if n < 38 then .Prod'translation_unit_file'0 else .Prod'translation_unit'3 else if n < 40 then .Prod'translation_unit'2 else if n < 41 then .Prod'translation_unit'1 else .Prod'translation_unit'0 else if n < 63 then if n < 52 then if n < 47 then if n < 44 then if n < 43 then .Prod'struct_or_union_specifier'2 else .Prod'struct_or_union_specifier'1 else if n < 45 then .Prod'struct_or_union_specifier'0 else if n < 46 then .Prod'struct_or_union'1 else .Prod'struct_or_union'0 else if n < 49 then if n < 48 then .Prod'struct_declarator_list'1 else .Prod'struct_declarator_list'0 else if n < 50 then .Prod'struct_declarator'2 else if n < 51 then .Prod'struct_declarator'1 else .Prod'struct_declarator'0 else if n < 57 then if n < 54 then if n < 53 then .Prod'struct_declaration_list'1 else .Prod'struct_declaration_list'0 else if n < 55 then .Prod'struct_declaration'2 else if n < 56 then .Prod'struct_declaration'1 else .Prod'struct_declaration'0 else if n < 60 then if n < 58 then .Prod'storage_class_specifier'4 else if n < 59 then .Prod'storage_class_specifier'3 else .Prod'storage_class_specifier'2 else if n < 61 then .Prod'storage_class_specifier'1 else if n < 62 then .Prod'storage_class_specifier'0 else .Prod'static_assert_declaration'0 else if n < 73 then if n < 68 then if n < 65 then if n < 64 then .Prod'statement_safe'6 else .Prod'statement_safe'5 else if n < 66 then .Prod'statement_safe'4 else if n < 67 then .Prod'statement_safe'3 else .Prod'statement_safe'2 else if n < 70 then if n < 69 then .Prod'statement_safe'1 else .Prod'statement_safe'0 else if n < 71 then .Prod'statement_dangerous'6 else if n < 72 then .Prod'statement_dangerous'5 else .Prod'statement_dangerous'4 else if n < 78 then if n < 75 then if n < 74 then .Prod'statement_dangerous'3 else .Prod'statement_dangerous'2 else if n < 76 then .Prod'statement_dangerous'1 else if n < 77 then .Prod'statement_dangerous'0 else .Prod'specifier_qualifier_list'3 else if n < 81 then if n < 79 then .Prod'specifier_qualifier_list'2 else if n < 80 then .Prod'specifier_qualifier_list'1 else .Prod'specifier_qualifier_list'0 else if n < 82 then .Prod'shift_expression'2 else if n < 83 then .Prod'shift_expression'1 else .Prod'shift_expression'0 else if n < 126 then if n < 105 then if n < 94 then if n < 89 then if n < 86 then if n < 85 then .Prod'selection_statement_safe'1 else .Prod'selection_statement_safe'0 else if n < 87 then .Prod'selection_statement_dangerous'2 else if n < 88 then .Prod'selection_statement_dangerous'1 else .Prod'selection_statement_dangerous'0 else if n < 91 then if n < 90 then .Prod'relational_expression'4 else .Prod'relational_expression'3 else if n < 92 then .Prod'relational_expression'2 else if n < 93 then .Prod'relational_expression'1 else .Prod'relational_expression'0 else if n < 99 then if n < 96 then if n < 95 then .Prod'primary_expression'4 else .Prod'primary_expression'3 else if n < 97 then .Prod'primary_expression'2 else if n < 98 then .Prod'primary_expression'1 else .Prod'primary_expression'0 else if n < 102 then if n < 100 then .Prod'postfix_expression'12 else if n < 101 then .Prod'postfix_expression'11 else .Prod'postfix_expression'10 else if n < 103 then .Prod'postfix_expression'9 else if n < 104 then .Prod'postfix_expression'8 else .Prod'postfix_expression'7 else if n < 115 then if n < 110 then if n < 107 then if n < 106 then .Prod'postfix_expression'6 else .Prod'postfix_expression'5 else if n < 108 then .Prod'postfix_expression'4 else if n < 109 then .Prod'postfix_expression'3 else .Prod'postfix_expression'2 else if n < 112 then if n < 111 then .Prod'postfix_expression'1 else .Prod'postfix_expression'0 else if n < 113 then .Prod'pointer'3 else if n < 114 then .Prod'pointer'2 else .Prod'pointer'1 else if n < 120 then if n < 117 then if n < 116 then .Prod'pointer'0 else .Prod'parameter_type_list'1 else if n < 118 then .Prod'parameter_type_list'0 else if n < 119 then .Prod'parameter_list'1 else .Prod'parameter_list'0 else if n < 123 then if n < 121 then .Prod'parameter_declaration'2 else if n < 122 then .Prod'parameter_declaration'1 else .Prod'parameter_declaration'0 else if n < 124 then .Prod'multiplicative_expression'3 else if n < 125 then .Prod'multiplicative_expression'2 else .Prod'multiplicative_expression'1 else if n < 147 then if n < 136 then if n < 131 then if n < 128 then if n < 127 then .Prod'multiplicative_expression'0 else .Prod'logical_OR_expression'1 else if n < 129 then .Prod'logical_OR_expression'0 else if n < 130 then .Prod'logical_AND_expression'1 else .Prod'logical_AND_expression'0 else if n < 133 then if n < 132 then .Prod'labeled_statement_statement_safe_'2 else .Prod'labeled_statement_statement_safe_'1 else if n < 134 then .Prod'labeled_statement_statement_safe_'0 else if n < 135 then .Prod'labeled_statement_statement_dangerous_'2 else .Prod'labeled_statement_statement_dangerous_'1 else if n < 141 then if n < 138 then if n < 137 then .Prod'labeled_statement_statement_dangerous_'0 else .Prod'jump_statement'4 else if n < 139 then .Prod'jump_statement'3 else if n < 140 then .Prod'jump_statement'2 else .Prod'jump_statement'1 else if n < 144 then if n < 142 then .Prod'jump_statement'0 else if n < 143 then .Prod'iteration_statement_statement_safe_'13 else .Prod'iteration_statement_statement_safe_'12 else if n < 145 then .Prod'iteration_statement_statement_safe_'11 else if n < 146 then .Prod'iteration_statement_statement_safe_'10 else .Prod'iteration_statement_statement_safe_'9 else if n < 157 then if n < 152 then if n < 149 then if n < 148 then .Prod'iteration_statement_statement_safe_'8 else .Prod'iteration_statement_statement_safe_'7 else if n < 150 then .Prod'iteration_statement_statement_safe_'6 else if n < 151 then .Prod'iteration_statement_statement_safe_'5 else .Prod'iteration_statement_statement_safe_'4 else if n < 154 then if n < 153 then .Prod'iteration_statement_statement_safe_'3 else .Prod'iteration_statement_statement_safe_'2 else if n < 155 then .Prod'iteration_statement_statement_safe_'1 else if n < 156 then .Prod'iteration_statement_statement_safe_'0 else .Prod'iteration_statement_statement_dangerous_'13 else if n < 162 then if n < 159 then if n < 158 then .Prod'iteration_statement_statement_dangerous_'12 else .Prod'iteration_statement_statement_dangerous_'11 else if n < 160 then .Prod'iteration_statement_statement_dangerous_'10 else if n < 161 then .Prod'iteration_statement_statement_dangerous_'9 else .Prod'iteration_statement_statement_dangerous_'8 else if n < 165 then if n < 163 then .Prod'iteration_statement_statement_dangerous_'7 else if n < 164 then .Prod'iteration_statement_statement_dangerous_'6 else .Prod'iteration_statement_statement_dangerous_'5 else if n < 166 then .Prod'iteration_statement_statement_dangerous_'4 else if n < 167 then .Prod'iteration_statement_statement_dangerous_'3 else .Prod'iteration_statement_statement_dangerous_'2 else if n < 252 then if n < 210 then if n < 189 then if n < 178 then if n < 173 then if n < 170 then if n < 169 then .Prod'iteration_statement_statement_dangerous_'1 else .Prod'iteration_statement_statement_dangerous_'0 else if n < 171 then .Prod'initializer_list'3 else if n < 172 then .Prod'initializer_list'2 else .Prod'initializer_list'1 else if n < 175 then if n < 174 then .Prod'initializer_list'0 else .Prod'init_declarator_list'1 else if n < 176 then .Prod'init_declarator_list'0 else if n < 177 then .Prod'init_declarator'1 else .Prod'init_declarator'0 else if n < 183 then if n < 180 then if n < 179 then .Prod'inclusive_OR_expression'1 else .Prod'inclusive_OR_expression'0 else if n < 181 then .Prod'identifier_list'1 else if n < 182 then .Prod'identifier_list'0 else .Prod'generic_selection'0 else if n < 186 then if n < 184 then .Prod'generic_association'1 else if n < 185 then .Prod'generic_association'0 else .Prod'generic_assoc_list'1 else if n < 187 then .Prod'generic_assoc_list'0 else if n < 188 then .Prod'gcc_attribute_word'2 else .Prod'gcc_attribute_word'1 else if n < 199 then if n < 194 then if n < 191 then if n < 190 then .Prod'gcc_attribute_word'0 else .Prod'gcc_attribute_list'1 else if n < 192 then .Prod'gcc_attribute_list'0 else if n < 193 then .Prod'gcc_attribute'3 else .Prod'gcc_attribute'2 else if n < 196 then if n < 195 then .Prod'gcc_attribute'1 else .Prod'gcc_attribute'0 else if n < 197 then .Prod'function_specifier'1 else if n < 198 then .Prod'function_specifier'0 else .Prod'function_definition'1 else if n < 204 then if n < 201 then if n < 200 then .Prod'function_definition'0 else .Prod'external_declaration'2 else if n < 202 then .Prod'external_declaration'1 else if n < 203 then .Prod'external_declaration'0 else .Prod'expression_statement'1 else if n < 207 then if n < 205 then .Prod'expression_statement'0 else if n < 206 then .Prod'expression'1 else .Prod'expression'0 else if n < 208 then .Prod'exclusive_OR_expression'1 else if n < 209 then .Prod'exclusive_OR_expression'0 else .Prod'equality_expression'2 else if n < 231 then if n < 220 then if n < 215 then if n < 212 then if n < 211 then .Prod'equality_expression'1 else .Prod'equality_expression'0 else if n < 213 then .Prod'enumerator_list'1 else if n < 214 then .Prod'enumerator_list'0 else .Prod'enumerator'1 else if n < 217 then if n < 216 then .Prod'enumerator'0 else .Prod'enumeration_constant'0 else if n < 218 then .Prod'enum_specifier'4 else if n < 219 then .Prod'enum_specifier'3 else .Prod'enum_specifier'2 else if n < 225 then if n < 222 then if n < 221 then .Prod'enum_specifier'1 else .Prod'enum_specifier'0 else if n < 223 then .Prod'direct_declarator'11 else if n < 224 then .Prod'direct_declarator'10 else .Prod'direct_declarator'9 else if n < 228 then if n < 226 then .Prod'direct_declarator'8 else if n < 227 then .Prod'direct_declarator'7 else .Prod'direct_declarator'6 else if n < 229 then .Prod'direct_declarator'5 else if n < 230 then .Prod'direct_declarator'4 else .Prod'direct_declarator'3 else if n < 241 then if n < 236 then if n < 233 then if n < 232 then .Prod'direct_declarator'2 else .Prod'direct_declarator'1 else if n < 234 then .Prod'direct_declarator'0 else if n < 235 then .Prod'direct_abstract_declarator'18 else .Prod'direct_abstract_declarator'17 else if n < 238 then if n < 237 then .Prod'direct_abstract_declarator'16 else .Prod'direct_abstract_declarator'15 else if n < 239 then .Prod'direct_abstract_declarator'14 else if n < 240 then .Prod'direct_abstract_declarator'13 else .Prod'direct_abstract_declarator'12 else if n < 246 then if n < 243 then if n < 242 then .Prod'direct_abstract_declarator'11 else .Prod'direct_abstract_declarator'10 else if n < 244 then .Prod'direct_abstract_declarator'9 else if n < 245 then .Prod'direct_abstract_declarator'8 else .Prod'direct_abstract_declarator'7 else if n < 249 then if n < 247 then .Prod'direct_abstract_declarator'6 else if n < 248 then .Prod'direct_abstract_declarator'5 else .Prod'direct_abstract_declarator'4 else if n < 250 then .Prod'direct_abstract_declarator'3 else if n < 251 then .Prod'direct_abstract_declarator'2 else .Prod'direct_abstract_declarator'1 else if n < 294 then if n < 273 then if n < 262 then if n < 257 then if n < 254 then if n < 253 then .Prod'direct_abstract_declarator'0 else .Prod'designator_list'1 else if n < 255 then .Prod'designator_list'0 else if n < 256 then .Prod'designator'1 else .Prod'designator'0 else if n < 259 then if n < 258 then .Prod'designation'0 else .Prod'declarator_noattrend'1 else if n < 260 then .Prod'declarator_noattrend'0 else if n < 261 then .Prod'declarator'0 else .Prod'declaration_specifiers_typespec_opt'4 else if n < 267 then if n < 264 then if n < 263 then .Prod'declaration_specifiers_typespec_opt'3 else .Prod'declaration_specifiers_typespec_opt'2 else if n < 265 then .Prod'declaration_specifiers_typespec_opt'1 else if n < 266 then .Prod'declaration_specifiers_typespec_opt'0 else .Prod'declaration_specifiers'4 else if n < 270 then if n < 268 then .Prod'declaration_specifiers'3 else if n < 269 then .Prod'declaration_specifiers'2 else .Prod'declaration_specifiers'1 else if n < 271 then .Prod'declaration_specifiers'0 else if n < 272 then .Prod'declaration_list'1 else .Prod'declaration_list'0 else if n < 283 then if n < 278 then if n < 275 then if n < 274 then .Prod'declaration'2 else .Prod'declaration'1 else if n < 276 then .Prod'declaration'0 else if n < 277 then .Prod'constant_expression'0 else .Prod'conditional_expression'1 else if n < 280 then if n < 279 then .Prod'conditional_expression'0 else .Prod'compound_statement'1 else if n < 281 then .Prod'compound_statement'0 else if n < 282 then .Prod'cast_expression'1 else .Prod'cast_expression'0 else if n < 288 then if n < 285 then if n < 284 then .Prod'c_initializer'2 else .Prod'c_initializer'1 else if n < 286 then .Prod'c_initializer'0 else if n < 287 then .Prod'block_item_list'1 else .Prod'block_item_list'0 else if n < 291 then if n < 289 then .Prod'block_item'2 else if n < 290 then .Prod'block_item'1 else .Prod'block_item'0 else if n < 292 then .Prod'attribute_specifier_list'1 else if n < 293 then .Prod'attribute_specifier_list'0 else .Prod'attribute_specifier'3 else if n < 315 then if n < 304 then if n < 299 then if n < 296 then if n < 295 then .Prod'attribute_specifier'2 else .Prod'attribute_specifier'1 else if n < 297 then .Prod'attribute_specifier'0 else if n < 298 then .Prod'assignment_operator'10 else .Prod'assignment_operator'9 else if n < 301 then if n < 300 then .Prod'assignment_operator'8 else .Prod'assignment_operator'7 else if n < 302 then .Prod'assignment_operator'6 else if n < 303 then .Prod'assignment_operator'5 else .Prod'assignment_operator'4 else if n < 309 then if n < 306 then if n < 305 then .Prod'assignment_operator'3 else .Prod'assignment_operator'2 else if n < 307 then .Prod'assignment_operator'1 else if n < 308 then .Prod'assignment_operator'0 else .Prod'assignment_expression'1 else if n < 312 then if n < 310 then .Prod'assignment_expression'0 else if n < 311 then .Prod'asm_statement'0 else .Prod'asm_operands_ne'1 else if n < 313 then .Prod'asm_operands_ne'0 else if n < 314 then .Prod'asm_operands'1 else .Prod'asm_operands'0 else if n < 326 then if n < 320 then if n < 317 then if n < 316 then .Prod'asm_operand'0 else .Prod'asm_op_name'1 else if n < 318 then .Prod'asm_op_name'0 else if n < 319 then .Prod'asm_flags'1 else .Prod'asm_flags'0 else if n < 323 then if n < 321 then .Prod'asm_attributes'2 else if n < 322 then .Prod'asm_attributes'1 else .Prod'asm_attributes'0 else if n < 324 then .Prod'asm_arguments'3 else if n < 325 then .Prod'asm_arguments'2 else .Prod'asm_arguments'1 else if n < 331 then if n < 328 then if n < 327 then .Prod'asm_arguments'0 else .Prod'argument_expression_list'1 else if n < 329 then .Prod'argument_expression_list'0 else if n < 330 then .Prod'additive_expression'2 else .Prod'additive_expression'1 else if n < 334 then if n < 332 then .Prod'additive_expression'0 else if n < 333 then .Prod'abstract_declarator'2 else .Prod'abstract_declarator'1 else if n < 335 then .Prod'abstract_declarator'0 else if n < 336 then .Prod'AND_expression'1 else .Prod'AND_expression'0

/-- Coq `productionNum`. -/
instance productionNum : Numbered production where
  inj := productionInj
  surj := productionSurj
  surj_inj_compat x := by cases x <;> rfl
  inj_bound := 337
  inj_bound_spec x := by cases x <;> decide

/-- Coq `ProductionAlph`. -/
instance productionAlph : Alphabet production := NumberedAlphabet

end LCC.Cparser.Parser
