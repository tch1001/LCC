/-
  LCC — Lean C Compiler
  GENERATED FILE — DO NOT EDIT.
  Regenerate with `tools/translate_parser.py` (translates the
  menhir-generated `cparser/Parser.v` of CompCert).

  States of the LR(1) automaton, `nullable_nterm`, `first_nterm`,
  `last_symb_of_non_init_state` and `start_nt` (Coq: module `Aut`).
-/

import LCC.Cparser.Parser_tables2

set_option linter.unusedVariables false

namespace LCC.Cparser.Parser

open LCC.MenhirLib

/-- Coq `nullable_nterm`. -/
def nullable_nterm : nonterminal → Bool
  | .unary_operator'nt => false
  | .unary_expression'nt => false
  | .type_specifier'nt => false
  | .type_qualifier_noattr'nt => false
  | .type_qualifier_list'nt => false
  | .type_qualifier'nt => false
  | .type_name'nt => false
  | .translation_unit_file'nt => false
  | .translation_unit'nt => false
  | .struct_or_union_specifier'nt => false
  | .struct_or_union'nt => false
  | .struct_declarator_list'nt => false
  | .struct_declarator'nt => false
  | .struct_declaration_list'nt => true
  | .struct_declaration'nt => false
  | .storage_class_specifier'nt => false
  | .static_assert_declaration'nt => false
  | .statement_safe'nt => false
  | .statement_dangerous'nt => false
  | .specifier_qualifier_list'nt => false
  | .shift_expression'nt => false
  | .selection_statement_safe'nt => false
  | .selection_statement_dangerous'nt => false
  | .relational_expression'nt => false
  | .primary_expression'nt => false
  | .postfix_expression'nt => false
  | .pointer'nt => false
  | .parameter_type_list'nt => false
  | .parameter_list'nt => false
  | .parameter_declaration'nt => false
  | .multiplicative_expression'nt => false
  | .logical_OR_expression'nt => false
  | .logical_AND_expression'nt => false
  | .labeled_statement_statement_safe_'nt => false
  | .labeled_statement_statement_dangerous_'nt => false
  | .jump_statement'nt => false
  | .iteration_statement_statement_safe_'nt => false
  | .iteration_statement_statement_dangerous_'nt => false
  | .initializer_list'nt => false
  | .init_declarator_list'nt => false
  | .init_declarator'nt => false
  | .inclusive_OR_expression'nt => false
  | .identifier_list'nt => false
  | .generic_selection'nt => false
  | .generic_association'nt => false
  | .generic_assoc_list'nt => false
  | .gcc_attribute_word'nt => false
  | .gcc_attribute_list'nt => true
  | .gcc_attribute'nt => true
  | .function_specifier'nt => false
  | .function_definition'nt => false
  | .external_declaration'nt => false
  | .expression_statement'nt => false
  | .expression'nt => false
  | .exclusive_OR_expression'nt => false
  | .equality_expression'nt => false
  | .enumerator_list'nt => false
  | .enumerator'nt => false
  | .enumeration_constant'nt => false
  | .enum_specifier'nt => false
  | .direct_declarator'nt => false
  | .direct_abstract_declarator'nt => false
  | .designator_list'nt => false
  | .designator'nt => false
  | .designation'nt => false
  | .declarator_noattrend'nt => false
  | .declarator'nt => false
  | .declaration_specifiers_typespec_opt'nt => true
  | .declaration_specifiers'nt => false
  | .declaration_list'nt => false
  | .declaration'nt => false
  | .constant_expression'nt => false
  | .conditional_expression'nt => false
  | .compound_statement'nt => false
  | .cast_expression'nt => false
  | .c_initializer'nt => false
  | .block_item_list'nt => false
  | .block_item'nt => false
  | .attribute_specifier_list'nt => true
  | .attribute_specifier'nt => false
  | .assignment_operator'nt => false
  | .assignment_expression'nt => false
  | .asm_statement'nt => false
  | .asm_operands_ne'nt => false
  | .asm_operands'nt => true
  | .asm_operand'nt => false
  | .asm_op_name'nt => true
  | .asm_flags'nt => false
  | .asm_attributes'nt => true
  | .asm_arguments'nt => true
  | .argument_expression_list'nt => false
  | .additive_expression'nt => false
  | .abstract_declarator'nt => false
  | .AND_expression'nt => false

/-- Coq `first_nterm`. -/
def first_nterm : nonterminal → List terminal
  | .unary_operator'nt => [.TILDE't, .STAR't, .PLUS't, .MINUS't, .BANG't, .AND't]
  | .unary_expression'nt => [.VAR_NAME't, .TILDE't, .STRING_LITERAL't, .STAR't, .SIZEOF't, .PLUS't, .MINUS't, .LPAREN't, .INC't, .GENERIC't, .DEC't, .CONSTANT't, .BUILTIN_VA_ARG't, .BUILTIN_OFFSETOF't, .BANG't, .AND't, .ALIGNOF't]
  | .type_specifier'nt => [.VOID't, .UNSIGNED't, .UNION't, .UNDERSCORE_BOOL't, .TYPEDEF_NAME't, .STRUCT't, .SIGNED't, .SHORT't, .LONG't, .INT't, .FLOAT16't, .FLOAT't, .ENUM't, .DOUBLE't, .CHAR't]
  | .type_qualifier_noattr'nt => [.VOLATILE't, .RESTRICT't, .CONST't]
  | .type_qualifier_list'nt => [.VOLATILE't, .RESTRICT't, .PACKED't, .CONST't, .ATTRIBUTE't, .ALIGNAS't]
  | .type_qualifier'nt => [.VOLATILE't, .RESTRICT't, .PACKED't, .CONST't, .ATTRIBUTE't, .ALIGNAS't]
  | .type_name'nt => [.VOLATILE't, .VOID't, .UNSIGNED't, .UNION't, .UNDERSCORE_BOOL't, .TYPEDEF_NAME't, .STRUCT't, .SIGNED't, .SHORT't, .RESTRICT't, .PACKED't, .LONG't, .INT't, .FLOAT16't, .FLOAT't, .ENUM't, .DOUBLE't, .CONST't, .CHAR't, .ATTRIBUTE't, .ALIGNAS't]
  | .translation_unit_file'nt => [.VOLATILE't, .VOID't, .UNSIGNED't, .UNION't, .UNDERSCORE_BOOL't, .TYPEDEF_NAME't, .TYPEDEF't, .STRUCT't, .STATIC_ASSERT't, .STATIC't, .SIGNED't, .SHORT't, .SEMICOLON't, .RESTRICT't, .REGISTER't, .PRAGMA't, .PACKED't, .NORETURN't, .LONG't, .INT't, .INLINE't, .FLOAT16't, .FLOAT't, .EXTERN't, .EOF't, .ENUM't, .DOUBLE't, .CONST't, .CHAR't, .AUTO't, .ATTRIBUTE't, .ALIGNAS't]
  | .translation_unit'nt => [.VOLATILE't, .VOID't, .UNSIGNED't, .UNION't, .UNDERSCORE_BOOL't, .TYPEDEF_NAME't, .TYPEDEF't, .STRUCT't, .STATIC_ASSERT't, .STATIC't, .SIGNED't, .SHORT't, .SEMICOLON't, .RESTRICT't, .REGISTER't, .PRAGMA't, .PACKED't, .NORETURN't, .LONG't, .INT't, .INLINE't, .FLOAT16't, .FLOAT't, .EXTERN't, .ENUM't, .DOUBLE't, .CONST't, .CHAR't, .AUTO't, .ATTRIBUTE't, .ALIGNAS't]
  | .struct_or_union_specifier'nt => [.UNION't, .STRUCT't]
  | .struct_or_union'nt => [.UNION't, .STRUCT't]
  | .struct_declarator_list'nt => [.VAR_NAME't, .STAR't, .LPAREN't, .COLON't]
  | .struct_declarator'nt => [.VAR_NAME't, .STAR't, .LPAREN't, .COLON't]
  | .struct_declaration_list'nt => [.VOLATILE't, .VOID't, .UNSIGNED't, .UNION't, .UNDERSCORE_BOOL't, .TYPEDEF_NAME't, .STRUCT't, .STATIC_ASSERT't, .SIGNED't, .SHORT't, .RESTRICT't, .PACKED't, .LONG't, .INT't, .FLOAT16't, .FLOAT't, .ENUM't, .DOUBLE't, .CONST't, .CHAR't, .ATTRIBUTE't, .ALIGNAS't]
  | .struct_declaration'nt => [.VOLATILE't, .VOID't, .UNSIGNED't, .UNION't, .UNDERSCORE_BOOL't, .TYPEDEF_NAME't, .STRUCT't, .STATIC_ASSERT't, .SIGNED't, .SHORT't, .RESTRICT't, .PACKED't, .LONG't, .INT't, .FLOAT16't, .FLOAT't, .ENUM't, .DOUBLE't, .CONST't, .CHAR't, .ATTRIBUTE't, .ALIGNAS't]
  | .storage_class_specifier'nt => [.TYPEDEF't, .STATIC't, .REGISTER't, .EXTERN't, .AUTO't]
  | .static_assert_declaration'nt => [.STATIC_ASSERT't]
  | .statement_safe'nt => [.WHILE't, .VAR_NAME't, .TILDE't, .SWITCH't, .STRING_LITERAL't, .STAR't, .SIZEOF't, .SEMICOLON't, .RETURN't, .PLUS't, .OTHER_NAME't, .MINUS't, .LPAREN't, .LBRACE't, .INC't, .IF_'t, .GOTO't, .GENERIC't, .FOR't, .DO't, .DEFAULT't, .DEC't, .CONTINUE't, .CONSTANT't, .CASE't, .BUILTIN_VA_ARG't, .BUILTIN_OFFSETOF't, .BREAK't, .BANG't, .ASM't, .AND't, .ALIGNOF't]
  | .statement_dangerous'nt => [.WHILE't, .VAR_NAME't, .TILDE't, .SWITCH't, .STRING_LITERAL't, .STAR't, .SIZEOF't, .SEMICOLON't, .RETURN't, .PLUS't, .OTHER_NAME't, .MINUS't, .LPAREN't, .LBRACE't, .INC't, .IF_'t, .GOTO't, .GENERIC't, .FOR't, .DO't, .DEFAULT't, .DEC't, .CONTINUE't, .CONSTANT't, .CASE't, .BUILTIN_VA_ARG't, .BUILTIN_OFFSETOF't, .BREAK't, .BANG't, .ASM't, .AND't, .ALIGNOF't]
  | .specifier_qualifier_list'nt => [.VOLATILE't, .VOID't, .UNSIGNED't, .UNION't, .UNDERSCORE_BOOL't, .TYPEDEF_NAME't, .STRUCT't, .SIGNED't, .SHORT't, .RESTRICT't, .PACKED't, .LONG't, .INT't, .FLOAT16't, .FLOAT't, .ENUM't, .DOUBLE't, .CONST't, .CHAR't, .ATTRIBUTE't, .ALIGNAS't]
  | .shift_expression'nt => [.VAR_NAME't, .TILDE't, .STRING_LITERAL't, .STAR't, .SIZEOF't, .PLUS't, .MINUS't, .LPAREN't, .INC't, .GENERIC't, .DEC't, .CONSTANT't, .BUILTIN_VA_ARG't, .BUILTIN_OFFSETOF't, .BANG't, .AND't, .ALIGNOF't]
  | .selection_statement_safe'nt => [.SWITCH't, .IF_'t]
  | .selection_statement_dangerous'nt => [.SWITCH't, .IF_'t]
  | .relational_expression'nt => [.VAR_NAME't, .TILDE't, .STRING_LITERAL't, .STAR't, .SIZEOF't, .PLUS't, .MINUS't, .LPAREN't, .INC't, .GENERIC't, .DEC't, .CONSTANT't, .BUILTIN_VA_ARG't, .BUILTIN_OFFSETOF't, .BANG't, .AND't, .ALIGNOF't]
  | .primary_expression'nt => [.VAR_NAME't, .STRING_LITERAL't, .LPAREN't, .GENERIC't, .CONSTANT't]
  | .postfix_expression'nt => [.VAR_NAME't, .STRING_LITERAL't, .LPAREN't, .GENERIC't, .CONSTANT't, .BUILTIN_VA_ARG't, .BUILTIN_OFFSETOF't]
  | .pointer'nt => [.STAR't]
  | .parameter_type_list'nt => [.VOLATILE't, .VOID't, .UNSIGNED't, .UNION't, .UNDERSCORE_BOOL't, .TYPEDEF_NAME't, .TYPEDEF't, .STRUCT't, .STATIC't, .SIGNED't, .SHORT't, .RESTRICT't, .REGISTER't, .PACKED't, .NORETURN't, .LONG't, .INT't, .INLINE't, .FLOAT16't, .FLOAT't, .EXTERN't, .ENUM't, .DOUBLE't, .CONST't, .CHAR't, .AUTO't, .ATTRIBUTE't, .ALIGNAS't]
  | .parameter_list'nt => [.VOLATILE't, .VOID't, .UNSIGNED't, .UNION't, .UNDERSCORE_BOOL't, .TYPEDEF_NAME't, .TYPEDEF't, .STRUCT't, .STATIC't, .SIGNED't, .SHORT't, .RESTRICT't, .REGISTER't, .PACKED't, .NORETURN't, .LONG't, .INT't, .INLINE't, .FLOAT16't, .FLOAT't, .EXTERN't, .ENUM't, .DOUBLE't, .CONST't, .CHAR't, .AUTO't, .ATTRIBUTE't, .ALIGNAS't]
  | .parameter_declaration'nt => [.VOLATILE't, .VOID't, .UNSIGNED't, .UNION't, .UNDERSCORE_BOOL't, .TYPEDEF_NAME't, .TYPEDEF't, .STRUCT't, .STATIC't, .SIGNED't, .SHORT't, .RESTRICT't, .REGISTER't, .PACKED't, .NORETURN't, .LONG't, .INT't, .INLINE't, .FLOAT16't, .FLOAT't, .EXTERN't, .ENUM't, .DOUBLE't, .CONST't, .CHAR't, .AUTO't, .ATTRIBUTE't, .ALIGNAS't]
  | .multiplicative_expression'nt => [.VAR_NAME't, .TILDE't, .STRING_LITERAL't, .STAR't, .SIZEOF't, .PLUS't, .MINUS't, .LPAREN't, .INC't, .GENERIC't, .DEC't, .CONSTANT't, .BUILTIN_VA_ARG't, .BUILTIN_OFFSETOF't, .BANG't, .AND't, .ALIGNOF't]
  | .logical_OR_expression'nt => [.VAR_NAME't, .TILDE't, .STRING_LITERAL't, .STAR't, .SIZEOF't, .PLUS't, .MINUS't, .LPAREN't, .INC't, .GENERIC't, .DEC't, .CONSTANT't, .BUILTIN_VA_ARG't, .BUILTIN_OFFSETOF't, .BANG't, .AND't, .ALIGNOF't]
  | .logical_AND_expression'nt => [.VAR_NAME't, .TILDE't, .STRING_LITERAL't, .STAR't, .SIZEOF't, .PLUS't, .MINUS't, .LPAREN't, .INC't, .GENERIC't, .DEC't, .CONSTANT't, .BUILTIN_VA_ARG't, .BUILTIN_OFFSETOF't, .BANG't, .AND't, .ALIGNOF't]
  | .labeled_statement_statement_safe_'nt => [.OTHER_NAME't, .DEFAULT't, .CASE't]
  | .labeled_statement_statement_dangerous_'nt => [.OTHER_NAME't, .DEFAULT't, .CASE't]
  | .jump_statement'nt => [.RETURN't, .GOTO't, .CONTINUE't, .BREAK't]
  | .iteration_statement_statement_safe_'nt => [.WHILE't, .FOR't, .DO't]
  | .iteration_statement_statement_dangerous_'nt => [.WHILE't, .FOR't, .DO't]
  | .initializer_list'nt => [.VAR_NAME't, .TILDE't, .STRING_LITERAL't, .STAR't, .SIZEOF't, .PLUS't, .MINUS't, .LPAREN't, .LBRACK't, .LBRACE't, .INC't, .GENERIC't, .DOT't, .DEC't, .CONSTANT't, .BUILTIN_VA_ARG't, .BUILTIN_OFFSETOF't, .BANG't, .AND't, .ALIGNOF't]
  | .init_declarator_list'nt => [.VAR_NAME't, .STAR't, .LPAREN't]
  | .init_declarator'nt => [.VAR_NAME't, .STAR't, .LPAREN't]
  | .inclusive_OR_expression'nt => [.VAR_NAME't, .TILDE't, .STRING_LITERAL't, .STAR't, .SIZEOF't, .PLUS't, .MINUS't, .LPAREN't, .INC't, .GENERIC't, .DEC't, .CONSTANT't, .BUILTIN_VA_ARG't, .BUILTIN_OFFSETOF't, .BANG't, .AND't, .ALIGNOF't]
  | .identifier_list'nt => [.VAR_NAME't]
  | .generic_selection'nt => [.GENERIC't]
  | .generic_association'nt => [.VOLATILE't, .VOID't, .UNSIGNED't, .UNION't, .UNDERSCORE_BOOL't, .TYPEDEF_NAME't, .STRUCT't, .SIGNED't, .SHORT't, .RESTRICT't, .PACKED't, .LONG't, .INT't, .FLOAT16't, .FLOAT't, .ENUM't, .DOUBLE't, .DEFAULT't, .CONST't, .CHAR't, .ATTRIBUTE't, .ALIGNAS't]
  | .generic_assoc_list'nt => [.VOLATILE't, .VOID't, .UNSIGNED't, .UNION't, .UNDERSCORE_BOOL't, .TYPEDEF_NAME't, .STRUCT't, .SIGNED't, .SHORT't, .RESTRICT't, .PACKED't, .LONG't, .INT't, .FLOAT16't, .FLOAT't, .ENUM't, .DOUBLE't, .DEFAULT't, .CONST't, .CHAR't, .ATTRIBUTE't, .ALIGNAS't]
  | .gcc_attribute_word'nt => [.PACKED't, .OTHER_NAME't, .CONST't]
  | .gcc_attribute_list'nt => [.PACKED't, .OTHER_NAME't, .CONST't, .COMMA't]
  | .gcc_attribute'nt => [.PACKED't, .OTHER_NAME't, .CONST't]
  | .function_specifier'nt => [.NORETURN't, .INLINE't]
  | .function_definition'nt => [.VOLATILE't, .VOID't, .UNSIGNED't, .UNION't, .UNDERSCORE_BOOL't, .TYPEDEF_NAME't, .TYPEDEF't, .STRUCT't, .STATIC't, .SIGNED't, .SHORT't, .RESTRICT't, .REGISTER't, .PACKED't, .NORETURN't, .LONG't, .INT't, .INLINE't, .FLOAT16't, .FLOAT't, .EXTERN't, .ENUM't, .DOUBLE't, .CONST't, .CHAR't, .AUTO't, .ATTRIBUTE't, .ALIGNAS't]
  | .external_declaration'nt => [.VOLATILE't, .VOID't, .UNSIGNED't, .UNION't, .UNDERSCORE_BOOL't, .TYPEDEF_NAME't, .TYPEDEF't, .STRUCT't, .STATIC_ASSERT't, .STATIC't, .SIGNED't, .SHORT't, .RESTRICT't, .REGISTER't, .PRAGMA't, .PACKED't, .NORETURN't, .LONG't, .INT't, .INLINE't, .FLOAT16't, .FLOAT't, .EXTERN't, .ENUM't, .DOUBLE't, .CONST't, .CHAR't, .AUTO't, .ATTRIBUTE't, .ALIGNAS't]
  | .expression_statement'nt => [.VAR_NAME't, .TILDE't, .STRING_LITERAL't, .STAR't, .SIZEOF't, .SEMICOLON't, .PLUS't, .MINUS't, .LPAREN't, .INC't, .GENERIC't, .DEC't, .CONSTANT't, .BUILTIN_VA_ARG't, .BUILTIN_OFFSETOF't, .BANG't, .AND't, .ALIGNOF't]
  | .expression'nt => [.VAR_NAME't, .TILDE't, .STRING_LITERAL't, .STAR't, .SIZEOF't, .PLUS't, .MINUS't, .LPAREN't, .INC't, .GENERIC't, .DEC't, .CONSTANT't, .BUILTIN_VA_ARG't, .BUILTIN_OFFSETOF't, .BANG't, .AND't, .ALIGNOF't]
  | .exclusive_OR_expression'nt => [.VAR_NAME't, .TILDE't, .STRING_LITERAL't, .STAR't, .SIZEOF't, .PLUS't, .MINUS't, .LPAREN't, .INC't, .GENERIC't, .DEC't, .CONSTANT't, .BUILTIN_VA_ARG't, .BUILTIN_OFFSETOF't, .BANG't, .AND't, .ALIGNOF't]
  | .equality_expression'nt => [.VAR_NAME't, .TILDE't, .STRING_LITERAL't, .STAR't, .SIZEOF't, .PLUS't, .MINUS't, .LPAREN't, .INC't, .GENERIC't, .DEC't, .CONSTANT't, .BUILTIN_VA_ARG't, .BUILTIN_OFFSETOF't, .BANG't, .AND't, .ALIGNOF't]
  | .enumerator_list'nt => [.VAR_NAME't]
  | .enumerator'nt => [.VAR_NAME't]
  | .enumeration_constant'nt => [.VAR_NAME't]
  | .enum_specifier'nt => [.ENUM't]
  | .direct_declarator'nt => [.VAR_NAME't, .LPAREN't]
  | .direct_abstract_declarator'nt => [.LPAREN't, .LBRACK't]
  | .designator_list'nt => [.LBRACK't, .DOT't]
  | .designator'nt => [.LBRACK't, .DOT't]
  | .designation'nt => [.LBRACK't, .DOT't]
  | .declarator_noattrend'nt => [.VAR_NAME't, .STAR't, .LPAREN't]
  | .declarator'nt => [.VAR_NAME't, .STAR't, .LPAREN't]
  | .declaration_specifiers_typespec_opt'nt => [.VOLATILE't, .VOID't, .UNSIGNED't, .UNION't, .UNDERSCORE_BOOL't, .TYPEDEF_NAME't, .TYPEDEF't, .STRUCT't, .STATIC't, .SIGNED't, .SHORT't, .RESTRICT't, .REGISTER't, .PACKED't, .NORETURN't, .LONG't, .INT't, .INLINE't, .FLOAT16't, .FLOAT't, .EXTERN't, .ENUM't, .DOUBLE't, .CONST't, .CHAR't, .AUTO't, .ATTRIBUTE't, .ALIGNAS't]
  | .declaration_specifiers'nt => [.VOLATILE't, .VOID't, .UNSIGNED't, .UNION't, .UNDERSCORE_BOOL't, .TYPEDEF_NAME't, .TYPEDEF't, .STRUCT't, .STATIC't, .SIGNED't, .SHORT't, .RESTRICT't, .REGISTER't, .PACKED't, .NORETURN't, .LONG't, .INT't, .INLINE't, .FLOAT16't, .FLOAT't, .EXTERN't, .ENUM't, .DOUBLE't, .CONST't, .CHAR't, .AUTO't, .ATTRIBUTE't, .ALIGNAS't]
  | .declaration_list'nt => [.VOLATILE't, .VOID't, .UNSIGNED't, .UNION't, .UNDERSCORE_BOOL't, .TYPEDEF_NAME't, .TYPEDEF't, .STRUCT't, .STATIC_ASSERT't, .STATIC't, .SIGNED't, .SHORT't, .RESTRICT't, .REGISTER't, .PACKED't, .NORETURN't, .LONG't, .INT't, .INLINE't, .FLOAT16't, .FLOAT't, .EXTERN't, .ENUM't, .DOUBLE't, .CONST't, .CHAR't, .AUTO't, .ATTRIBUTE't, .ALIGNAS't]
  | .declaration'nt => [.VOLATILE't, .VOID't, .UNSIGNED't, .UNION't, .UNDERSCORE_BOOL't, .TYPEDEF_NAME't, .TYPEDEF't, .STRUCT't, .STATIC_ASSERT't, .STATIC't, .SIGNED't, .SHORT't, .RESTRICT't, .REGISTER't, .PACKED't, .NORETURN't, .LONG't, .INT't, .INLINE't, .FLOAT16't, .FLOAT't, .EXTERN't, .ENUM't, .DOUBLE't, .CONST't, .CHAR't, .AUTO't, .ATTRIBUTE't, .ALIGNAS't]
  | .constant_expression'nt => [.VAR_NAME't, .TILDE't, .STRING_LITERAL't, .STAR't, .SIZEOF't, .PLUS't, .MINUS't, .LPAREN't, .INC't, .GENERIC't, .DEC't, .CONSTANT't, .BUILTIN_VA_ARG't, .BUILTIN_OFFSETOF't, .BANG't, .AND't, .ALIGNOF't]
  | .conditional_expression'nt => [.VAR_NAME't, .TILDE't, .STRING_LITERAL't, .STAR't, .SIZEOF't, .PLUS't, .MINUS't, .LPAREN't, .INC't, .GENERIC't, .DEC't, .CONSTANT't, .BUILTIN_VA_ARG't, .BUILTIN_OFFSETOF't, .BANG't, .AND't, .ALIGNOF't]
  | .compound_statement'nt => [.LBRACE't]
  | .cast_expression'nt => [.VAR_NAME't, .TILDE't, .STRING_LITERAL't, .STAR't, .SIZEOF't, .PLUS't, .MINUS't, .LPAREN't, .INC't, .GENERIC't, .DEC't, .CONSTANT't, .BUILTIN_VA_ARG't, .BUILTIN_OFFSETOF't, .BANG't, .AND't, .ALIGNOF't]
  | .c_initializer'nt => [.VAR_NAME't, .TILDE't, .STRING_LITERAL't, .STAR't, .SIZEOF't, .PLUS't, .MINUS't, .LPAREN't, .LBRACE't, .INC't, .GENERIC't, .DEC't, .CONSTANT't, .BUILTIN_VA_ARG't, .BUILTIN_OFFSETOF't, .BANG't, .AND't, .ALIGNOF't]
  | .block_item_list'nt => [.WHILE't, .VOLATILE't, .VOID't, .VAR_NAME't, .UNSIGNED't, .UNION't, .UNDERSCORE_BOOL't, .TYPEDEF_NAME't, .TYPEDEF't, .TILDE't, .SWITCH't, .STRUCT't, .STRING_LITERAL't, .STATIC_ASSERT't, .STATIC't, .STAR't, .SIZEOF't, .SIGNED't, .SHORT't, .SEMICOLON't, .RETURN't, .RESTRICT't, .REGISTER't, .PRAGMA't, .PLUS't, .PACKED't, .OTHER_NAME't, .NORETURN't, .MINUS't, .LPAREN't, .LONG't, .LBRACE't, .INT't, .INLINE't, .INC't, .IF_'t, .GOTO't, .GENERIC't, .FOR't, .FLOAT16't, .FLOAT't, .EXTERN't, .ENUM't, .DOUBLE't, .DO't, .DEFAULT't, .DEC't, .CONTINUE't, .CONSTANT't, .CONST't, .CHAR't, .CASE't, .BUILTIN_VA_ARG't, .BUILTIN_OFFSETOF't, .BREAK't, .BANG't, .AUTO't, .ATTRIBUTE't, .ASM't, .AND't, .ALIGNOF't, .ALIGNAS't]
  | .block_item'nt => [.WHILE't, .VOLATILE't, .VOID't, .VAR_NAME't, .UNSIGNED't, .UNION't, .UNDERSCORE_BOOL't, .TYPEDEF_NAME't, .TYPEDEF't, .TILDE't, .SWITCH't, .STRUCT't, .STRING_LITERAL't, .STATIC_ASSERT't, .STATIC't, .STAR't, .SIZEOF't, .SIGNED't, .SHORT't, .SEMICOLON't, .RETURN't, .RESTRICT't, .REGISTER't, .PRAGMA't, .PLUS't, .PACKED't, .OTHER_NAME't, .NORETURN't, .MINUS't, .LPAREN't, .LONG't, .LBRACE't, .INT't, .INLINE't, .INC't, .IF_'t, .GOTO't, .GENERIC't, .FOR't, .FLOAT16't, .FLOAT't, .EXTERN't, .ENUM't, .DOUBLE't, .DO't, .DEFAULT't, .DEC't, .CONTINUE't, .CONSTANT't, .CONST't, .CHAR't, .CASE't, .BUILTIN_VA_ARG't, .BUILTIN_OFFSETOF't, .BREAK't, .BANG't, .AUTO't, .ATTRIBUTE't, .ASM't, .AND't, .ALIGNOF't, .ALIGNAS't]
  | .attribute_specifier_list'nt => [.PACKED't, .ATTRIBUTE't, .ALIGNAS't]
  | .attribute_specifier'nt => [.PACKED't, .ATTRIBUTE't, .ALIGNAS't]
  | .assignment_operator'nt => [.XOR_ASSIGN't, .SUB_ASSIGN't, .RIGHT_ASSIGN't, .OR_ASSIGN't, .MUL_ASSIGN't, .MOD_ASSIGN't, .LEFT_ASSIGN't, .EQ't, .DIV_ASSIGN't, .AND_ASSIGN't, .ADD_ASSIGN't]
  | .assignment_expression'nt => [.VAR_NAME't, .TILDE't, .STRING_LITERAL't, .STAR't, .SIZEOF't, .PLUS't, .MINUS't, .LPAREN't, .INC't, .GENERIC't, .DEC't, .CONSTANT't, .BUILTIN_VA_ARG't, .BUILTIN_OFFSETOF't, .BANG't, .AND't, .ALIGNOF't]
  | .asm_statement'nt => [.ASM't]
  | .asm_operands_ne'nt => [.STRING_LITERAL't, .LBRACK't]
  | .asm_operands'nt => [.STRING_LITERAL't, .LBRACK't]
  | .asm_operand'nt => [.STRING_LITERAL't, .LBRACK't]
  | .asm_op_name'nt => [.LBRACK't]
  | .asm_flags'nt => [.STRING_LITERAL't]
  | .asm_attributes'nt => [.VOLATILE't, .CONST't]
  | .asm_arguments'nt => [.COLON't]
  | .argument_expression_list'nt => [.VAR_NAME't, .TILDE't, .STRING_LITERAL't, .STAR't, .SIZEOF't, .PLUS't, .MINUS't, .LPAREN't, .INC't, .GENERIC't, .DEC't, .CONSTANT't, .BUILTIN_VA_ARG't, .BUILTIN_OFFSETOF't, .BANG't, .AND't, .ALIGNOF't]
  | .additive_expression'nt => [.VAR_NAME't, .TILDE't, .STRING_LITERAL't, .STAR't, .SIZEOF't, .PLUS't, .MINUS't, .LPAREN't, .INC't, .GENERIC't, .DEC't, .CONSTANT't, .BUILTIN_VA_ARG't, .BUILTIN_OFFSETOF't, .BANG't, .AND't, .ALIGNOF't]
  | .abstract_declarator'nt => [.STAR't, .LPAREN't, .LBRACK't]
  | .AND_expression'nt => [.VAR_NAME't, .TILDE't, .STRING_LITERAL't, .STAR't, .SIZEOF't, .PLUS't, .MINUS't, .LPAREN't, .INC't, .GENERIC't, .DEC't, .CONSTANT't, .BUILTIN_VA_ARG't, .BUILTIN_OFFSETOF't, .BANG't, .AND't, .ALIGNOF't]

/-- Coq `noninitstate'`.  Represented as `Fin 664` rather than as an
    inductive with 664 constructors: every table keyed by it is then a
    balanced `Nat` search tree and every comparison a machine `Nat`
    comparison, which is what lets the validators reduce in the
    kernel at this scale. -/
abbrev noninitstate := Fin 664

/-- The `i`-th `noninitstate` (Coq's `Nis'k`, renumbered 0-based). -/
def nis (i : Nat) : noninitstate := ⟨i % 664, Nat.mod_lt i (by decide)⟩

/-- Coq `noninitstateNum`. -/
instance noninitstateNum : Numbered noninitstate where
  inj := Fin.val
  surj := nis
  surj_inj_compat x := by
    cases x with
    | mk v h => simp [nis, Nat.mod_eq_of_lt h]
  inj_bound := 664
  inj_bound_spec x := x.isLt

/-- Coq `NoninitstateAlph`. -/
instance noninitstateAlph : Alphabet noninitstate := NumberedAlphabet

/-- Coq `initstate'` (menhir-generated). -/
inductive initstate' : Type where
  | Init'0

/-- Coq `initstate`. -/
abbrev initstate := initstate'

/-- Coq `initstateNum.inj` (0-based: Lean's `Numbered` bound is exclusive). -/
def initstateInj : initstate → Nat
  | .Init'0 => 0

/-- Coq `initstateNum.surj`, as a balanced search tree over `Nat`
    (kernel-friendly: `Nat.decLt` is GMP-accelerated). -/
def initstateSurj (n : Nat) : initstate :=
  .Init'0

/-- Coq `initstateNum`. -/
instance initstateNum : Numbered initstate where
  inj := initstateInj
  surj := initstateSurj
  surj_inj_compat x := by cases x <;> rfl
  inj_bound := 1
  inj_bound_spec x := by cases x <;> decide

/-- Coq `InitstateAlph`. -/
instance initstateAlph : Alphabet initstate := NumberedAlphabet

/-- Coq `Aut.state` (output of MenhirLib's `Types` functor). -/
abbrev state := State initstate noninitstate

/-- Coq `last_symb_of_non_init_state`, keyed by the state index. -/
def last_symb_aux (n : Nat) : symbol :=
  if n < 332 then
    if n < 166 then
      if n < 83 then
        if n < 41 then
          if n < 20 then
            if n < 10 then
              if n < 5 then
                if n < 2 then
                  if n < 1 then
                    .NT .external_declaration'nt
                  else
                    .NT .declaration'nt
                else
                  if n < 3 then
                    .NT .compound_statement'nt
                  else
                    if n < 4 then
                      .NT .declarator'nt
                    else
                      .NT .attribute_specifier'nt
              else
                if n < 7 then
                  if n < 6 then
                    .NT .declaration'nt
                  else
                    .NT .compound_statement'nt
                else
                  if n < 8 then
                    .NT .declaration'nt
                  else
                    if n < 9 then
                      .NT .block_item'nt
                    else
                      .NT .block_item'nt
            else
              if n < 15 then
                if n < 12 then
                  if n < 11 then
                    .T .RBRACE't
                  else
                    .NT .block_item_list'nt
                else
                  if n < 13 then
                    .NT .declaration'nt
                  else
                    if n < 14 then
                      .NT .statement_dangerous'nt
                    else
                      .T .PRAGMA't
              else
                if n < 17 then
                  if n < 16 then
                    .T .RBRACE't
                  else
                    .T .ELSE't
                else
                  if n < 18 then
                    .NT .statement_safe'nt
                  else
                    if n < 19 then
                      .NT .statement_dangerous'nt
                    else
                      .NT .statement_safe'nt
          else
            if n < 30 then
              if n < 25 then
                if n < 22 then
                  if n < 21 then
                    .NT .statement_dangerous'nt
                  else
                    .NT .statement_safe'nt
                else
                  if n < 23 then
                    .NT .statement_dangerous'nt
                  else
                    if n < 24 then
                      .NT .statement_safe'nt
                    else
                      .NT .statement_dangerous'nt
              else
                if n < 27 then
                  if n < 26 then
                    .NT .statement_dangerous'nt
                  else
                    .NT .statement_safe'nt
                else
                  if n < 28 then
                    .T .ELSE't
                  else
                    if n < 29 then
                      .NT .statement_safe'nt
                    else
                      .NT .statement_safe'nt
            else
              if n < 35 then
                if n < 32 then
                  if n < 31 then
                    .T .RPAREN't
                  else
                    .NT .expression'nt
                else
                  if n < 33 then
                    .NT .statement_safe'nt
                  else
                    if n < 34 then
                      .T .RPAREN't
                    else
                      .T .SEMICOLON't
              else
                if n < 38 then
                  if n < 36 then
                    .NT .expression'nt
                  else
                    if n < 37 then
                      .NT .statement_safe'nt
                    else
                      .T .RPAREN't
                else
                  if n < 39 then
                    .NT .expression'nt
                  else
                    if n < 40 then
                      .NT .statement_safe'nt
                    else
                      .T .RPAREN't
        else
          if n < 62 then
            if n < 51 then
              if n < 46 then
                if n < 43 then
                  if n < 42 then
                    .T .SEMICOLON't
                  else
                    .NT .declaration'nt
                else
                  if n < 44 then
                    .NT .statement_safe'nt
                  else
                    if n < 45 then
                      .T .RPAREN't
                    else
                      .NT .expression'nt
              else
                if n < 48 then
                  if n < 47 then
                    .NT .statement_safe'nt
                  else
                    .T .RPAREN't
                else
                  if n < 49 then
                    .T .SEMICOLON't
                  else
                    if n < 50 then
                      .NT .expression'nt
                    else
                      .NT .statement_safe'nt
            else
              if n < 56 then
                if n < 53 then
                  if n < 52 then
                    .T .RPAREN't
                  else
                    .NT .expression'nt
                else
                  if n < 54 then
                    .NT .statement_safe'nt
                  else
                    if n < 55 then
                      .T .RPAREN't
                    else
                      .T .SEMICOLON't
              else
                if n < 59 then
                  if n < 57 then
                    .T .SEMICOLON't
                  else
                    if n < 58 then
                      .NT .expression'nt
                    else
                      .NT .statement_safe'nt
                else
                  if n < 60 then
                    .T .RPAREN't
                  else
                    if n < 61 then
                      .NT .expression'nt
                    else
                      .NT .statement_safe'nt
          else
            if n < 72 then
              if n < 67 then
                if n < 64 then
                  if n < 63 then
                    .T .RPAREN't
                  else
                    .T .SEMICOLON't
                else
                  if n < 65 then
                    .NT .expression'nt
                  else
                    if n < 66 then
                      .NT .statement_safe'nt
                    else
                      .T .RPAREN't
              else
                if n < 69 then
                  if n < 68 then
                    .NT .expression'nt
                  else
                    .NT .statement_safe'nt
                else
                  if n < 70 then
                    .NT .statement_safe'nt
                  else
                    if n < 71 then
                      .NT .asm_statement'nt
                    else
                      .NT .compound_statement'nt
            else
              if n < 77 then
                if n < 74 then
                  if n < 73 then
                    .NT .expression_statement'nt
                  else
                    .NT .iteration_statement_statement_safe_'nt
                else
                  if n < 75 then
                    .NT .jump_statement'nt
                  else
                    if n < 76 then
                      .NT .labeled_statement_statement_safe_'nt
                    else
                      .NT .selection_statement_safe'nt
              else
                if n < 80 then
                  if n < 78 then
                    .NT .statement_safe'nt
                  else
                    if n < 79 then
                      .T .COLON't
                    else
                      .NT .constant_expression'nt
                else
                  if n < 81 then
                    .T .CASE't
                  else
                    if n < 82 then
                      .T .COLON't
                    else
                      .T .DEFAULT't
      else
        if n < 124 then
          if n < 103 then
            if n < 93 then
              if n < 88 then
                if n < 85 then
                  if n < 84 then
                    .T .SEMICOLON't
                  else
                    .T .RPAREN't
                else
                  if n < 86 then
                    .NT .expression'nt
                  else
                    if n < 87 then
                      .T .LPAREN't
                    else
                      .T .WHILE't
              else
                if n < 90 then
                  if n < 89 then
                    .NT .statement_dangerous'nt
                  else
                    .NT .statement_dangerous'nt
                else
                  if n < 91 then
                    .T .RPAREN't
                  else
                    if n < 92 then
                      .NT .expression'nt
                    else
                      .NT .statement_dangerous'nt
            else
              if n < 98 then
                if n < 95 then
                  if n < 94 then
                    .T .RPAREN't
                  else
                    .T .SEMICOLON't
                else
                  if n < 96 then
                    .NT .expression'nt
                  else
                    if n < 97 then
                      .NT .statement_dangerous'nt
                    else
                      .T .RPAREN't
              else
                if n < 100 then
                  if n < 99 then
                    .NT .expression'nt
                  else
                    .NT .statement_dangerous'nt
                else
                  if n < 101 then
                    .T .RPAREN't
                  else
                    if n < 102 then
                      .T .SEMICOLON't
                    else
                      .NT .declaration'nt
          else
            if n < 113 then
              if n < 108 then
                if n < 105 then
                  if n < 104 then
                    .NT .statement_dangerous'nt
                  else
                    .T .RPAREN't
                else
                  if n < 106 then
                    .NT .expression'nt
                  else
                    if n < 107 then
                      .NT .statement_dangerous'nt
                    else
                      .T .RPAREN't
              else
                if n < 110 then
                  if n < 109 then
                    .T .SEMICOLON't
                  else
                    .NT .expression'nt
                else
                  if n < 111 then
                    .NT .statement_dangerous'nt
                  else
                    if n < 112 then
                      .T .RPAREN't
                    else
                      .NT .expression'nt
            else
              if n < 118 then
                if n < 115 then
                  if n < 114 then
                    .NT .statement_dangerous'nt
                  else
                    .T .RPAREN't
                else
                  if n < 116 then
                    .T .SEMICOLON't
                  else
                    if n < 117 then
                      .T .SEMICOLON't
                    else
                      .NT .expression'nt
              else
                if n < 121 then
                  if n < 119 then
                    .NT .statement_dangerous'nt
                  else
                    if n < 120 then
                      .T .RPAREN't
                    else
                      .NT .expression'nt
                else
                  if n < 122 then
                    .NT .statement_dangerous'nt
                  else
                    if n < 123 then
                      .T .RPAREN't
                    else
                      .T .SEMICOLON't
        else
          if n < 145 then
            if n < 134 then
              if n < 129 then
                if n < 126 then
                  if n < 125 then
                    .NT .expression'nt
                  else
                    .NT .statement_dangerous'nt
                else
                  if n < 127 then
                    .T .RPAREN't
                  else
                    if n < 128 then
                      .NT .expression'nt
                    else
                      .NT .statement_dangerous'nt
              else
                if n < 131 then
                  if n < 130 then
                    .T .SEMICOLON't
                  else
                    .T .RPAREN't
                else
                  if n < 132 then
                    .NT .expression'nt
                  else
                    if n < 133 then
                      .T .LPAREN't
                    else
                      .T .WHILE't
            else
              if n < 139 then
                if n < 136 then
                  if n < 135 then
                    .NT .statement_dangerous'nt
                  else
                    .NT .statement_dangerous'nt
                else
                  if n < 137 then
                    .NT .asm_statement'nt
                  else
                    if n < 138 then
                      .NT .compound_statement'nt
                    else
                      .T .SEMICOLON't
              else
                if n < 142 then
                  if n < 140 then
                    .NT .expression'nt
                  else
                    if n < 141 then
                      .NT .expression_statement'nt
                    else
                      .NT .iteration_statement_statement_dangerous_'nt
                else
                  if n < 143 then
                    .NT .jump_statement'nt
                  else
                    if n < 144 then
                      .NT .labeled_statement_statement_dangerous_'nt
                    else
                      .NT .selection_statement_dangerous'nt
          else
            if n < 155 then
              if n < 150 then
                if n < 147 then
                  if n < 146 then
                    .NT .statement_dangerous'nt
                  else
                    .T .SEMICOLON't
                else
                  if n < 148 then
                    .T .RPAREN't
                  else
                    if n < 149 then
                      .NT .asm_arguments'nt
                    else
                      .NT .asm_operand'nt
              else
                if n < 152 then
                  if n < 151 then
                    .NT .asm_flags'nt
                  else
                    .NT .asm_flags'nt
                else
                  if n < 153 then
                    .T .COMMA't
                  else
                    if n < 154 then
                      .T .STRING_LITERAL't
                    else
                      .T .COLON't
            else
              if n < 160 then
                if n < 157 then
                  if n < 156 then
                    .NT .asm_operands'nt
                  else
                    .T .COLON't
                else
                  if n < 158 then
                    .NT .asm_operands'nt
                  else
                    if n < 159 then
                      .T .RPAREN't
                    else
                      .NT .expression'nt
              else
                if n < 163 then
                  if n < 161 then
                    .T .LPAREN't
                  else
                    if n < 162 then
                      .T .STRING_LITERAL't
                    else
                      .NT .asm_op_name'nt
                else
                  if n < 164 then
                    .NT .asm_operand'nt
                  else
                    if n < 165 then
                      .T .COMMA't
                    else
                      .NT .asm_operands_ne'nt
    else
      if n < 249 then
        if n < 207 then
          if n < 186 then
            if n < 176 then
              if n < 171 then
                if n < 168 then
                  if n < 167 then
                    .T .RBRACK't
                  else
                    .T .OTHER_NAME't
                else
                  if n < 169 then
                    .T .LBRACK't
                  else
                    if n < 170 then
                      .T .COLON't
                    else
                      .T .STRING_LITERAL't
              else
                if n < 173 then
                  if n < 172 then
                    .T .LPAREN't
                  else
                    .NT .asm_attributes'nt
                else
                  if n < 174 then
                    .NT .asm_attributes'nt
                  else
                    if n < 175 then
                      .NT .asm_attributes'nt
                    else
                      .T .CONST't
            else
              if n < 181 then
                if n < 178 then
                  if n < 177 then
                    .T .VOLATILE't
                  else
                    .T .ASM't
                else
                  if n < 179 then
                    .T .SEMICOLON't
                  else
                    if n < 180 then
                      .T .BREAK't
                    else
                      .T .COLON't
              else
                if n < 183 then
                  if n < 182 then
                    .NT .constant_expression'nt
                  else
                    .T .CASE't
                else
                  if n < 184 then
                    .T .SEMICOLON't
                  else
                    if n < 185 then
                      .T .CONTINUE't
                    else
                      .T .COLON't
          else
            if n < 196 then
              if n < 191 then
                if n < 188 then
                  if n < 187 then
                    .T .DEFAULT't
                  else
                    .T .DO't
                else
                  if n < 189 then
                    .T .RPAREN't
                  else
                    if n < 190 then
                      .T .SEMICOLON't
                    else
                      .T .SEMICOLON't
              else
                if n < 193 then
                  if n < 192 then
                    .T .LPAREN't
                  else
                    .T .FOR't
                else
                  if n < 194 then
                    .T .DO't
                  else
                    if n < 195 then
                      .T .RPAREN't
                    else
                      .T .SEMICOLON't
            else
              if n < 201 then
                if n < 198 then
                  if n < 197 then
                    .T .SEMICOLON't
                  else
                    .T .LPAREN't
                else
                  if n < 199 then
                    .T .FOR't
                  else
                    if n < 200 then
                      .T .SEMICOLON't
                    else
                      .T .OTHER_NAME't
              else
                if n < 204 then
                  if n < 202 then
                    .T .GOTO't
                  else
                    if n < 203 then
                      .T .RPAREN't
                    else
                      .NT .expression'nt
                else
                  if n < 205 then
                    .T .LPAREN't
                  else
                    if n < 206 then
                      .T .IF_'t
                    else
                      .T .COLON't
        else
          if n < 228 then
            if n < 217 then
              if n < 212 then
                if n < 209 then
                  if n < 208 then
                    .T .OTHER_NAME't
                  else
                    .T .RPAREN't
                else
                  if n < 210 then
                    .NT .expression'nt
                  else
                    if n < 211 then
                      .T .LPAREN't
                    else
                      .T .SWITCH't
              else
                if n < 214 then
                  if n < 213 then
                    .T .RPAREN't
                  else
                    .NT .expression'nt
                else
                  if n < 215 then
                    .T .LPAREN't
                  else
                    if n < 216 then
                      .T .WHILE't
                    else
                      .T .RPAREN't
            else
              if n < 222 then
                if n < 219 then
                  if n < 218 then
                    .NT .expression'nt
                  else
                    .T .LPAREN't
                else
                  if n < 220 then
                    .T .IF_'t
                  else
                    if n < 221 then
                      .T .COLON't
                    else
                      .T .OTHER_NAME't
              else
                if n < 225 then
                  if n < 223 then
                    .T .SEMICOLON't
                  else
                    if n < 224 then
                      .NT .expression'nt
                    else
                      .T .SEMICOLON't
                else
                  if n < 226 then
                    .T .RETURN't
                  else
                    if n < 227 then
                      .T .SEMICOLON't
                    else
                      .T .RPAREN't
          else
            if n < 238 then
              if n < 233 then
                if n < 230 then
                  if n < 229 then
                    .NT .expression'nt
                  else
                    .T .LPAREN't
                else
                  if n < 231 then
                    .T .SWITCH't
                  else
                    if n < 232 then
                      .T .RPAREN't
                    else
                      .NT .expression'nt
              else
                if n < 235 then
                  if n < 234 then
                    .T .LPAREN't
                  else
                    .T .WHILE't
                else
                  if n < 236 then
                    .T .LBRACE't
                  else
                    if n < 237 then
                      .NT .declaration_list'nt
                    else
                      .NT .declaration_specifiers'nt
            else
              if n < 243 then
                if n < 240 then
                  if n < 239 then
                    .NT .declarator_noattrend'nt
                  else
                    .NT .init_declarator'nt
                else
                  if n < 241 then
                    .NT .c_initializer'nt
                  else
                    if n < 242 then
                      .T .EQ't
                    else
                      .NT .declarator'nt
              else
                if n < 246 then
                  if n < 244 then
                    .NT .init_declarator'nt
                  else
                    if n < 245 then
                      .T .COMMA't
                    else
                      .T .SEMICOLON't
                else
                  if n < 247 then
                    .NT .init_declarator_list'nt
                  else
                    if n < 248 then
                      .T .SEMICOLON't
                    else
                      .NT .declaration_specifiers'nt
      else
        if n < 290 then
          if n < 269 then
            if n < 259 then
              if n < 254 then
                if n < 251 then
                  if n < 250 then
                    .NT .external_declaration'nt
                  else
                    .NT .function_definition'nt
                else
                  if n < 252 then
                    .NT .static_assert_declaration'nt
                  else
                    if n < 253 then
                      .T .EOF't
                    else
                      .T .SEMICOLON't
              else
                if n < 256 then
                  if n < 255 then
                    .NT .translation_unit'nt
                  else
                    .T .EOF't
                else
                  if n < 257 then
                    .T .PRAGMA't
                  else
                    if n < 258 then
                      .T .SEMICOLON't
                    else
                      .T .SEMICOLON't
            else
              if n < 264 then
                if n < 261 then
                  if n < 260 then
                    .T .RPAREN't
                  else
                    .T .STRING_LITERAL't
                else
                  if n < 262 then
                    .T .COMMA't
                  else
                    if n < 263 then
                      .NT .constant_expression'nt
                    else
                      .NT .unary_expression'nt
              else
                if n < 266 then
                  if n < 265 then
                    .T .RPAREN't
                  else
                    .NT .type_name'nt
                else
                  if n < 267 then
                    .T .RPAREN't
                  else
                    if n < 268 then
                      .NT .argument_expression_list'nt
                    else
                      .NT .cast_expression'nt
          else
            if n < 279 then
              if n < 274 then
                if n < 271 then
                  if n < 270 then
                    .T .RPAREN't
                  else
                    .NT .type_name'nt
                else
                  if n < 272 then
                    .NT .unary_expression'nt
                  else
                    if n < 273 then
                      .T .RPAREN't
                    else
                      .NT .expression'nt
              else
                if n < 276 then
                  if n < 275 then
                    .T .RBRACE't
                  else
                    .T .COMMA't
                else
                  if n < 277 then
                    .T .RBRACE't
                  else
                    if n < 278 then
                      .NT .initializer_list'nt
                    else
                      .NT .c_initializer'nt
            else
              if n < 284 then
                if n < 281 then
                  if n < 280 then
                    .NT .c_initializer'nt
                  else
                    .NT .designation'nt
                else
                  if n < 282 then
                    .NT .c_initializer'nt
                  else
                    if n < 283 then
                      .NT .assignment_expression'nt
                    else
                      .NT .c_initializer'nt
              else
                if n < 287 then
                  if n < 285 then
                    .NT .designation'nt
                  else
                    if n < 286 then
                      .T .EQ't
                    else
                      .NT .designator_list'nt
                else
                  if n < 288 then
                    .T .RBRACE't
                  else
                    if n < 289 then
                      .T .COMMA't
                    else
                      .T .RBRACE't
        else
          if n < 311 then
            if n < 300 then
              if n < 295 then
                if n < 292 then
                  if n < 291 then
                    .NT .initializer_list'nt
                  else
                    .T .LBRACE't
                else
                  if n < 293 then
                    .T .LBRACE't
                  else
                    if n < 294 then
                      .T .RPAREN't
                    else
                      .NT .type_name'nt
              else
                if n < 297 then
                  if n < 296 then
                    .NT .generic_association'nt
                  else
                    .T .COMMA't
                else
                  if n < 298 then
                    .T .RPAREN't
                  else
                    if n < 299 then
                      .NT .generic_assoc_list'nt
                    else
                      .NT .generic_association'nt
            else
              if n < 305 then
                if n < 302 then
                  if n < 301 then
                    .NT .assignment_expression'nt
                  else
                    .T .COLON't
                else
                  if n < 303 then
                    .NT .type_name'nt
                  else
                    if n < 304 then
                      .NT .assignment_expression'nt
                    else
                      .T .COLON't
              else
                if n < 308 then
                  if n < 306 then
                    .T .DEFAULT't
                  else
                    if n < 307 then
                      .T .COMMA't
                    else
                      .NT .assignment_expression'nt
                else
                  if n < 309 then
                    .NT .unary_expression'nt
                  else
                    if n < 310 then
                      .T .RPAREN't
                    else
                      .NT .type_name'nt
          else
            if n < 321 then
              if n < 316 then
                if n < 313 then
                  if n < 312 then
                    .T .COMMA't
                  else
                    .NT .assignment_expression'nt
                else
                  if n < 314 then
                    .NT .designator'nt
                  else
                    if n < 315 then
                      .NT .designator'nt
                    else
                      .T .RPAREN't
              else
                if n < 318 then
                  if n < 317 then
                    .NT .designator_list'nt
                  else
                    .T .OTHER_NAME't
                else
                  if n < 319 then
                    .T .DOT't
                  else
                    if n < 320 then
                      .T .RBRACK't
                    else
                      .NT .constant_expression'nt
            else
              if n < 326 then
                if n < 323 then
                  if n < 322 then
                    .T .LBRACK't
                  else
                    .T .RPAREN't
                else
                  if n < 324 then
                    .T .OTHER_NAME't
                  else
                    if n < 325 then
                      .T .COMMA't
                    else
                      .NT .type_name'nt
              else
                if n < 329 then
                  if n < 327 then
                    .T .RBRACE't
                  else
                    if n < 328 then
                      .T .COMMA't
                    else
                      .T .RBRACE't
                else
                  if n < 330 then
                    .NT .enumerator_list'nt
                  else
                    if n < 331 then
                      .T .LBRACE't
                    else
                      .NT .enumerator'nt
  else
    if n < 498 then
      if n < 415 then
        if n < 373 then
          if n < 352 then
            if n < 342 then
              if n < 337 then
                if n < 334 then
                  if n < 333 then
                    .NT .constant_expression'nt
                  else
                    .T .EQ't
                else
                  if n < 335 then
                    .NT .enumeration_constant'nt
                  else
                    if n < 336 then
                      .NT .enumerator'nt
                    else
                      .T .RBRACE't
              else
                if n < 339 then
                  if n < 338 then
                    .T .COMMA't
                  else
                    .T .RBRACE't
                else
                  if n < 340 then
                    .NT .enumerator_list'nt
                  else
                    if n < 341 then
                      .T .VAR_NAME't
                    else
                      .T .LBRACE't
            else
              if n < 347 then
                if n < 344 then
                  if n < 343 then
                    .T .OTHER_NAME't
                  else
                    .NT .attribute_specifier_list'nt
                else
                  if n < 345 then
                    .NT .gcc_attribute'nt
                  else
                    if n < 346 then
                      .NT .gcc_attribute'nt
                    else
                      .T .COMMA't
              else
                if n < 349 then
                  if n < 348 then
                    .T .RPAREN't
                  else
                    .T .RPAREN't
                else
                  if n < 350 then
                    .NT .gcc_attribute_list'nt
                  else
                    if n < 351 then
                      .T .RPAREN't
                    else
                      .NT .argument_expression_list'nt
          else
            if n < 362 then
              if n < 357 then
                if n < 354 then
                  if n < 353 then
                    .T .RPAREN't
                  else
                    .NT .type_name'nt
                else
                  if n < 355 then
                    .T .RPAREN't
                  else
                    if n < 356 then
                      .NT .argument_expression_list'nt
                    else
                      .NT .abstract_declarator'nt
              else
                if n < 359 then
                  if n < 358 then
                    .NT .pointer'nt
                  else
                    .T .LPAREN't
                else
                  if n < 360 then
                    .NT .specifier_qualifier_list'nt
                  else
                    if n < 361 then
                      .T .RPAREN't
                    else
                      .NT .type_name'nt
            else
              if n < 367 then
                if n < 364 then
                  if n < 363 then
                    .NT .specifier_qualifier_list'nt
                  else
                    .NT .specifier_qualifier_list'nt
                else
                  if n < 365 then
                    .T .RBRACE't
                  else
                    if n < 366 then
                      .NT .struct_declaration_list'nt
                    else
                      .T .LBRACE't
              else
                if n < 370 then
                  if n < 368 then
                    .NT .struct_declarator'nt
                  else
                    if n < 369 then
                      .NT .constant_expression'nt
                    else
                      .T .COLON't
                else
                  if n < 371 then
                    .NT .declarator'nt
                  else
                    if n < 372 then
                      .NT .struct_declarator'nt
                    else
                      .T .COMMA't
        else
          if n < 394 then
            if n < 383 then
              if n < 378 then
                if n < 375 then
                  if n < 374 then
                    .T .SEMICOLON't
                  else
                    .NT .struct_declarator_list'nt
                else
                  if n < 376 then
                    .NT .conditional_expression'nt
                  else
                    if n < 377 then
                      .NT .constant_expression'nt
                    else
                      .T .COLON't
              else
                if n < 380 then
                  if n < 379 then
                    .T .VAR_NAME't
                  else
                    .T .COMMA't
                else
                  if n < 381 then
                    .T .RPAREN't
                  else
                    if n < 382 then
                      .NT .identifier_list'nt
                    else
                      .NT .abstract_declarator'nt
            else
              if n < 388 then
                if n < 385 then
                  if n < 384 then
                    .NT .declarator'nt
                  else
                    .T .RPAREN't
                else
                  if n < 386 then
                    .NT .abstract_declarator'nt
                  else
                    if n < 387 then
                      .T .RPAREN't
                    else
                      .NT .declarator'nt
              else
                if n < 391 then
                  if n < 389 then
                    .NT .attribute_specifier_list'nt
                  else
                    if n < 390 then
                      .NT .attribute_specifier'nt
                    else
                      .NT .attribute_specifier_list'nt
                else
                  if n < 392 then
                    .NT .declarator_noattrend'nt
                  else
                    if n < 393 then
                      .NT .direct_abstract_declarator'nt
                    else
                      .T .RBRACK't
          else
            if n < 404 then
              if n < 399 then
                if n < 396 then
                  if n < 395 then
                    .NT .assignment_expression'nt
                  else
                    .T .RBRACK't
                else
                  if n < 397 then
                    .NT .assignment_expression'nt
                  else
                    if n < 398 then
                      .T .RBRACK't
                    else
                      .T .RBRACK't
              else
                if n < 401 then
                  if n < 400 then
                    .NT .assignment_expression'nt
                  else
                    .T .STATIC't
                else
                  if n < 402 then
                    .NT .type_qualifier_list'nt
                  else
                    if n < 403 then
                      .T .RBRACK't
                    else
                      .T .RBRACK't
            else
              if n < 409 then
                if n < 406 then
                  if n < 405 then
                    .NT .assignment_expression'nt
                  else
                    .T .RBRACK't
                else
                  if n < 407 then
                    .NT .assignment_expression'nt
                  else
                    if n < 408 then
                      .NT .type_qualifier_list'nt
                    else
                      .T .STATIC't
              else
                if n < 412 then
                  if n < 410 then
                    .T .LBRACK't
                  else
                    if n < 411 then
                      .NT .direct_declarator'nt
                    else
                      .T .RPAREN't
                else
                  if n < 413 then
                    .NT .parameter_type_list'nt
                  else
                    if n < 414 then
                      .T .RBRACK't
                    else
                      .NT .assignment_expression'nt
      else
        if n < 456 then
          if n < 435 then
            if n < 425 then
              if n < 420 then
                if n < 417 then
                  if n < 416 then
                    .T .RBRACK't
                  else
                    .NT .assignment_expression'nt
                else
                  if n < 418 then
                    .T .RBRACK't
                  else
                    if n < 419 then
                      .T .RBRACK't
                    else
                      .NT .assignment_expression'nt
              else
                if n < 422 then
                  if n < 421 then
                    .T .STATIC't
                  else
                    .NT .type_qualifier_list'nt
                else
                  if n < 423 then
                    .T .RBRACK't
                  else
                    if n < 424 then
                      .T .RBRACK't
                    else
                      .NT .assignment_expression'nt
            else
              if n < 430 then
                if n < 427 then
                  if n < 426 then
                    .T .RBRACK't
                  else
                    .NT .assignment_expression'nt
                else
                  if n < 428 then
                    .NT .type_qualifier_list'nt
                  else
                    if n < 429 then
                      .T .STATIC't
                    else
                      .T .LBRACK't
              else
                if n < 432 then
                  if n < 431 then
                    .NT .parameter_declaration'nt
                  else
                    .T .RPAREN't
                else
                  if n < 433 then
                    .NT .parameter_type_list'nt
                  else
                    if n < 434 then
                      .T .RPAREN't
                    else
                      .T .LPAREN't
          else
            if n < 445 then
              if n < 440 then
                if n < 437 then
                  if n < 436 then
                    .NT .direct_abstract_declarator'nt
                  else
                    .NT .pointer'nt
                else
                  if n < 438 then
                    .T .RBRACK't
                  else
                    if n < 439 then
                      .NT .assignment_expression'nt
                    else
                      .T .RBRACK't
              else
                if n < 442 then
                  if n < 441 then
                    .NT .assignment_expression'nt
                  else
                    .T .RBRACK't
                else
                  if n < 443 then
                    .T .RBRACK't
                  else
                    if n < 444 then
                      .NT .assignment_expression'nt
                    else
                      .T .STATIC't
            else
              if n < 450 then
                if n < 447 then
                  if n < 446 then
                    .NT .type_qualifier_list'nt
                  else
                    .T .RBRACK't
                else
                  if n < 448 then
                    .T .RBRACK't
                  else
                    if n < 449 then
                      .NT .assignment_expression'nt
                    else
                      .T .RBRACK't
              else
                if n < 453 then
                  if n < 451 then
                    .NT .assignment_expression'nt
                  else
                    if n < 452 then
                      .NT .type_qualifier_list'nt
                    else
                      .T .STATIC't
                else
                  if n < 454 then
                    .T .LBRACK't
                  else
                    if n < 455 then
                      .T .RPAREN't
                    else
                      .T .LPAREN't
        else
          if n < 477 then
            if n < 466 then
              if n < 461 then
                if n < 458 then
                  if n < 457 then
                    .NT .declaration_specifiers'nt
                  else
                    .NT .parameter_declaration'nt
                else
                  if n < 459 then
                    .T .ELLIPSIS't
                  else
                    if n < 460 then
                      .T .COMMA't
                    else
                      .NT .parameter_list'nt
              else
                if n < 463 then
                  if n < 462 then
                    .T .RPAREN't
                  else
                    .NT .parameter_type_list'nt
                else
                  if n < 464 then
                    .NT .declaration_specifiers'nt
                  else
                    if n < 465 then
                      .NT .declaration_specifiers'nt
                    else
                      .NT .declaration_specifiers'nt
            else
              if n < 471 then
                if n < 468 then
                  if n < 467 then
                    .NT .attribute_specifier'nt
                  else
                    .NT .declaration_specifiers'nt
                else
                  if n < 469 then
                    .NT .function_specifier'nt
                  else
                    if n < 470 then
                      .NT .storage_class_specifier'nt
                    else
                      .NT .type_qualifier_noattr'nt
              else
                if n < 474 then
                  if n < 472 then
                    .NT .declaration_specifiers_typespec_opt'nt
                  else
                    if n < 473 then
                      .NT .declaration_specifiers_typespec_opt'nt
                    else
                      .NT .declaration_specifiers_typespec_opt'nt
                else
                  if n < 475 then
                    .NT .declaration_specifiers_typespec_opt'nt
                  else
                    if n < 476 then
                      .NT .declaration_specifiers_typespec_opt'nt
                    else
                      .NT .enum_specifier'nt
          else
            if n < 487 then
              if n < 482 then
                if n < 479 then
                  if n < 478 then
                    .NT .function_specifier'nt
                  else
                    .NT .storage_class_specifier'nt
                else
                  if n < 480 then
                    .NT .type_qualifier'nt
                  else
                    if n < 481 then
                      .NT .type_specifier'nt
                    else
                      .NT .type_specifier'nt
              else
                if n < 484 then
                  if n < 483 then
                    .T .AUTO't
                  else
                    .T .EXTERN't
                else
                  if n < 485 then
                    .T .INLINE't
                  else
                    if n < 486 then
                      .T .NORETURN't
                    else
                      .T .REGISTER't
            else
              if n < 492 then
                if n < 489 then
                  if n < 488 then
                    .T .RPAREN't
                  else
                    .T .STATIC't
                else
                  if n < 490 then
                    .T .VAR_NAME't
                  else
                    if n < 491 then
                      .T .LPAREN't
                    else
                      .NT .direct_declarator'nt
              else
                if n < 495 then
                  if n < 493 then
                    .NT .pointer'nt
                  else
                    if n < 494 then
                      .T .LPAREN't
                    else
                      .T .SEMICOLON't
                else
                  if n < 496 then
                    .NT .pointer'nt
                  else
                    if n < 497 then
                      .NT .type_qualifier'nt
                    else
                      .NT .attribute_specifier'nt
    else
      if n < 581 then
        if n < 539 then
          if n < 518 then
            if n < 508 then
              if n < 503 then
                if n < 500 then
                  if n < 499 then
                    .NT .pointer'nt
                  else
                    .NT .type_qualifier'nt
                else
                  if n < 501 then
                    .NT .type_qualifier_list'nt
                  else
                    if n < 502 then
                      .T .STAR't
                    else
                      .T .VAR_NAME't
              else
                if n < 505 then
                  if n < 504 then
                    .NT .specifier_qualifier_list'nt
                  else
                    .NT .static_assert_declaration'nt
                else
                  if n < 506 then
                    .NT .struct_declaration'nt
                  else
                    if n < 507 then
                      .T .RBRACE't
                    else
                      .NT .struct_declaration_list'nt
            else
              if n < 513 then
                if n < 510 then
                  if n < 509 then
                    .T .LBRACE't
                  else
                    .T .OTHER_NAME't
                else
                  if n < 511 then
                    .NT .attribute_specifier_list'nt
                  else
                    if n < 512 then
                      .NT .struct_or_union'nt
                    else
                      .NT .struct_or_union_specifier'nt
              else
                if n < 515 then
                  if n < 514 then
                    .NT .type_qualifier'nt
                  else
                    .NT .type_qualifier_noattr'nt
                else
                  if n < 516 then
                    .NT .type_specifier'nt
                  else
                    if n < 517 then
                      .NT .cast_expression'nt
                    else
                      .T .DEC't
          else
            if n < 528 then
              if n < 523 then
                if n < 520 then
                  if n < 519 then
                    .T .OTHER_NAME't
                  else
                    .T .DOT't
                else
                  if n < 521 then
                    .T .INC't
                  else
                    if n < 522 then
                      .T .RBRACK't
                    else
                      .NT .expression'nt
              else
                if n < 525 then
                  if n < 524 then
                    .T .LBRACK't
                  else
                    .NT .assignment_expression'nt
                else
                  if n < 526 then
                    .T .COMMA't
                  else
                    if n < 527 then
                      .T .RPAREN't
                    else
                      .NT .argument_expression_list'nt
            else
              if n < 533 then
                if n < 530 then
                  if n < 529 then
                    .NT .assignment_expression'nt
                  else
                    .NT .assignment_expression'nt
                else
                  if n < 531 then
                    .NT .logical_AND_expression'nt
                  else
                    if n < 532 then
                      .T .BARBAR't
                    else
                      .NT .assignment_expression'nt
              else
                if n < 536 then
                  if n < 534 then
                    .NT .conditional_expression'nt
                  else
                    if n < 535 then
                      .T .COLON't
                    else
                      .NT .assignment_expression'nt
                else
                  if n < 537 then
                    .NT .conditional_expression'nt
                  else
                    if n < 538 then
                      .T .COMMA't
                    else
                      .NT .expression'nt
        else
          if n < 560 then
            if n < 549 then
              if n < 544 then
                if n < 541 then
                  if n < 540 then
                    .NT .inclusive_OR_expression'nt
                  else
                    .NT .exclusive_OR_expression'nt
                else
                  if n < 542 then
                    .NT .AND_expression'nt
                  else
                    if n < 543 then
                      .NT .equality_expression'nt
                    else
                      .T .AND't
              else
                if n < 546 then
                  if n < 545 then
                    .NT .AND_expression'nt
                  else
                    .NT .relational_expression'nt
                else
                  if n < 547 then
                    .T .EQEQ't
                  else
                    if n < 548 then
                      .NT .relational_expression'nt
                    else
                      .T .NEQ't
            else
              if n < 554 then
                if n < 551 then
                  if n < 550 then
                    .NT .equality_expression'nt
                  else
                    .T .HAT't
                else
                  if n < 552 then
                    .NT .exclusive_OR_expression'nt
                  else
                    if n < 553 then
                      .T .BAR't
                    else
                      .NT .inclusive_OR_expression'nt
              else
                if n < 557 then
                  if n < 555 then
                    .T .ANDAND't
                  else
                    if n < 556 then
                      .NT .logical_AND_expression'nt
                    else
                      .T .QUESTION't
                else
                  if n < 558 then
                    .NT .logical_OR_expression'nt
                  else
                    if n < 559 then
                      .NT .shift_expression'nt
                    else
                      .T .GEQ't
          else
            if n < 570 then
              if n < 565 then
                if n < 562 then
                  if n < 561 then
                    .NT .shift_expression'nt
                  else
                    .T .GT't
                else
                  if n < 563 then
                    .NT .shift_expression'nt
                  else
                    if n < 564 then
                      .T .LEQ't
                    else
                      .NT .additive_expression'nt
              else
                if n < 567 then
                  if n < 566 then
                    .NT .shift_expression'nt
                  else
                    .T .LT't
                else
                  if n < 568 then
                    .NT .relational_expression'nt
                  else
                    if n < 569 then
                      .NT .additive_expression'nt
                    else
                      .T .LEFT't
            else
              if n < 575 then
                if n < 572 then
                  if n < 571 then
                    .NT .multiplicative_expression'nt
                  else
                    .T .MINUS't
                else
                  if n < 573 then
                    .NT .multiplicative_expression'nt
                  else
                    if n < 574 then
                      .T .PLUS't
                    else
                      .NT .additive_expression'nt
              else
                if n < 578 then
                  if n < 576 then
                    .NT .cast_expression'nt
                  else
                    if n < 577 then
                      .NT .cast_expression'nt
                    else
                      .T .PERCENT't
                else
                  if n < 579 then
                    .NT .cast_expression'nt
                  else
                    if n < 580 then
                      .T .SLASH't
                    else
                      .NT .cast_expression'nt
      else
        if n < 622 then
          if n < 601 then
            if n < 591 then
              if n < 586 then
                if n < 583 then
                  if n < 582 then
                    .NT .generic_selection'nt
                  else
                    .T .STAR't
                else
                  if n < 584 then
                    .NT .multiplicative_expression'nt
                  else
                    if n < 585 then
                      .T .RIGHT't
                    else
                      .NT .shift_expression'nt
              else
                if n < 588 then
                  if n < 587 then
                    .NT .assignment_operator'nt
                  else
                    .T .ADD_ASSIGN't
                else
                  if n < 589 then
                    .T .AND_ASSIGN't
                  else
                    if n < 590 then
                      .T .DIV_ASSIGN't
                    else
                      .T .EQ't
            else
              if n < 596 then
                if n < 593 then
                  if n < 592 then
                    .T .LEFT_ASSIGN't
                  else
                    .T .MOD_ASSIGN't
                else
                  if n < 594 then
                    .T .MUL_ASSIGN't
                  else
                    if n < 595 then
                      .T .OR_ASSIGN't
                    else
                      .T .RIGHT_ASSIGN't
              else
                if n < 598 then
                  if n < 597 then
                    .T .SUB_ASSIGN't
                  else
                    .T .XOR_ASSIGN't
                else
                  if n < 599 then
                    .NT .unary_expression'nt
                  else
                    if n < 600 then
                      .T .RPAREN't
                    else
                      .T .LPAREN't
          else
            if n < 611 then
              if n < 606 then
                if n < 603 then
                  if n < 602 then
                    .T .OTHER_NAME't
                  else
                    .T .PTR't
                else
                  if n < 604 then
                    .NT .postfix_expression'nt
                  else
                    if n < 605 then
                      .NT .primary_expression'nt
                    else
                      .NT .unary_expression'nt
              else
                if n < 608 then
                  if n < 607 then
                    .NT .unary_operator'nt
                  else
                    .T .LPAREN't
                else
                  if n < 609 then
                    .T .ALIGNAS't
                  else
                    if n < 610 then
                      .T .CHAR't
                    else
                      .T .CONST't
            else
              if n < 616 then
                if n < 613 then
                  if n < 612 then
                    .T .DOUBLE't
                  else
                    .T .LPAREN't
                else
                  if n < 614 then
                    .T .ALIGNOF't
                  else
                    if n < 615 then
                      .T .AND't
                    else
                      .T .BANG't
              else
                if n < 619 then
                  if n < 617 then
                    .T .RPAREN't
                  else
                    if n < 618 then
                      .T .LPAREN't
                    else
                      .NT .gcc_attribute_word'nt
                else
                  if n < 620 then
                    .T .CONST't
                  else
                    if n < 621 then
                      .T .OTHER_NAME't
                    else
                      .T .PACKED't
        else
          if n < 643 then
            if n < 632 then
              if n < 627 then
                if n < 624 then
                  if n < 623 then
                    .T .LPAREN't
                  else
                    .T .LPAREN't
                else
                  if n < 625 then
                    .T .ATTRIBUTE't
                  else
                    if n < 626 then
                      .T .ENUM't
                    else
                      .T .FLOAT't
              else
                if n < 629 then
                  if n < 628 then
                    .T .FLOAT16't
                  else
                    .T .LPAREN't
                else
                  if n < 630 then
                    .T .BUILTIN_OFFSETOF't
                  else
                    if n < 631 then
                      .T .LPAREN't
                    else
                      .T .BUILTIN_VA_ARG't
            else
              if n < 637 then
                if n < 634 then
                  if n < 633 then
                    .T .CONSTANT't
                  else
                    .T .DEC't
                else
                  if n < 635 then
                    .T .LPAREN't
                  else
                    if n < 636 then
                      .T .GENERIC't
                    else
                      .T .LPAREN't
              else
                if n < 640 then
                  if n < 638 then
                    .T .INC't
                  else
                    if n < 639 then
                      .T .INT't
                    else
                      .T .LONG't
                else
                  if n < 641 then
                    .T .LPAREN't
                  else
                    if n < 642 then
                      .T .LPAREN't
                    else
                      .T .PACKED't
          else
            if n < 653 then
              if n < 648 then
                if n < 645 then
                  if n < 644 then
                    .T .RESTRICT't
                  else
                    .T .SHORT't
                else
                  if n < 646 then
                    .T .SIGNED't
                  else
                    if n < 647 then
                      .T .LPAREN't
                    else
                      .T .MINUS't
              else
                if n < 650 then
                  if n < 649 then
                    .T .PLUS't
                  else
                    .T .SIZEOF't
                else
                  if n < 651 then
                    .T .STAR't
                  else
                    if n < 652 then
                      .T .STRING_LITERAL't
                    else
                      .T .TILDE't
            else
              if n < 658 then
                if n < 655 then
                  if n < 654 then
                    .T .VAR_NAME't
                  else
                    .T .LPAREN't
                else
                  if n < 656 then
                    .T .STATIC_ASSERT't
                  else
                    if n < 657 then
                      .T .STRUCT't
                    else
                      .T .TYPEDEF't
              else
                if n < 661 then
                  if n < 659 then
                    .T .TYPEDEF_NAME't
                  else
                    if n < 660 then
                      .T .UNDERSCORE_BOOL't
                    else
                      .T .UNION't
                else
                  if n < 662 then
                    .T .UNSIGNED't
                  else
                    if n < 663 then
                      .T .VOID't
                    else
                      .T .VOLATILE't

/-- Coq `last_symb_of_non_init_state`. -/
def last_symb_of_non_init_state (s : noninitstate) : symbol :=
  last_symb_aux s.val

/-- Coq `start_nt`. -/
def start_nt : initstate → nonterminal
  | .Init'0 => .translation_unit_file'nt

end LCC.Cparser.Parser
