/-
  LCC — Lean C Compiler
  GENERATED FILE — DO NOT EDIT.
  Regenerate with `tools/translate_parser.py` (translates the
  menhir-generated `cparser/Parser.v` of CompCert).

  The productions of the C grammar with their semantic actions
  (Coq: `Gram.prod_contents`), and the `Grammar` instance.
-/

import LCC.Cparser.Parser_tables1

set_option linter.unusedVariables false

namespace LCC.Cparser.Parser

open LCC.MenhirLib

/-- Coq `prod_contents`: for each production, its left-hand side,
    its reversed right-hand side, and its semantic action. -/
def prod_contents (p : production) :
    Σ pc : nonterminal × List symbol,
      arrows_right (symbol_semantic_type (.NT pc.1))
        (pc.2.map symbol_semantic_type) :=
  match p with
  | .Prod'AND_expression'0 =>
    ⟨(.AND_expression'nt, [.NT .equality_expression'nt]),
     fun expr => (expr)⟩
  | .Prod'AND_expression'1 =>
    ⟨(.AND_expression'nt, [.NT .equality_expression'nt, .T .AND't, .NT .AND_expression'nt]),
     fun expr2 _2 expr1 => ((expression.BINARY binary_operator.BAND (Prod.fst expr1) (Prod.fst expr2), Prod.snd expr1))⟩
  | .Prod'abstract_declarator'0 =>
    ⟨(.abstract_declarator'nt, [.NT .pointer'nt]),
     fun pt => ((Prod.fst pt) decl_type.JUSTBASE)⟩
  | .Prod'abstract_declarator'1 =>
    ⟨(.abstract_declarator'nt, [.NT .direct_abstract_declarator'nt, .NT .pointer'nt]),
     fun typ pt => ((Prod.fst pt) typ)⟩
  | .Prod'abstract_declarator'2 =>
    ⟨(.abstract_declarator'nt, [.NT .direct_abstract_declarator'nt]),
     fun typ => (typ)⟩
  | .Prod'additive_expression'0 =>
    ⟨(.additive_expression'nt, [.NT .multiplicative_expression'nt]),
     fun expr => (expr)⟩
  | .Prod'additive_expression'1 =>
    ⟨(.additive_expression'nt, [.NT .multiplicative_expression'nt, .T .PLUS't, .NT .additive_expression'nt]),
     fun expr2 _2 expr1 => ((expression.BINARY binary_operator.ADD (Prod.fst expr1) (Prod.fst expr2), Prod.snd expr1))⟩
  | .Prod'additive_expression'2 =>
    ⟨(.additive_expression'nt, [.NT .multiplicative_expression'nt, .T .MINUS't, .NT .additive_expression'nt]),
     fun expr2 _2 expr1 => ((expression.BINARY binary_operator.SUB (Prod.fst expr1) (Prod.fst expr2), Prod.snd expr1))⟩
  | .Prod'argument_expression_list'0 =>
    ⟨(.argument_expression_list'nt, [.NT .assignment_expression'nt]),
     fun expr => ([Prod.fst expr])⟩
  | .Prod'argument_expression_list'1 =>
    ⟨(.argument_expression_list'nt, [.NT .assignment_expression'nt, .T .COMMA't, .NT .argument_expression_list'nt]),
     fun exprt _2 exprq => (Prod.fst exprt :: exprq)⟩
  | .Prod'asm_arguments'0 =>
    ⟨(.asm_arguments'nt, []),
     ((([], []), []))⟩
  | .Prod'asm_arguments'1 =>
    ⟨(.asm_arguments'nt, [.NT .asm_operands'nt, .T .COLON't]),
     fun o _1 => (((o, []), []))⟩
  | .Prod'asm_arguments'2 =>
    ⟨(.asm_arguments'nt, [.NT .asm_operands'nt, .T .COLON't, .NT .asm_operands'nt, .T .COLON't]),
     fun i _3 o _1 => (((o, i), []))⟩
  | .Prod'asm_arguments'3 =>
    ⟨(.asm_arguments'nt, [.NT .asm_flags'nt, .T .COLON't, .NT .asm_operands'nt, .T .COLON't, .NT .asm_operands'nt, .T .COLON't]),
     fun f _5 i _3 o _1 => (((o, i), f))⟩
  | .Prod'asm_attributes'0 =>
    ⟨(.asm_attributes'nt, []),
     ([])⟩
  | .Prod'asm_attributes'1 =>
    ⟨(.asm_attributes'nt, [.NT .asm_attributes'nt, .T .CONST't]),
     fun attr _1 => (cvspec.CV_CONST :: attr)⟩
  | .Prod'asm_attributes'2 =>
    ⟨(.asm_attributes'nt, [.NT .asm_attributes'nt, .T .VOLATILE't]),
     fun attr _1 => (cvspec.CV_VOLATILE :: attr)⟩
  | .Prod'asm_flags'0 =>
    ⟨(.asm_flags'nt, [.T .STRING_LITERAL't]),
     fun f => (match f with | ((enc, s), loc_) => (enc, s) :: [])⟩
  | .Prod'asm_flags'1 =>
    ⟨(.asm_flags'nt, [.NT .asm_flags'nt, .T .COMMA't, .T .STRING_LITERAL't]),
     fun fl _2 f => (match f with | ((enc, s), loc_) => (enc, s) :: fl)⟩
  | .Prod'asm_op_name'0 =>
    ⟨(.asm_op_name'nt, []),
     (none)⟩
  | .Prod'asm_op_name'1 =>
    ⟨(.asm_op_name'nt, [.T .RBRACK't, .T .OTHER_NAME't, .T .LBRACK't]),
     fun _3 n _1 => (some (Prod.fst n))⟩
  | .Prod'asm_operand'0 =>
    ⟨(.asm_operand'nt, [.T .RPAREN't, .NT .expression'nt, .T .LPAREN't, .T .STRING_LITERAL't, .NT .asm_op_name'nt]),
     fun _5 e _3 cstr n => (match cstr with | ((enc, s), loc_) => asm_operand.ASMOPERAND n enc s (Prod.fst e))⟩
  | .Prod'asm_operands'0 =>
    ⟨(.asm_operands'nt, []),
     ([])⟩
  | .Prod'asm_operands'1 =>
    ⟨(.asm_operands'nt, [.NT .asm_operands_ne'nt]),
     fun ol => (List.reverse ol)⟩
  | .Prod'asm_operands_ne'0 =>
    ⟨(.asm_operands_ne'nt, [.NT .asm_operand'nt, .T .COMMA't, .NT .asm_operands_ne'nt]),
     fun o _2 ol => (o :: ol)⟩
  | .Prod'asm_operands_ne'1 =>
    ⟨(.asm_operands_ne'nt, [.NT .asm_operand'nt]),
     fun o => ([o])⟩
  | .Prod'asm_statement'0 =>
    ⟨(.asm_statement'nt, [.T .SEMICOLON't, .T .RPAREN't, .NT .asm_arguments'nt, .T .STRING_LITERAL't, .T .LPAREN't, .NT .asm_attributes'nt, .T .ASM't]),
     fun _7 _6 args template _3 attr loc_ => (match template with | ((enc, chars), _) => match args with | ((outputs, inputs), flags) => statement.ASM attr enc chars outputs inputs flags loc_)⟩
  | .Prod'assignment_expression'0 =>
    ⟨(.assignment_expression'nt, [.NT .conditional_expression'nt]),
     fun expr => (expr)⟩
  | .Prod'assignment_expression'1 =>
    ⟨(.assignment_expression'nt, [.NT .assignment_expression'nt, .NT .assignment_operator'nt, .NT .unary_expression'nt]),
     fun expr2 op expr1 => ((expression.BINARY op (Prod.fst expr1) (Prod.fst expr2), Prod.snd expr1))⟩
  | .Prod'assignment_operator'0 =>
    ⟨(.assignment_operator'nt, [.T .EQ't]),
     fun _1 => (binary_operator.ASSIGN)⟩
  | .Prod'assignment_operator'1 =>
    ⟨(.assignment_operator'nt, [.T .MUL_ASSIGN't]),
     fun _1 => (binary_operator.MUL_ASSIGN)⟩
  | .Prod'assignment_operator'2 =>
    ⟨(.assignment_operator'nt, [.T .DIV_ASSIGN't]),
     fun _1 => (binary_operator.DIV_ASSIGN)⟩
  | .Prod'assignment_operator'3 =>
    ⟨(.assignment_operator'nt, [.T .MOD_ASSIGN't]),
     fun _1 => (binary_operator.MOD_ASSIGN)⟩
  | .Prod'assignment_operator'4 =>
    ⟨(.assignment_operator'nt, [.T .ADD_ASSIGN't]),
     fun _1 => (binary_operator.ADD_ASSIGN)⟩
  | .Prod'assignment_operator'5 =>
    ⟨(.assignment_operator'nt, [.T .SUB_ASSIGN't]),
     fun _1 => (binary_operator.SUB_ASSIGN)⟩
  | .Prod'assignment_operator'6 =>
    ⟨(.assignment_operator'nt, [.T .LEFT_ASSIGN't]),
     fun _1 => (binary_operator.SHL_ASSIGN)⟩
  | .Prod'assignment_operator'7 =>
    ⟨(.assignment_operator'nt, [.T .RIGHT_ASSIGN't]),
     fun _1 => (binary_operator.SHR_ASSIGN)⟩
  | .Prod'assignment_operator'8 =>
    ⟨(.assignment_operator'nt, [.T .XOR_ASSIGN't]),
     fun _1 => (binary_operator.XOR_ASSIGN)⟩
  | .Prod'assignment_operator'9 =>
    ⟨(.assignment_operator'nt, [.T .OR_ASSIGN't]),
     fun _1 => (binary_operator.BOR_ASSIGN)⟩
  | .Prod'assignment_operator'10 =>
    ⟨(.assignment_operator'nt, [.T .AND_ASSIGN't]),
     fun _1 => (binary_operator.BAND_ASSIGN)⟩
  | .Prod'attribute_specifier'0 =>
    ⟨(.attribute_specifier'nt, [.T .RPAREN't, .T .RPAREN't, .NT .gcc_attribute_list'nt, .T .LPAREN't, .T .LPAREN't, .T .ATTRIBUTE't]),
     fun _6 _5 attr _3 _2 loc_ => ((attribute'.GCC_ATTR (List.reverse attr) loc_, loc_))⟩
  | .Prod'attribute_specifier'1 =>
    ⟨(.attribute_specifier'nt, [.T .RPAREN't, .NT .argument_expression_list'nt, .T .LPAREN't, .T .PACKED't]),
     fun _4 args _2 loc_ => ((attribute'.PACKED_ATTR (List.reverse args) loc_, loc_))⟩
  | .Prod'attribute_specifier'2 =>
    ⟨(.attribute_specifier'nt, [.T .RPAREN't, .NT .argument_expression_list'nt, .T .LPAREN't, .T .ALIGNAS't]),
     fun _4 args _2 loc_ => ((attribute'.ALIGNAS_ATTR (List.reverse args) loc_, loc_))⟩
  | .Prod'attribute_specifier'3 =>
    ⟨(.attribute_specifier'nt, [.T .RPAREN't, .NT .type_name'nt, .T .LPAREN't, .T .ALIGNAS't]),
     fun _4 typ _2 loc_ => ((attribute'.ALIGNAS_ATTR [expression.ALIGNOF typ] loc_, loc_))⟩
  | .Prod'attribute_specifier_list'0 =>
    ⟨(.attribute_specifier_list'nt, []),
     ([])⟩
  | .Prod'attribute_specifier_list'1 =>
    ⟨(.attribute_specifier_list'nt, [.NT .attribute_specifier_list'nt, .NT .attribute_specifier'nt]),
     fun attrs attr => (Prod.fst attr :: attrs)⟩
  | .Prod'block_item'0 =>
    ⟨(.block_item'nt, [.NT .declaration'nt]),
     fun decl => (statement.DEFINITION decl)⟩
  | .Prod'block_item'1 =>
    ⟨(.block_item'nt, [.NT .statement_dangerous'nt]),
     fun stmt => (stmt)⟩
  | .Prod'block_item'2 =>
    ⟨(.block_item'nt, [.T .PRAGMA't]),
     fun p => (statement.DEFINITION (definition.PRAGMA (Prod.fst p) (Prod.snd p)))⟩
  | .Prod'block_item_list'0 =>
    ⟨(.block_item_list'nt, [.NT .block_item'nt]),
     fun stmt => ([stmt])⟩
  | .Prod'block_item_list'1 =>
    ⟨(.block_item_list'nt, [.NT .block_item'nt, .NT .block_item_list'nt]),
     fun stmtt stmtq => (stmtt :: stmtq)⟩
  | .Prod'c_initializer'0 =>
    ⟨(.c_initializer'nt, [.NT .assignment_expression'nt]),
     fun expr => (init_expression.SINGLE_INIT (Prod.fst expr))⟩
  | .Prod'c_initializer'1 =>
    ⟨(.c_initializer'nt, [.T .RBRACE't, .NT .initializer_list'nt, .T .LBRACE't]),
     fun _3 init _1 => (init_expression.COMPOUND_INIT (List.reverse init))⟩
  | .Prod'c_initializer'2 =>
    ⟨(.c_initializer'nt, [.T .RBRACE't, .T .COMMA't, .NT .initializer_list'nt, .T .LBRACE't]),
     fun _4 _3 init _1 => (init_expression.COMPOUND_INIT (List.reverse init))⟩
  | .Prod'cast_expression'0 =>
    ⟨(.cast_expression'nt, [.NT .unary_expression'nt]),
     fun expr => (expr)⟩
  | .Prod'cast_expression'1 =>
    ⟨(.cast_expression'nt, [.NT .cast_expression'nt, .T .RPAREN't, .NT .type_name'nt, .T .LPAREN't]),
     fun expr _3 typ loc_ => ((expression.CAST typ (init_expression.SINGLE_INIT (Prod.fst expr)), loc_))⟩
  | .Prod'compound_statement'0 =>
    ⟨(.compound_statement'nt, [.T .RBRACE't, .NT .block_item_list'nt, .T .LBRACE't]),
     fun _3 lst loc_ => (statement.BLOCK (List.reverse lst) loc_)⟩
  | .Prod'compound_statement'1 =>
    ⟨(.compound_statement'nt, [.T .RBRACE't, .T .LBRACE't]),
     fun _2 loc_ => (statement.BLOCK [] loc_)⟩
  | .Prod'conditional_expression'0 =>
    ⟨(.conditional_expression'nt, [.NT .logical_OR_expression'nt]),
     fun expr => (expr)⟩
  | .Prod'conditional_expression'1 =>
    ⟨(.conditional_expression'nt, [.NT .conditional_expression'nt, .T .COLON't, .NT .expression'nt, .T .QUESTION't, .NT .logical_OR_expression'nt]),
     fun expr3 _4 expr2 _2 expr1 => ((expression.QUESTION (Prod.fst expr1) (Prod.fst expr2) (Prod.fst expr3), Prod.snd expr1))⟩
  | .Prod'constant_expression'0 =>
    ⟨(.constant_expression'nt, [.NT .conditional_expression'nt]),
     fun expr => (expr)⟩
  | .Prod'declaration'0 =>
    ⟨(.declaration'nt, [.T .SEMICOLON't, .NT .init_declarator_list'nt, .NT .declaration_specifiers'nt]),
     fun _3 decls decspec => (definition.DECDEF (Prod.fst decspec, List.reverse decls) (Prod.snd decspec))⟩
  | .Prod'declaration'1 =>
    ⟨(.declaration'nt, [.T .SEMICOLON't, .NT .declaration_specifiers'nt]),
     fun _2 decspec => (definition.DECDEF (Prod.fst decspec, []) (Prod.snd decspec))⟩
  | .Prod'declaration'2 =>
    ⟨(.declaration'nt, [.NT .static_assert_declaration'nt]),
     fun asrt => (match asrt with | (((e, loc_e), (s, loc_s)), loc_) => definition.STATIC_ASSERT e loc_e s loc_s loc_)⟩
  | .Prod'declaration_list'0 =>
    ⟨(.declaration_list'nt, [.NT .declaration'nt]),
     fun d => ([d])⟩
  | .Prod'declaration_list'1 =>
    ⟨(.declaration_list'nt, [.NT .declaration'nt, .NT .declaration_list'nt]),
     fun d dl => (d :: dl)⟩
  | .Prod'declaration_specifiers'0 =>
    ⟨(.declaration_specifiers'nt, [.NT .declaration_specifiers'nt, .NT .storage_class_specifier'nt]),
     fun rest storage_ => ((spec_elem.SpecStorage (Prod.fst storage_) :: Prod.fst rest, Prod.snd storage_))⟩
  | .Prod'declaration_specifiers'1 =>
    ⟨(.declaration_specifiers'nt, [.NT .declaration_specifiers_typespec_opt'nt, .NT .type_specifier'nt]),
     fun rest typ => ((spec_elem.SpecType (Prod.fst typ) :: rest, Prod.snd typ))⟩
  | .Prod'declaration_specifiers'2 =>
    ⟨(.declaration_specifiers'nt, [.NT .declaration_specifiers'nt, .NT .type_qualifier_noattr'nt]),
     fun rest qual => ((spec_elem.SpecCV (Prod.fst qual) :: Prod.fst rest, Prod.snd qual))⟩
  | .Prod'declaration_specifiers'3 =>
    ⟨(.declaration_specifiers'nt, [.NT .declaration_specifiers'nt, .NT .attribute_specifier'nt]),
     fun rest attr => ((spec_elem.SpecCV (cvspec.CV_ATTR (Prod.fst attr)) :: Prod.fst rest, Prod.snd attr))⟩
  | .Prod'declaration_specifiers'4 =>
    ⟨(.declaration_specifiers'nt, [.NT .declaration_specifiers'nt, .NT .function_specifier'nt]),
     fun rest func => ((spec_elem.SpecFunction (Prod.fst func) :: Prod.fst rest, Prod.snd func))⟩
  | .Prod'declaration_specifiers_typespec_opt'0 =>
    ⟨(.declaration_specifiers_typespec_opt'nt, [.NT .declaration_specifiers_typespec_opt'nt, .NT .storage_class_specifier'nt]),
     fun rest storage_ => (spec_elem.SpecStorage (Prod.fst storage_) :: rest)⟩
  | .Prod'declaration_specifiers_typespec_opt'1 =>
    ⟨(.declaration_specifiers_typespec_opt'nt, [.NT .declaration_specifiers_typespec_opt'nt, .NT .type_specifier'nt]),
     fun rest typ => (spec_elem.SpecType (Prod.fst typ) :: rest)⟩
  | .Prod'declaration_specifiers_typespec_opt'2 =>
    ⟨(.declaration_specifiers_typespec_opt'nt, [.NT .declaration_specifiers_typespec_opt'nt, .NT .type_qualifier'nt]),
     fun rest qual => (spec_elem.SpecCV (Prod.fst qual) :: rest)⟩
  | .Prod'declaration_specifiers_typespec_opt'3 =>
    ⟨(.declaration_specifiers_typespec_opt'nt, [.NT .declaration_specifiers_typespec_opt'nt, .NT .function_specifier'nt]),
     fun rest func => (spec_elem.SpecFunction (Prod.fst func) :: rest)⟩
  | .Prod'declaration_specifiers_typespec_opt'4 =>
    ⟨(.declaration_specifiers_typespec_opt'nt, []),
     ([])⟩
  | .Prod'declarator'0 =>
    ⟨(.declarator'nt, [.NT .attribute_specifier_list'nt, .NT .declarator_noattrend'nt]),
     fun attrs decl => (match decl with | name.Name name_ typ attr loc_ => name.Name name_ typ (List.append attr attrs) loc_)⟩
  | .Prod'declarator_noattrend'0 =>
    ⟨(.declarator_noattrend'nt, [.NT .direct_declarator'nt]),
     fun decl => (decl)⟩
  | .Prod'declarator_noattrend'1 =>
    ⟨(.declarator_noattrend'nt, [.NT .direct_declarator'nt, .NT .pointer'nt]),
     fun decl pt => (match decl with | name.Name name_ typ attr _ => name.Name name_ ((Prod.fst pt) typ) attr (Prod.snd pt))⟩
  | .Prod'designation'0 =>
    ⟨(.designation'nt, [.T .EQ't, .NT .designator_list'nt]),
     fun _2 design => (List.reverse design)⟩
  | .Prod'designator'0 =>
    ⟨(.designator'nt, [.T .RBRACK't, .NT .constant_expression'nt, .T .LBRACK't]),
     fun _3 expr _1 => (initwhat.ATINDEX_INIT (Prod.fst expr))⟩
  | .Prod'designator'1 =>
    ⟨(.designator'nt, [.T .OTHER_NAME't, .T .DOT't]),
     fun id _1 => (initwhat.INFIELD_INIT (Prod.fst id))⟩
  | .Prod'designator_list'0 =>
    ⟨(.designator_list'nt, [.NT .designator'nt]),
     fun design => ([design])⟩
  | .Prod'designator_list'1 =>
    ⟨(.designator_list'nt, [.NT .designator'nt, .NT .designator_list'nt]),
     fun designt designq => (designt :: designq)⟩
  | .Prod'direct_abstract_declarator'0 =>
    ⟨(.direct_abstract_declarator'nt, [.T .RPAREN't, .NT .abstract_declarator'nt, .T .LPAREN't]),
     fun _3 typ _1 => (typ)⟩
  | .Prod'direct_abstract_declarator'1 =>
    ⟨(.direct_abstract_declarator'nt, [.T .RBRACK't, .NT .assignment_expression'nt, .NT .type_qualifier_list'nt, .T .LBRACK't, .NT .direct_abstract_declarator'nt]),
     fun _5 expr cvspec_ _2 typ => (decl_type.ARRAY typ cvspec_ false (some (Prod.fst expr)))⟩
  | .Prod'direct_abstract_declarator'2 =>
    ⟨(.direct_abstract_declarator'nt, [.T .RBRACK't, .NT .assignment_expression'nt, .NT .type_qualifier_list'nt, .T .LBRACK't]),
     fun _4 expr cvspec_ _1 => (decl_type.ARRAY decl_type.JUSTBASE cvspec_ false (some (Prod.fst expr)))⟩
  | .Prod'direct_abstract_declarator'3 =>
    ⟨(.direct_abstract_declarator'nt, [.T .RBRACK't, .NT .assignment_expression'nt, .T .LBRACK't, .NT .direct_abstract_declarator'nt]),
     fun _4 expr _2 typ => (decl_type.ARRAY typ [] false (some (Prod.fst expr)))⟩
  | .Prod'direct_abstract_declarator'4 =>
    ⟨(.direct_abstract_declarator'nt, [.T .RBRACK't, .NT .assignment_expression'nt, .T .LBRACK't]),
     fun _3 expr _1 => (decl_type.ARRAY decl_type.JUSTBASE [] false (some (Prod.fst expr)))⟩
  | .Prod'direct_abstract_declarator'5 =>
    ⟨(.direct_abstract_declarator'nt, [.T .RBRACK't, .NT .type_qualifier_list'nt, .T .LBRACK't, .NT .direct_abstract_declarator'nt]),
     fun _4 cvspec_ _2 typ => (decl_type.ARRAY typ cvspec_ false none)⟩
  | .Prod'direct_abstract_declarator'6 =>
    ⟨(.direct_abstract_declarator'nt, [.T .RBRACK't, .NT .type_qualifier_list'nt, .T .LBRACK't]),
     fun _3 cvspec_ _1 => (decl_type.ARRAY decl_type.JUSTBASE cvspec_ false none)⟩
  | .Prod'direct_abstract_declarator'7 =>
    ⟨(.direct_abstract_declarator'nt, [.T .RBRACK't, .T .LBRACK't, .NT .direct_abstract_declarator'nt]),
     fun _3 _2 typ => (decl_type.ARRAY typ [] false none)⟩
  | .Prod'direct_abstract_declarator'8 =>
    ⟨(.direct_abstract_declarator'nt, [.T .RBRACK't, .T .LBRACK't]),
     fun _2 _1 => (decl_type.ARRAY decl_type.JUSTBASE [] false none)⟩
  | .Prod'direct_abstract_declarator'9 =>
    ⟨(.direct_abstract_declarator'nt, [.T .RBRACK't, .NT .assignment_expression'nt, .NT .type_qualifier_list'nt, .T .STATIC't, .T .LBRACK't, .NT .direct_abstract_declarator'nt]),
     fun _6 expr cvspec_ _3 _2 typ => (decl_type.ARRAY typ cvspec_ true (some (Prod.fst expr)))⟩
  | .Prod'direct_abstract_declarator'10 =>
    ⟨(.direct_abstract_declarator'nt, [.T .RBRACK't, .NT .assignment_expression'nt, .NT .type_qualifier_list'nt, .T .STATIC't, .T .LBRACK't]),
     fun _5 expr cvspec_ _2 _1 => (decl_type.ARRAY decl_type.JUSTBASE cvspec_ true (some (Prod.fst expr)))⟩
  | .Prod'direct_abstract_declarator'11 =>
    ⟨(.direct_abstract_declarator'nt, [.T .RBRACK't, .NT .assignment_expression'nt, .T .STATIC't, .T .LBRACK't, .NT .direct_abstract_declarator'nt]),
     fun _5 expr _3 _2 typ => (decl_type.ARRAY typ [] true (some (Prod.fst expr)))⟩
  | .Prod'direct_abstract_declarator'12 =>
    ⟨(.direct_abstract_declarator'nt, [.T .RBRACK't, .NT .assignment_expression'nt, .T .STATIC't, .T .LBRACK't]),
     fun _4 expr _2 _1 => (decl_type.ARRAY decl_type.JUSTBASE [] true (some (Prod.fst expr)))⟩
  | .Prod'direct_abstract_declarator'13 =>
    ⟨(.direct_abstract_declarator'nt, [.T .RBRACK't, .NT .assignment_expression'nt, .T .STATIC't, .NT .type_qualifier_list'nt, .T .LBRACK't, .NT .direct_abstract_declarator'nt]),
     fun _6 expr _4 cvspec_ _2 typ => (decl_type.ARRAY typ cvspec_ true (some (Prod.fst expr)))⟩
  | .Prod'direct_abstract_declarator'14 =>
    ⟨(.direct_abstract_declarator'nt, [.T .RBRACK't, .NT .assignment_expression'nt, .T .STATIC't, .NT .type_qualifier_list'nt, .T .LBRACK't]),
     fun _5 expr _3 cvspec_ _1 => (decl_type.ARRAY decl_type.JUSTBASE cvspec_ true (some (Prod.fst expr)))⟩
  | .Prod'direct_abstract_declarator'15 =>
    ⟨(.direct_abstract_declarator'nt, [.T .RPAREN't, .NT .parameter_type_list'nt, .T .LPAREN't, .NT .direct_abstract_declarator'nt]),
     fun _4 params _2 typ => (decl_type.PROTO typ params)⟩
  | .Prod'direct_abstract_declarator'16 =>
    ⟨(.direct_abstract_declarator'nt, [.T .RPAREN't, .NT .parameter_type_list'nt, .T .LPAREN't]),
     fun _3 params _1 => (decl_type.PROTO decl_type.JUSTBASE params)⟩
  | .Prod'direct_abstract_declarator'17 =>
    ⟨(.direct_abstract_declarator'nt, [.T .RPAREN't, .T .LPAREN't, .NT .direct_abstract_declarator'nt]),
     fun _3 _2 typ => (decl_type.PROTO_OLD typ [])⟩
  | .Prod'direct_abstract_declarator'18 =>
    ⟨(.direct_abstract_declarator'nt, [.T .RPAREN't, .T .LPAREN't]),
     fun _2 _1 => (decl_type.PROTO_OLD decl_type.JUSTBASE [])⟩
  | .Prod'direct_declarator'0 =>
    ⟨(.direct_declarator'nt, [.T .VAR_NAME't]),
     fun id => (name.Name (Prod.fst id) decl_type.JUSTBASE [] (Prod.snd id))⟩
  | .Prod'direct_declarator'1 =>
    ⟨(.direct_declarator'nt, [.T .RPAREN't, .NT .declarator'nt, .T .LPAREN't]),
     fun _3 decl _1 => (decl)⟩
  | .Prod'direct_declarator'2 =>
    ⟨(.direct_declarator'nt, [.T .RBRACK't, .NT .assignment_expression'nt, .NT .type_qualifier_list'nt, .T .LBRACK't, .NT .direct_declarator'nt]),
     fun _5 expr quallst _2 decl => (match decl with | name.Name name_ typ attr loc_ => name.Name name_ (decl_type.ARRAY typ (List.reverse quallst) false (some (Prod.fst expr))) attr loc_)⟩
  | .Prod'direct_declarator'3 =>
    ⟨(.direct_declarator'nt, [.T .RBRACK't, .NT .assignment_expression'nt, .T .LBRACK't, .NT .direct_declarator'nt]),
     fun _4 expr _2 decl => (match decl with | name.Name name_ typ attr loc_ => name.Name name_ (decl_type.ARRAY typ [] false (some (Prod.fst expr))) attr loc_)⟩
  | .Prod'direct_declarator'4 =>
    ⟨(.direct_declarator'nt, [.T .RBRACK't, .NT .type_qualifier_list'nt, .T .LBRACK't, .NT .direct_declarator'nt]),
     fun _4 quallst _2 decl => (match decl with | name.Name name_ typ attr loc_ => name.Name name_ (decl_type.ARRAY typ (List.reverse quallst) false none) attr loc_)⟩
  | .Prod'direct_declarator'5 =>
    ⟨(.direct_declarator'nt, [.T .RBRACK't, .T .LBRACK't, .NT .direct_declarator'nt]),
     fun _3 _2 decl => (match decl with | name.Name name_ typ attr loc_ => name.Name name_ (decl_type.ARRAY typ [] false none) attr loc_)⟩
  | .Prod'direct_declarator'6 =>
    ⟨(.direct_declarator'nt, [.T .RBRACK't, .NT .assignment_expression'nt, .NT .type_qualifier_list'nt, .T .STATIC't, .T .LBRACK't, .NT .direct_declarator'nt]),
     fun _6 expr quallst _3 _2 decl => (match decl with | name.Name name_ typ attr loc_ => name.Name name_ (decl_type.ARRAY typ (List.reverse quallst) true (some (Prod.fst expr))) attr loc_)⟩
  | .Prod'direct_declarator'7 =>
    ⟨(.direct_declarator'nt, [.T .RBRACK't, .NT .assignment_expression'nt, .T .STATIC't, .T .LBRACK't, .NT .direct_declarator'nt]),
     fun _5 expr _3 _2 decl => (match decl with | name.Name name_ typ attr loc_ => name.Name name_ (decl_type.ARRAY typ [] true (some (Prod.fst expr))) attr loc_)⟩
  | .Prod'direct_declarator'8 =>
    ⟨(.direct_declarator'nt, [.T .RBRACK't, .NT .assignment_expression'nt, .T .STATIC't, .NT .type_qualifier_list'nt, .T .LBRACK't, .NT .direct_declarator'nt]),
     fun _6 expr _4 quallst _2 decl => (match decl with | name.Name name_ typ attr loc_ => name.Name name_ (decl_type.ARRAY typ (List.reverse quallst) true (some (Prod.fst expr))) attr loc_)⟩
  | .Prod'direct_declarator'9 =>
    ⟨(.direct_declarator'nt, [.T .RPAREN't, .NT .parameter_type_list'nt, .T .LPAREN't, .NT .direct_declarator'nt]),
     fun _4 params _2 decl => (match decl with | name.Name name_ typ attr loc_ => name.Name name_ (decl_type.PROTO typ params) attr loc_)⟩
  | .Prod'direct_declarator'10 =>
    ⟨(.direct_declarator'nt, [.T .RPAREN't, .T .LPAREN't, .NT .direct_declarator'nt]),
     fun _3 _2 decl => (match decl with | name.Name name_ typ attr loc_ => name.Name name_ (decl_type.PROTO_OLD typ []) attr loc_)⟩
  | .Prod'direct_declarator'11 =>
    ⟨(.direct_declarator'nt, [.T .RPAREN't, .NT .identifier_list'nt, .T .LPAREN't, .NT .direct_declarator'nt]),
     fun _4 params _2 decl => (match decl with | name.Name name_ typ attr loc_ => name.Name name_ (decl_type.PROTO_OLD typ (List.reverse params)) attr loc_)⟩
  | .Prod'enum_specifier'0 =>
    ⟨(.enum_specifier'nt, [.T .RBRACE't, .NT .enumerator_list'nt, .T .LBRACE't, .T .OTHER_NAME't, .NT .attribute_specifier_list'nt, .T .ENUM't]),
     fun _6 enum_list _4 name_ attrs loc_ => ((typeSpecifier.Tenum (some (Prod.fst name_)) (some (List.reverse enum_list)) attrs, loc_))⟩
  | .Prod'enum_specifier'1 =>
    ⟨(.enum_specifier'nt, [.T .RBRACE't, .NT .enumerator_list'nt, .T .LBRACE't, .NT .attribute_specifier_list'nt, .T .ENUM't]),
     fun _5 enum_list _3 attrs loc_ => ((typeSpecifier.Tenum none (some (List.reverse enum_list)) attrs, loc_))⟩
  | .Prod'enum_specifier'2 =>
    ⟨(.enum_specifier'nt, [.T .RBRACE't, .T .COMMA't, .NT .enumerator_list'nt, .T .LBRACE't, .T .OTHER_NAME't, .NT .attribute_specifier_list'nt, .T .ENUM't]),
     fun _7 _6 enum_list _4 name_ attrs loc_ => ((typeSpecifier.Tenum (some (Prod.fst name_)) (some (List.reverse enum_list)) attrs, loc_))⟩
  | .Prod'enum_specifier'3 =>
    ⟨(.enum_specifier'nt, [.T .RBRACE't, .T .COMMA't, .NT .enumerator_list'nt, .T .LBRACE't, .NT .attribute_specifier_list'nt, .T .ENUM't]),
     fun _6 _5 enum_list _3 attrs loc_ => ((typeSpecifier.Tenum none (some (List.reverse enum_list)) attrs, loc_))⟩
  | .Prod'enum_specifier'4 =>
    ⟨(.enum_specifier'nt, [.T .OTHER_NAME't, .NT .attribute_specifier_list'nt, .T .ENUM't]),
     fun name_ attrs loc_ => ((typeSpecifier.Tenum (some (Prod.fst name_)) none attrs, loc_))⟩
  | .Prod'enumeration_constant'0 =>
    ⟨(.enumeration_constant'nt, [.T .VAR_NAME't]),
     fun cst => (cst)⟩
  | .Prod'enumerator'0 =>
    ⟨(.enumerator'nt, [.NT .enumeration_constant'nt]),
     fun cst => (((Prod.fst cst, none), Prod.snd cst))⟩
  | .Prod'enumerator'1 =>
    ⟨(.enumerator'nt, [.NT .constant_expression'nt, .T .EQ't, .NT .enumeration_constant'nt]),
     fun expr _2 cst => (((Prod.fst cst, some (Prod.fst expr)), Prod.snd cst))⟩
  | .Prod'enumerator_list'0 =>
    ⟨(.enumerator_list'nt, [.NT .enumerator'nt]),
     fun enum => ([enum])⟩
  | .Prod'enumerator_list'1 =>
    ⟨(.enumerator_list'nt, [.NT .enumerator'nt, .T .COMMA't, .NT .enumerator_list'nt]),
     fun enumst _2 enumsq => (enumst :: enumsq)⟩
  | .Prod'equality_expression'0 =>
    ⟨(.equality_expression'nt, [.NT .relational_expression'nt]),
     fun expr => (expr)⟩
  | .Prod'equality_expression'1 =>
    ⟨(.equality_expression'nt, [.NT .relational_expression'nt, .T .EQEQ't, .NT .equality_expression'nt]),
     fun expr2 _2 expr1 => ((expression.BINARY binary_operator.EQ (Prod.fst expr1) (Prod.fst expr2), Prod.snd expr1))⟩
  | .Prod'equality_expression'2 =>
    ⟨(.equality_expression'nt, [.NT .relational_expression'nt, .T .NEQ't, .NT .equality_expression'nt]),
     fun expr2 _2 expr1 => ((expression.BINARY binary_operator.NE (Prod.fst expr1) (Prod.fst expr2), Prod.snd expr1))⟩
  | .Prod'exclusive_OR_expression'0 =>
    ⟨(.exclusive_OR_expression'nt, [.NT .AND_expression'nt]),
     fun expr => (expr)⟩
  | .Prod'exclusive_OR_expression'1 =>
    ⟨(.exclusive_OR_expression'nt, [.NT .AND_expression'nt, .T .HAT't, .NT .exclusive_OR_expression'nt]),
     fun expr2 _2 expr1 => ((expression.BINARY binary_operator.XOR (Prod.fst expr1) (Prod.fst expr2), Prod.snd expr1))⟩
  | .Prod'expression'0 =>
    ⟨(.expression'nt, [.NT .assignment_expression'nt]),
     fun expr => (expr)⟩
  | .Prod'expression'1 =>
    ⟨(.expression'nt, [.NT .assignment_expression'nt, .T .COMMA't, .NT .expression'nt]),
     fun expr2 _2 expr1 => ((expression.BINARY binary_operator.COMMA (Prod.fst expr1) (Prod.fst expr2), Prod.snd expr1))⟩
  | .Prod'expression_statement'0 =>
    ⟨(.expression_statement'nt, [.T .SEMICOLON't, .NT .expression'nt]),
     fun _2 expr => (statement.COMPUTATION (Prod.fst expr) (Prod.snd expr))⟩
  | .Prod'expression_statement'1 =>
    ⟨(.expression_statement'nt, [.T .SEMICOLON't]),
     fun loc_ => (statement.NOP loc_)⟩
  | .Prod'external_declaration'0 =>
    ⟨(.external_declaration'nt, [.NT .function_definition'nt]),
     fun def_ => (def_)⟩
  | .Prod'external_declaration'1 =>
    ⟨(.external_declaration'nt, [.NT .declaration'nt]),
     fun def_ => (def_)⟩
  | .Prod'external_declaration'2 =>
    ⟨(.external_declaration'nt, [.T .PRAGMA't]),
     fun p => (definition.PRAGMA (Prod.fst p) (Prod.snd p))⟩
  | .Prod'function_definition'0 =>
    ⟨(.function_definition'nt, [.NT .compound_statement'nt, .NT .declaration_list'nt, .NT .declarator_noattrend'nt, .NT .declaration_specifiers'nt]),
     fun stmt dlist decl specs => (definition.FUNDEF (Prod.fst specs) decl (List.reverse dlist) stmt (Prod.snd specs))⟩
  | .Prod'function_definition'1 =>
    ⟨(.function_definition'nt, [.NT .compound_statement'nt, .NT .declarator'nt, .NT .declaration_specifiers'nt]),
     fun stmt decl specs => (definition.FUNDEF (Prod.fst specs) decl [] stmt (Prod.snd specs))⟩
  | .Prod'function_specifier'0 =>
    ⟨(.function_specifier'nt, [.T .INLINE't]),
     fun loc_ => ((funspec.INLINE, loc_))⟩
  | .Prod'function_specifier'1 =>
    ⟨(.function_specifier'nt, [.T .NORETURN't]),
     fun loc_ => ((funspec.NORETURN, loc_))⟩
  | .Prod'gcc_attribute'0 =>
    ⟨(.gcc_attribute'nt, []),
     (gcc_attribute.GCC_ATTR_EMPTY)⟩
  | .Prod'gcc_attribute'1 =>
    ⟨(.gcc_attribute'nt, [.NT .gcc_attribute_word'nt]),
     fun w => (gcc_attribute.GCC_ATTR_NOARGS w)⟩
  | .Prod'gcc_attribute'2 =>
    ⟨(.gcc_attribute'nt, [.T .RPAREN't, .T .LPAREN't, .NT .gcc_attribute_word'nt]),
     fun _3 _2 w => (gcc_attribute.GCC_ATTR_ARGS w [])⟩
  | .Prod'gcc_attribute'3 =>
    ⟨(.gcc_attribute'nt, [.T .RPAREN't, .NT .argument_expression_list'nt, .T .LPAREN't, .NT .gcc_attribute_word'nt]),
     fun _4 args _2 w => (gcc_attribute.GCC_ATTR_ARGS w (List.reverse args))⟩
  | .Prod'gcc_attribute_list'0 =>
    ⟨(.gcc_attribute_list'nt, [.NT .gcc_attribute'nt]),
     fun a => ([a])⟩
  | .Prod'gcc_attribute_list'1 =>
    ⟨(.gcc_attribute_list'nt, [.NT .gcc_attribute'nt, .T .COMMA't, .NT .gcc_attribute_list'nt]),
     fun t _2 q => (t :: q)⟩
  | .Prod'gcc_attribute_word'0 =>
    ⟨(.gcc_attribute_word'nt, [.T .OTHER_NAME't]),
     fun i => (gcc_attribute_word.GCC_ATTR_IDENT (Prod.fst i))⟩
  | .Prod'gcc_attribute_word'1 =>
    ⟨(.gcc_attribute_word'nt, [.T .CONST't]),
     fun _1 => (gcc_attribute_word.GCC_ATTR_CONST)⟩
  | .Prod'gcc_attribute_word'2 =>
    ⟨(.gcc_attribute_word'nt, [.T .PACKED't]),
     fun _1 => (gcc_attribute_word.GCC_ATTR_PACKED)⟩
  | .Prod'generic_assoc_list'0 =>
    ⟨(.generic_assoc_list'nt, [.NT .generic_association'nt]),
     fun a => ([a])⟩
  | .Prod'generic_assoc_list'1 =>
    ⟨(.generic_assoc_list'nt, [.NT .generic_association'nt, .T .COMMA't, .NT .generic_assoc_list'nt]),
     fun a _2 l => (a :: l)⟩
  | .Prod'generic_association'0 =>
    ⟨(.generic_association'nt, [.NT .assignment_expression'nt, .T .COLON't, .NT .type_name'nt]),
     fun expr _2 tname => ((some tname, Prod.fst expr))⟩
  | .Prod'generic_association'1 =>
    ⟨(.generic_association'nt, [.NT .assignment_expression'nt, .T .COLON't, .T .DEFAULT't]),
     fun expr _2 _1 => ((none, Prod.fst expr))⟩
  | .Prod'generic_selection'0 =>
    ⟨(.generic_selection'nt, [.T .RPAREN't, .NT .generic_assoc_list'nt, .T .COMMA't, .NT .assignment_expression'nt, .T .LPAREN't, .T .GENERIC't]),
     fun _6 alist _4 expr _2 loc_ => ((expression.GENERIC (Prod.fst expr) (List.reverse alist), loc_))⟩
  | .Prod'identifier_list'0 =>
    ⟨(.identifier_list'nt, [.T .VAR_NAME't]),
     fun id => ([Prod.fst id])⟩
  | .Prod'identifier_list'1 =>
    ⟨(.identifier_list'nt, [.T .VAR_NAME't, .T .COMMA't, .NT .identifier_list'nt]),
     fun id _2 idl => (Prod.fst id :: idl)⟩
  | .Prod'inclusive_OR_expression'0 =>
    ⟨(.inclusive_OR_expression'nt, [.NT .exclusive_OR_expression'nt]),
     fun expr => (expr)⟩
  | .Prod'inclusive_OR_expression'1 =>
    ⟨(.inclusive_OR_expression'nt, [.NT .exclusive_OR_expression'nt, .T .BAR't, .NT .inclusive_OR_expression'nt]),
     fun expr2 _2 expr1 => ((expression.BINARY binary_operator.BOR (Prod.fst expr1) (Prod.fst expr2), Prod.snd expr1))⟩
  | .Prod'init_declarator'0 =>
    ⟨(.init_declarator'nt, [.NT .declarator'nt]),
     fun name_ => (init_name.Init_name name_ init_expression.NO_INIT)⟩
  | .Prod'init_declarator'1 =>
    ⟨(.init_declarator'nt, [.NT .c_initializer'nt, .T .EQ't, .NT .declarator'nt]),
     fun init _2 name_ => (init_name.Init_name name_ init)⟩
  | .Prod'init_declarator_list'0 =>
    ⟨(.init_declarator_list'nt, [.NT .init_declarator'nt]),
     fun init => ([init])⟩
  | .Prod'init_declarator_list'1 =>
    ⟨(.init_declarator_list'nt, [.NT .init_declarator'nt, .T .COMMA't, .NT .init_declarator_list'nt]),
     fun initt _2 initq => (initt :: initq)⟩
  | .Prod'initializer_list'0 =>
    ⟨(.initializer_list'nt, [.NT .c_initializer'nt, .NT .designation'nt]),
     fun init design => ([(design, init)])⟩
  | .Prod'initializer_list'1 =>
    ⟨(.initializer_list'nt, [.NT .c_initializer'nt]),
     fun init => ([([], init)])⟩
  | .Prod'initializer_list'2 =>
    ⟨(.initializer_list'nt, [.NT .c_initializer'nt, .NT .designation'nt, .T .COMMA't, .NT .initializer_list'nt]),
     fun init design _2 initq => ((design, init) :: initq)⟩
  | .Prod'initializer_list'3 =>
    ⟨(.initializer_list'nt, [.NT .c_initializer'nt, .T .COMMA't, .NT .initializer_list'nt]),
     fun init _2 initq => (([], init) :: initq)⟩
  | .Prod'iteration_statement_statement_dangerous_'0 =>
    ⟨(.iteration_statement_statement_dangerous_'nt, [.NT .statement_dangerous'nt, .T .RPAREN't, .NT .expression'nt, .T .LPAREN't, .T .WHILE't]),
     fun stmt _4 expr _2 loc_ => (statement.WHILE (Prod.fst expr) stmt loc_)⟩
  | .Prod'iteration_statement_statement_dangerous_'1 =>
    ⟨(.iteration_statement_statement_dangerous_'nt, [.T .SEMICOLON't, .T .RPAREN't, .NT .expression'nt, .T .LPAREN't, .T .WHILE't, .NT .statement_dangerous'nt, .T .DO't]),
     fun _7 _6 expr _4 _3 stmt loc_ => (statement.DOWHILE (Prod.fst expr) stmt loc_)⟩
  | .Prod'iteration_statement_statement_dangerous_'2 =>
    ⟨(.iteration_statement_statement_dangerous_'nt, [.NT .statement_dangerous'nt, .T .RPAREN't, .NT .expression'nt, .T .SEMICOLON't, .NT .expression'nt, .T .SEMICOLON't, .NT .expression'nt, .T .LPAREN't, .T .FOR't]),
     fun stmt _8 expr3 _6 expr2 _4 expr1 _2 loc_ => (statement.FOR (some (for_clause.FC_EXP (Prod.fst expr1))) (some (Prod.fst expr2)) (some (Prod.fst expr3)) stmt loc_)⟩
  | .Prod'iteration_statement_statement_dangerous_'3 =>
    ⟨(.iteration_statement_statement_dangerous_'nt, [.NT .statement_dangerous'nt, .T .RPAREN't, .NT .expression'nt, .T .SEMICOLON't, .NT .expression'nt, .NT .declaration'nt, .T .LPAREN't, .T .FOR't]),
     fun stmt _7 expr3 _5 expr2 decl1 _2 loc_ => (statement.FOR (some (for_clause.FC_DECL decl1)) (some (Prod.fst expr2)) (some (Prod.fst expr3)) stmt loc_)⟩
  | .Prod'iteration_statement_statement_dangerous_'4 =>
    ⟨(.iteration_statement_statement_dangerous_'nt, [.NT .statement_dangerous'nt, .T .RPAREN't, .NT .expression'nt, .T .SEMICOLON't, .NT .expression'nt, .T .SEMICOLON't, .T .LPAREN't, .T .FOR't]),
     fun stmt _7 expr3 _5 expr2 _3 _2 loc_ => (statement.FOR none (some (Prod.fst expr2)) (some (Prod.fst expr3)) stmt loc_)⟩
  | .Prod'iteration_statement_statement_dangerous_'5 =>
    ⟨(.iteration_statement_statement_dangerous_'nt, [.NT .statement_dangerous'nt, .T .RPAREN't, .NT .expression'nt, .T .SEMICOLON't, .T .SEMICOLON't, .NT .expression'nt, .T .LPAREN't, .T .FOR't]),
     fun stmt _7 expr3 _5 _4 expr1 _2 loc_ => (statement.FOR (some (for_clause.FC_EXP (Prod.fst expr1))) none (some (Prod.fst expr3)) stmt loc_)⟩
  | .Prod'iteration_statement_statement_dangerous_'6 =>
    ⟨(.iteration_statement_statement_dangerous_'nt, [.NT .statement_dangerous'nt, .T .RPAREN't, .NT .expression'nt, .T .SEMICOLON't, .NT .declaration'nt, .T .LPAREN't, .T .FOR't]),
     fun stmt _6 expr3 _4 decl1 _2 loc_ => (statement.FOR (some (for_clause.FC_DECL decl1)) none (some (Prod.fst expr3)) stmt loc_)⟩
  | .Prod'iteration_statement_statement_dangerous_'7 =>
    ⟨(.iteration_statement_statement_dangerous_'nt, [.NT .statement_dangerous'nt, .T .RPAREN't, .NT .expression'nt, .T .SEMICOLON't, .T .SEMICOLON't, .T .LPAREN't, .T .FOR't]),
     fun stmt _6 expr3 _4 _3 _2 loc_ => (statement.FOR none none (some (Prod.fst expr3)) stmt loc_)⟩
  | .Prod'iteration_statement_statement_dangerous_'8 =>
    ⟨(.iteration_statement_statement_dangerous_'nt, [.NT .statement_dangerous'nt, .T .RPAREN't, .T .SEMICOLON't, .NT .expression'nt, .T .SEMICOLON't, .NT .expression'nt, .T .LPAREN't, .T .FOR't]),
     fun stmt _7 _6 expr2 _4 expr1 _2 loc_ => (statement.FOR (some (for_clause.FC_EXP (Prod.fst expr1))) (some (Prod.fst expr2)) none stmt loc_)⟩
  | .Prod'iteration_statement_statement_dangerous_'9 =>
    ⟨(.iteration_statement_statement_dangerous_'nt, [.NT .statement_dangerous'nt, .T .RPAREN't, .T .SEMICOLON't, .NT .expression'nt, .NT .declaration'nt, .T .LPAREN't, .T .FOR't]),
     fun stmt _6 _5 expr2 decl1 _2 loc_ => (statement.FOR (some (for_clause.FC_DECL decl1)) (some (Prod.fst expr2)) none stmt loc_)⟩
  | .Prod'iteration_statement_statement_dangerous_'10 =>
    ⟨(.iteration_statement_statement_dangerous_'nt, [.NT .statement_dangerous'nt, .T .RPAREN't, .T .SEMICOLON't, .NT .expression'nt, .T .SEMICOLON't, .T .LPAREN't, .T .FOR't]),
     fun stmt _6 _5 expr2 _3 _2 loc_ => (statement.FOR none (some (Prod.fst expr2)) none stmt loc_)⟩
  | .Prod'iteration_statement_statement_dangerous_'11 =>
    ⟨(.iteration_statement_statement_dangerous_'nt, [.NT .statement_dangerous'nt, .T .RPAREN't, .T .SEMICOLON't, .T .SEMICOLON't, .NT .expression'nt, .T .LPAREN't, .T .FOR't]),
     fun stmt _6 _5 _4 expr1 _2 loc_ => (statement.FOR (some (for_clause.FC_EXP (Prod.fst expr1))) none none stmt loc_)⟩
  | .Prod'iteration_statement_statement_dangerous_'12 =>
    ⟨(.iteration_statement_statement_dangerous_'nt, [.NT .statement_dangerous'nt, .T .RPAREN't, .T .SEMICOLON't, .NT .declaration'nt, .T .LPAREN't, .T .FOR't]),
     fun stmt _5 _4 decl1 _2 loc_ => (statement.FOR (some (for_clause.FC_DECL decl1)) none none stmt loc_)⟩
  | .Prod'iteration_statement_statement_dangerous_'13 =>
    ⟨(.iteration_statement_statement_dangerous_'nt, [.NT .statement_dangerous'nt, .T .RPAREN't, .T .SEMICOLON't, .T .SEMICOLON't, .T .LPAREN't, .T .FOR't]),
     fun stmt _5 _4 _3 _2 loc_ => (statement.FOR none none none stmt loc_)⟩
  | .Prod'iteration_statement_statement_safe_'0 =>
    ⟨(.iteration_statement_statement_safe_'nt, [.NT .statement_safe'nt, .T .RPAREN't, .NT .expression'nt, .T .LPAREN't, .T .WHILE't]),
     fun stmt _4 expr _2 loc_ => (statement.WHILE (Prod.fst expr) stmt loc_)⟩
  | .Prod'iteration_statement_statement_safe_'1 =>
    ⟨(.iteration_statement_statement_safe_'nt, [.T .SEMICOLON't, .T .RPAREN't, .NT .expression'nt, .T .LPAREN't, .T .WHILE't, .NT .statement_dangerous'nt, .T .DO't]),
     fun _7 _6 expr _4 _3 stmt loc_ => (statement.DOWHILE (Prod.fst expr) stmt loc_)⟩
  | .Prod'iteration_statement_statement_safe_'2 =>
    ⟨(.iteration_statement_statement_safe_'nt, [.NT .statement_safe'nt, .T .RPAREN't, .NT .expression'nt, .T .SEMICOLON't, .NT .expression'nt, .T .SEMICOLON't, .NT .expression'nt, .T .LPAREN't, .T .FOR't]),
     fun stmt _8 expr3 _6 expr2 _4 expr1 _2 loc_ => (statement.FOR (some (for_clause.FC_EXP (Prod.fst expr1))) (some (Prod.fst expr2)) (some (Prod.fst expr3)) stmt loc_)⟩
  | .Prod'iteration_statement_statement_safe_'3 =>
    ⟨(.iteration_statement_statement_safe_'nt, [.NT .statement_safe'nt, .T .RPAREN't, .NT .expression'nt, .T .SEMICOLON't, .NT .expression'nt, .NT .declaration'nt, .T .LPAREN't, .T .FOR't]),
     fun stmt _7 expr3 _5 expr2 decl1 _2 loc_ => (statement.FOR (some (for_clause.FC_DECL decl1)) (some (Prod.fst expr2)) (some (Prod.fst expr3)) stmt loc_)⟩
  | .Prod'iteration_statement_statement_safe_'4 =>
    ⟨(.iteration_statement_statement_safe_'nt, [.NT .statement_safe'nt, .T .RPAREN't, .NT .expression'nt, .T .SEMICOLON't, .NT .expression'nt, .T .SEMICOLON't, .T .LPAREN't, .T .FOR't]),
     fun stmt _7 expr3 _5 expr2 _3 _2 loc_ => (statement.FOR none (some (Prod.fst expr2)) (some (Prod.fst expr3)) stmt loc_)⟩
  | .Prod'iteration_statement_statement_safe_'5 =>
    ⟨(.iteration_statement_statement_safe_'nt, [.NT .statement_safe'nt, .T .RPAREN't, .NT .expression'nt, .T .SEMICOLON't, .T .SEMICOLON't, .NT .expression'nt, .T .LPAREN't, .T .FOR't]),
     fun stmt _7 expr3 _5 _4 expr1 _2 loc_ => (statement.FOR (some (for_clause.FC_EXP (Prod.fst expr1))) none (some (Prod.fst expr3)) stmt loc_)⟩
  | .Prod'iteration_statement_statement_safe_'6 =>
    ⟨(.iteration_statement_statement_safe_'nt, [.NT .statement_safe'nt, .T .RPAREN't, .NT .expression'nt, .T .SEMICOLON't, .NT .declaration'nt, .T .LPAREN't, .T .FOR't]),
     fun stmt _6 expr3 _4 decl1 _2 loc_ => (statement.FOR (some (for_clause.FC_DECL decl1)) none (some (Prod.fst expr3)) stmt loc_)⟩
  | .Prod'iteration_statement_statement_safe_'7 =>
    ⟨(.iteration_statement_statement_safe_'nt, [.NT .statement_safe'nt, .T .RPAREN't, .NT .expression'nt, .T .SEMICOLON't, .T .SEMICOLON't, .T .LPAREN't, .T .FOR't]),
     fun stmt _6 expr3 _4 _3 _2 loc_ => (statement.FOR none none (some (Prod.fst expr3)) stmt loc_)⟩
  | .Prod'iteration_statement_statement_safe_'8 =>
    ⟨(.iteration_statement_statement_safe_'nt, [.NT .statement_safe'nt, .T .RPAREN't, .T .SEMICOLON't, .NT .expression'nt, .T .SEMICOLON't, .NT .expression'nt, .T .LPAREN't, .T .FOR't]),
     fun stmt _7 _6 expr2 _4 expr1 _2 loc_ => (statement.FOR (some (for_clause.FC_EXP (Prod.fst expr1))) (some (Prod.fst expr2)) none stmt loc_)⟩
  | .Prod'iteration_statement_statement_safe_'9 =>
    ⟨(.iteration_statement_statement_safe_'nt, [.NT .statement_safe'nt, .T .RPAREN't, .T .SEMICOLON't, .NT .expression'nt, .NT .declaration'nt, .T .LPAREN't, .T .FOR't]),
     fun stmt _6 _5 expr2 decl1 _2 loc_ => (statement.FOR (some (for_clause.FC_DECL decl1)) (some (Prod.fst expr2)) none stmt loc_)⟩
  | .Prod'iteration_statement_statement_safe_'10 =>
    ⟨(.iteration_statement_statement_safe_'nt, [.NT .statement_safe'nt, .T .RPAREN't, .T .SEMICOLON't, .NT .expression'nt, .T .SEMICOLON't, .T .LPAREN't, .T .FOR't]),
     fun stmt _6 _5 expr2 _3 _2 loc_ => (statement.FOR none (some (Prod.fst expr2)) none stmt loc_)⟩
  | .Prod'iteration_statement_statement_safe_'11 =>
    ⟨(.iteration_statement_statement_safe_'nt, [.NT .statement_safe'nt, .T .RPAREN't, .T .SEMICOLON't, .T .SEMICOLON't, .NT .expression'nt, .T .LPAREN't, .T .FOR't]),
     fun stmt _6 _5 _4 expr1 _2 loc_ => (statement.FOR (some (for_clause.FC_EXP (Prod.fst expr1))) none none stmt loc_)⟩
  | .Prod'iteration_statement_statement_safe_'12 =>
    ⟨(.iteration_statement_statement_safe_'nt, [.NT .statement_safe'nt, .T .RPAREN't, .T .SEMICOLON't, .NT .declaration'nt, .T .LPAREN't, .T .FOR't]),
     fun stmt _5 _4 decl1 _2 loc_ => (statement.FOR (some (for_clause.FC_DECL decl1)) none none stmt loc_)⟩
  | .Prod'iteration_statement_statement_safe_'13 =>
    ⟨(.iteration_statement_statement_safe_'nt, [.NT .statement_safe'nt, .T .RPAREN't, .T .SEMICOLON't, .T .SEMICOLON't, .T .LPAREN't, .T .FOR't]),
     fun stmt _5 _4 _3 _2 loc_ => (statement.FOR none none none stmt loc_)⟩
  | .Prod'jump_statement'0 =>
    ⟨(.jump_statement'nt, [.T .SEMICOLON't, .T .OTHER_NAME't, .T .GOTO't]),
     fun _3 id loc_ => (statement.GOTO (Prod.fst id) loc_)⟩
  | .Prod'jump_statement'1 =>
    ⟨(.jump_statement'nt, [.T .SEMICOLON't, .T .CONTINUE't]),
     fun _2 loc_ => (statement.CONTINUE loc_)⟩
  | .Prod'jump_statement'2 =>
    ⟨(.jump_statement'nt, [.T .SEMICOLON't, .T .BREAK't]),
     fun _2 loc_ => (statement.BREAK loc_)⟩
  | .Prod'jump_statement'3 =>
    ⟨(.jump_statement'nt, [.T .SEMICOLON't, .NT .expression'nt, .T .RETURN't]),
     fun _3 expr loc_ => (statement.RETURN (some (Prod.fst expr)) loc_)⟩
  | .Prod'jump_statement'4 =>
    ⟨(.jump_statement'nt, [.T .SEMICOLON't, .T .RETURN't]),
     fun _2 loc_ => (statement.RETURN none loc_)⟩
  | .Prod'labeled_statement_statement_dangerous_'0 =>
    ⟨(.labeled_statement_statement_dangerous_'nt, [.NT .statement_dangerous'nt, .T .COLON't, .T .OTHER_NAME't]),
     fun stmt _2 lbl => (statement.LABEL (Prod.fst lbl) stmt (Prod.snd lbl))⟩
  | .Prod'labeled_statement_statement_dangerous_'1 =>
    ⟨(.labeled_statement_statement_dangerous_'nt, [.NT .statement_dangerous'nt, .T .COLON't, .NT .constant_expression'nt, .T .CASE't]),
     fun stmt _3 expr loc_ => (statement.CASE (Prod.fst expr) stmt loc_)⟩
  | .Prod'labeled_statement_statement_dangerous_'2 =>
    ⟨(.labeled_statement_statement_dangerous_'nt, [.NT .statement_dangerous'nt, .T .COLON't, .T .DEFAULT't]),
     fun stmt _2 loc_ => (statement.DEFAULT stmt loc_)⟩
  | .Prod'labeled_statement_statement_safe_'0 =>
    ⟨(.labeled_statement_statement_safe_'nt, [.NT .statement_safe'nt, .T .COLON't, .T .OTHER_NAME't]),
     fun stmt _2 lbl => (statement.LABEL (Prod.fst lbl) stmt (Prod.snd lbl))⟩
  | .Prod'labeled_statement_statement_safe_'1 =>
    ⟨(.labeled_statement_statement_safe_'nt, [.NT .statement_safe'nt, .T .COLON't, .NT .constant_expression'nt, .T .CASE't]),
     fun stmt _3 expr loc_ => (statement.CASE (Prod.fst expr) stmt loc_)⟩
  | .Prod'labeled_statement_statement_safe_'2 =>
    ⟨(.labeled_statement_statement_safe_'nt, [.NT .statement_safe'nt, .T .COLON't, .T .DEFAULT't]),
     fun stmt _2 loc_ => (statement.DEFAULT stmt loc_)⟩
  | .Prod'logical_AND_expression'0 =>
    ⟨(.logical_AND_expression'nt, [.NT .inclusive_OR_expression'nt]),
     fun expr => (expr)⟩
  | .Prod'logical_AND_expression'1 =>
    ⟨(.logical_AND_expression'nt, [.NT .inclusive_OR_expression'nt, .T .ANDAND't, .NT .logical_AND_expression'nt]),
     fun expr2 _2 expr1 => ((expression.BINARY binary_operator.AND (Prod.fst expr1) (Prod.fst expr2), Prod.snd expr1))⟩
  | .Prod'logical_OR_expression'0 =>
    ⟨(.logical_OR_expression'nt, [.NT .logical_AND_expression'nt]),
     fun expr => (expr)⟩
  | .Prod'logical_OR_expression'1 =>
    ⟨(.logical_OR_expression'nt, [.NT .logical_AND_expression'nt, .T .BARBAR't, .NT .logical_OR_expression'nt]),
     fun expr2 _2 expr1 => ((expression.BINARY binary_operator.OR (Prod.fst expr1) (Prod.fst expr2), Prod.snd expr1))⟩
  | .Prod'multiplicative_expression'0 =>
    ⟨(.multiplicative_expression'nt, [.NT .cast_expression'nt]),
     fun expr => (expr)⟩
  | .Prod'multiplicative_expression'1 =>
    ⟨(.multiplicative_expression'nt, [.NT .cast_expression'nt, .T .STAR't, .NT .multiplicative_expression'nt]),
     fun expr2 _2 expr1 => ((expression.BINARY binary_operator.MUL (Prod.fst expr1) (Prod.fst expr2), Prod.snd expr1))⟩
  | .Prod'multiplicative_expression'2 =>
    ⟨(.multiplicative_expression'nt, [.NT .cast_expression'nt, .T .SLASH't, .NT .multiplicative_expression'nt]),
     fun expr2 _2 expr1 => ((expression.BINARY binary_operator.DIV (Prod.fst expr1) (Prod.fst expr2), Prod.snd expr1))⟩
  | .Prod'multiplicative_expression'3 =>
    ⟨(.multiplicative_expression'nt, [.NT .cast_expression'nt, .T .PERCENT't, .NT .multiplicative_expression'nt]),
     fun expr2 _2 expr1 => ((expression.BINARY binary_operator.MOD (Prod.fst expr1) (Prod.fst expr2), Prod.snd expr1))⟩
  | .Prod'parameter_declaration'0 =>
    ⟨(.parameter_declaration'nt, [.NT .declarator'nt, .NT .declaration_specifiers'nt]),
     fun decl specs => (match decl with | name.Name name_ typ attr _ => parameter.PARAM (Prod.fst specs) (some name_) typ attr (Prod.snd specs))⟩
  | .Prod'parameter_declaration'1 =>
    ⟨(.parameter_declaration'nt, [.NT .abstract_declarator'nt, .NT .declaration_specifiers'nt]),
     fun decl specs => (parameter.PARAM (Prod.fst specs) none decl [] (Prod.snd specs))⟩
  | .Prod'parameter_declaration'2 =>
    ⟨(.parameter_declaration'nt, [.NT .declaration_specifiers'nt]),
     fun specs => (parameter.PARAM (Prod.fst specs) none decl_type.JUSTBASE [] (Prod.snd specs))⟩
  | .Prod'parameter_list'0 =>
    ⟨(.parameter_list'nt, [.NT .parameter_declaration'nt]),
     fun param => ([param])⟩
  | .Prod'parameter_list'1 =>
    ⟨(.parameter_list'nt, [.NT .parameter_declaration'nt, .T .COMMA't, .NT .parameter_list'nt]),
     fun paramt _2 paramq => (paramt :: paramq)⟩
  | .Prod'parameter_type_list'0 =>
    ⟨(.parameter_type_list'nt, [.NT .parameter_list'nt]),
     fun lst => ((List.reverse lst, false))⟩
  | .Prod'parameter_type_list'1 =>
    ⟨(.parameter_type_list'nt, [.T .ELLIPSIS't, .T .COMMA't, .NT .parameter_list'nt]),
     fun _3 _2 lst => ((List.reverse lst, true))⟩
  | .Prod'pointer'0 =>
    ⟨(.pointer'nt, [.T .STAR't]),
     fun loc_ => ((fun typ => decl_type.PTR [] typ, loc_))⟩
  | .Prod'pointer'1 =>
    ⟨(.pointer'nt, [.NT .type_qualifier_list'nt, .T .STAR't]),
     fun quallst loc_ => ((fun typ => decl_type.PTR (List.reverse quallst) typ, loc_))⟩
  | .Prod'pointer'2 =>
    ⟨(.pointer'nt, [.NT .pointer'nt, .T .STAR't]),
     fun pt loc_ => ((fun typ => decl_type.PTR [] ((Prod.fst pt) typ), loc_))⟩
  | .Prod'pointer'3 =>
    ⟨(.pointer'nt, [.NT .pointer'nt, .NT .type_qualifier_list'nt, .T .STAR't]),
     fun pt quallst loc_ => ((fun typ => decl_type.PTR (List.reverse quallst) ((Prod.fst pt) typ), loc_))⟩
  | .Prod'postfix_expression'0 =>
    ⟨(.postfix_expression'nt, [.NT .primary_expression'nt]),
     fun expr => (expr)⟩
  | .Prod'postfix_expression'1 =>
    ⟨(.postfix_expression'nt, [.T .RBRACK't, .NT .expression'nt, .T .LBRACK't, .NT .postfix_expression'nt]),
     fun _4 index _2 expr => ((expression.INDEX (Prod.fst expr) (Prod.fst index), Prod.snd expr))⟩
  | .Prod'postfix_expression'2 =>
    ⟨(.postfix_expression'nt, [.T .RPAREN't, .NT .argument_expression_list'nt, .T .LPAREN't, .NT .postfix_expression'nt]),
     fun _4 args _2 expr => ((expression.CALL (Prod.fst expr) (List.reverse args), Prod.snd expr))⟩
  | .Prod'postfix_expression'3 =>
    ⟨(.postfix_expression'nt, [.T .RPAREN't, .T .LPAREN't, .NT .postfix_expression'nt]),
     fun _3 _2 expr => ((expression.CALL (Prod.fst expr) [], Prod.snd expr))⟩
  | .Prod'postfix_expression'4 =>
    ⟨(.postfix_expression'nt, [.T .RPAREN't, .NT .type_name'nt, .T .COMMA't, .NT .assignment_expression'nt, .T .LPAREN't, .T .BUILTIN_VA_ARG't]),
     fun _6 ty _4 expr _2 loc_ => ((expression.BUILTIN_VA_ARG (Prod.fst expr) ty, loc_))⟩
  | .Prod'postfix_expression'5 =>
    ⟨(.postfix_expression'nt, [.T .OTHER_NAME't, .T .DOT't, .NT .postfix_expression'nt]),
     fun mem _2 expr => ((expression.MEMBEROF (Prod.fst expr) (Prod.fst mem), Prod.snd expr))⟩
  | .Prod'postfix_expression'6 =>
    ⟨(.postfix_expression'nt, [.T .OTHER_NAME't, .T .PTR't, .NT .postfix_expression'nt]),
     fun mem _2 expr => ((expression.MEMBEROFPTR (Prod.fst expr) (Prod.fst mem), Prod.snd expr))⟩
  | .Prod'postfix_expression'7 =>
    ⟨(.postfix_expression'nt, [.T .INC't, .NT .postfix_expression'nt]),
     fun _2 expr => ((expression.UNARY unary_operator.POSINCR (Prod.fst expr), Prod.snd expr))⟩
  | .Prod'postfix_expression'8 =>
    ⟨(.postfix_expression'nt, [.T .DEC't, .NT .postfix_expression'nt]),
     fun _2 expr => ((expression.UNARY unary_operator.POSDECR (Prod.fst expr), Prod.snd expr))⟩
  | .Prod'postfix_expression'9 =>
    ⟨(.postfix_expression'nt, [.T .RBRACE't, .NT .initializer_list'nt, .T .LBRACE't, .T .RPAREN't, .NT .type_name'nt, .T .LPAREN't]),
     fun _6 init _4 _3 typ loc_ => ((expression.CAST typ (init_expression.COMPOUND_INIT (List.reverse init)), loc_))⟩
  | .Prod'postfix_expression'10 =>
    ⟨(.postfix_expression'nt, [.T .RBRACE't, .T .COMMA't, .NT .initializer_list'nt, .T .LBRACE't, .T .RPAREN't, .NT .type_name'nt, .T .LPAREN't]),
     fun _7 _6 init _4 _3 typ loc_ => ((expression.CAST typ (init_expression.COMPOUND_INIT (List.reverse init)), loc_))⟩
  | .Prod'postfix_expression'11 =>
    ⟨(.postfix_expression'nt, [.T .RPAREN't, .NT .designator_list'nt, .T .OTHER_NAME't, .T .COMMA't, .NT .type_name'nt, .T .LPAREN't, .T .BUILTIN_OFFSETOF't]),
     fun _7 mems id _4 typ _2 loc_ => ((expression.BUILTIN_OFFSETOF typ ((initwhat.INFIELD_INIT (Prod.fst id)) :: (List.reverse mems)), loc_))⟩
  | .Prod'postfix_expression'12 =>
    ⟨(.postfix_expression'nt, [.T .RPAREN't, .T .OTHER_NAME't, .T .COMMA't, .NT .type_name'nt, .T .LPAREN't, .T .BUILTIN_OFFSETOF't]),
     fun _6 mem _4 typ _2 loc_ => ((expression.BUILTIN_OFFSETOF typ [initwhat.INFIELD_INIT (Prod.fst mem)], loc_))⟩
  | .Prod'primary_expression'0 =>
    ⟨(.primary_expression'nt, [.T .VAR_NAME't]),
     fun var => ((expression.VARIABLE (Prod.fst var), Prod.snd var))⟩
  | .Prod'primary_expression'1 =>
    ⟨(.primary_expression'nt, [.T .CONSTANT't]),
     fun cst => ((expression.CONSTANT (Prod.fst cst), Prod.snd cst))⟩
  | .Prod'primary_expression'2 =>
    ⟨(.primary_expression'nt, [.T .STRING_LITERAL't]),
     fun str => (match str with | ((enc, chars), loc_) => (expression.CONSTANT (constant.CONST_STRING enc chars), loc_))⟩
  | .Prod'primary_expression'3 =>
    ⟨(.primary_expression'nt, [.T .RPAREN't, .NT .expression'nt, .T .LPAREN't]),
     fun _3 expr loc_ => ((Prod.fst expr, loc_))⟩
  | .Prod'primary_expression'4 =>
    ⟨(.primary_expression'nt, [.NT .generic_selection'nt]),
     fun sel => (sel)⟩
  | .Prod'relational_expression'0 =>
    ⟨(.relational_expression'nt, [.NT .shift_expression'nt]),
     fun expr => (expr)⟩
  | .Prod'relational_expression'1 =>
    ⟨(.relational_expression'nt, [.NT .shift_expression'nt, .T .LT't, .NT .relational_expression'nt]),
     fun expr2 _2 expr1 => ((expression.BINARY binary_operator.LT (Prod.fst expr1) (Prod.fst expr2), Prod.snd expr1))⟩
  | .Prod'relational_expression'2 =>
    ⟨(.relational_expression'nt, [.NT .shift_expression'nt, .T .GT't, .NT .relational_expression'nt]),
     fun expr2 _2 expr1 => ((expression.BINARY binary_operator.GT (Prod.fst expr1) (Prod.fst expr2), Prod.snd expr1))⟩
  | .Prod'relational_expression'3 =>
    ⟨(.relational_expression'nt, [.NT .shift_expression'nt, .T .LEQ't, .NT .relational_expression'nt]),
     fun expr2 _2 expr1 => ((expression.BINARY binary_operator.LE (Prod.fst expr1) (Prod.fst expr2), Prod.snd expr1))⟩
  | .Prod'relational_expression'4 =>
    ⟨(.relational_expression'nt, [.NT .shift_expression'nt, .T .GEQ't, .NT .relational_expression'nt]),
     fun expr2 _2 expr1 => ((expression.BINARY binary_operator.GE (Prod.fst expr1) (Prod.fst expr2), Prod.snd expr1))⟩
  | .Prod'selection_statement_dangerous'0 =>
    ⟨(.selection_statement_dangerous'nt, [.NT .statement_dangerous'nt, .T .RPAREN't, .NT .expression'nt, .T .LPAREN't, .T .IF_'t]),
     fun stmt _4 expr _2 loc_ => (statement.If (Prod.fst expr) stmt none loc_)⟩
  | .Prod'selection_statement_dangerous'1 =>
    ⟨(.selection_statement_dangerous'nt, [.NT .statement_dangerous'nt, .T .ELSE't, .NT .statement_safe'nt, .T .RPAREN't, .NT .expression'nt, .T .LPAREN't, .T .IF_'t]),
     fun stmt2 _6 stmt1 _4 expr _2 loc_ => (statement.If (Prod.fst expr) stmt1 (some stmt2) loc_)⟩
  | .Prod'selection_statement_dangerous'2 =>
    ⟨(.selection_statement_dangerous'nt, [.NT .statement_dangerous'nt, .T .RPAREN't, .NT .expression'nt, .T .LPAREN't, .T .SWITCH't]),
     fun stmt _4 expr _2 loc_ => (statement.SWITCH (Prod.fst expr) stmt loc_)⟩
  | .Prod'selection_statement_safe'0 =>
    ⟨(.selection_statement_safe'nt, [.NT .statement_safe'nt, .T .ELSE't, .NT .statement_safe'nt, .T .RPAREN't, .NT .expression'nt, .T .LPAREN't, .T .IF_'t]),
     fun stmt2 _6 stmt1 _4 expr _2 loc_ => (statement.If (Prod.fst expr) stmt1 (some stmt2) loc_)⟩
  | .Prod'selection_statement_safe'1 =>
    ⟨(.selection_statement_safe'nt, [.NT .statement_safe'nt, .T .RPAREN't, .NT .expression'nt, .T .LPAREN't, .T .SWITCH't]),
     fun stmt _4 expr _2 loc_ => (statement.SWITCH (Prod.fst expr) stmt loc_)⟩
  | .Prod'shift_expression'0 =>
    ⟨(.shift_expression'nt, [.NT .additive_expression'nt]),
     fun expr => (expr)⟩
  | .Prod'shift_expression'1 =>
    ⟨(.shift_expression'nt, [.NT .additive_expression'nt, .T .LEFT't, .NT .shift_expression'nt]),
     fun expr2 _2 expr1 => ((expression.BINARY binary_operator.SHL (Prod.fst expr1) (Prod.fst expr2), Prod.snd expr1))⟩
  | .Prod'shift_expression'2 =>
    ⟨(.shift_expression'nt, [.NT .additive_expression'nt, .T .RIGHT't, .NT .shift_expression'nt]),
     fun expr2 _2 expr1 => ((expression.BINARY binary_operator.SHR (Prod.fst expr1) (Prod.fst expr2), Prod.snd expr1))⟩
  | .Prod'specifier_qualifier_list'0 =>
    ⟨(.specifier_qualifier_list'nt, [.NT .specifier_qualifier_list'nt, .NT .type_specifier'nt]),
     fun rest typ => ((spec_elem.SpecType (Prod.fst typ) :: Prod.fst rest, Prod.snd typ))⟩
  | .Prod'specifier_qualifier_list'1 =>
    ⟨(.specifier_qualifier_list'nt, [.NT .type_specifier'nt]),
     fun typ => (([spec_elem.SpecType (Prod.fst typ)], Prod.snd typ))⟩
  | .Prod'specifier_qualifier_list'2 =>
    ⟨(.specifier_qualifier_list'nt, [.NT .specifier_qualifier_list'nt, .NT .type_qualifier'nt]),
     fun rest qual => ((spec_elem.SpecCV (Prod.fst qual) :: Prod.fst rest, Prod.snd qual))⟩
  | .Prod'specifier_qualifier_list'3 =>
    ⟨(.specifier_qualifier_list'nt, [.NT .type_qualifier'nt]),
     fun qual => (([spec_elem.SpecCV (Prod.fst qual)], Prod.snd qual))⟩
  | .Prod'statement_dangerous'0 =>
    ⟨(.statement_dangerous'nt, [.NT .labeled_statement_statement_dangerous_'nt]),
     fun stmt => (stmt)⟩
  | .Prod'statement_dangerous'1 =>
    ⟨(.statement_dangerous'nt, [.NT .compound_statement'nt]),
     fun stmt => (stmt)⟩
  | .Prod'statement_dangerous'2 =>
    ⟨(.statement_dangerous'nt, [.NT .expression_statement'nt]),
     fun stmt => (stmt)⟩
  | .Prod'statement_dangerous'3 =>
    ⟨(.statement_dangerous'nt, [.NT .selection_statement_dangerous'nt]),
     fun stmt => (stmt)⟩
  | .Prod'statement_dangerous'4 =>
    ⟨(.statement_dangerous'nt, [.NT .iteration_statement_statement_dangerous_'nt]),
     fun stmt => (stmt)⟩
  | .Prod'statement_dangerous'5 =>
    ⟨(.statement_dangerous'nt, [.NT .jump_statement'nt]),
     fun stmt => (stmt)⟩
  | .Prod'statement_dangerous'6 =>
    ⟨(.statement_dangerous'nt, [.NT .asm_statement'nt]),
     fun stmt => (stmt)⟩
  | .Prod'statement_safe'0 =>
    ⟨(.statement_safe'nt, [.NT .labeled_statement_statement_safe_'nt]),
     fun stmt => (stmt)⟩
  | .Prod'statement_safe'1 =>
    ⟨(.statement_safe'nt, [.NT .compound_statement'nt]),
     fun stmt => (stmt)⟩
  | .Prod'statement_safe'2 =>
    ⟨(.statement_safe'nt, [.NT .expression_statement'nt]),
     fun stmt => (stmt)⟩
  | .Prod'statement_safe'3 =>
    ⟨(.statement_safe'nt, [.NT .selection_statement_safe'nt]),
     fun stmt => (stmt)⟩
  | .Prod'statement_safe'4 =>
    ⟨(.statement_safe'nt, [.NT .iteration_statement_statement_safe_'nt]),
     fun stmt => (stmt)⟩
  | .Prod'statement_safe'5 =>
    ⟨(.statement_safe'nt, [.NT .jump_statement'nt]),
     fun stmt => (stmt)⟩
  | .Prod'statement_safe'6 =>
    ⟨(.statement_safe'nt, [.NT .asm_statement'nt]),
     fun stmt => (stmt)⟩
  | .Prod'static_assert_declaration'0 =>
    ⟨(.static_assert_declaration'nt, [.T .SEMICOLON't, .T .RPAREN't, .T .STRING_LITERAL't, .T .COMMA't, .NT .constant_expression'nt, .T .LPAREN't, .T .STATIC_ASSERT't]),
     fun _7 _6 str _4 expr _2 loc_ => (match str with | ((enc, chars), locs) => ((expr, (constant.CONST_STRING enc chars, locs)), loc_))⟩
  | .Prod'storage_class_specifier'0 =>
    ⟨(.storage_class_specifier'nt, [.T .TYPEDEF't]),
     fun loc_ => ((storage.TYPEDEF, loc_))⟩
  | .Prod'storage_class_specifier'1 =>
    ⟨(.storage_class_specifier'nt, [.T .EXTERN't]),
     fun loc_ => ((storage.EXTERN, loc_))⟩
  | .Prod'storage_class_specifier'2 =>
    ⟨(.storage_class_specifier'nt, [.T .STATIC't]),
     fun loc_ => ((storage.STATIC, loc_))⟩
  | .Prod'storage_class_specifier'3 =>
    ⟨(.storage_class_specifier'nt, [.T .AUTO't]),
     fun loc_ => ((storage.AUTO, loc_))⟩
  | .Prod'storage_class_specifier'4 =>
    ⟨(.storage_class_specifier'nt, [.T .REGISTER't]),
     fun loc_ => ((storage.REGISTER, loc_))⟩
  | .Prod'struct_declaration'0 =>
    ⟨(.struct_declaration'nt, [.T .SEMICOLON't, .NT .struct_declarator_list'nt, .NT .specifier_qualifier_list'nt]),
     fun _3 decls decspec => (field_group.Field_group (Prod.fst decspec) (List.reverse decls) (Prod.snd decspec))⟩
  | .Prod'struct_declaration'1 =>
    ⟨(.struct_declaration'nt, [.T .SEMICOLON't, .NT .specifier_qualifier_list'nt]),
     fun _2 decspec => (field_group.Field_group (Prod.fst decspec) [(none, none)] (Prod.snd decspec))⟩
  | .Prod'struct_declaration'2 =>
    ⟨(.struct_declaration'nt, [.NT .static_assert_declaration'nt]),
     fun asrt => (match asrt with | (((e, loc_e), (s, loc_s)), loc_) => field_group.Field_group_static_assert e loc_e s loc_s loc_)⟩
  | .Prod'struct_declaration_list'0 =>
    ⟨(.struct_declaration_list'nt, []),
     ([])⟩
  | .Prod'struct_declaration_list'1 =>
    ⟨(.struct_declaration_list'nt, [.NT .struct_declaration'nt, .NT .struct_declaration_list'nt]),
     fun tdecls qdecls => (tdecls :: qdecls)⟩
  | .Prod'struct_declarator'0 =>
    ⟨(.struct_declarator'nt, [.NT .declarator'nt]),
     fun decl => ((some decl, none))⟩
  | .Prod'struct_declarator'1 =>
    ⟨(.struct_declarator'nt, [.NT .constant_expression'nt, .T .COLON't, .NT .declarator'nt]),
     fun expr _2 decl => ((some decl, some (Prod.fst expr)))⟩
  | .Prod'struct_declarator'2 =>
    ⟨(.struct_declarator'nt, [.NT .constant_expression'nt, .T .COLON't]),
     fun expr _1 => ((none, some (Prod.fst expr)))⟩
  | .Prod'struct_declarator_list'0 =>
    ⟨(.struct_declarator_list'nt, [.NT .struct_declarator'nt]),
     fun decl => ([decl])⟩
  | .Prod'struct_declarator_list'1 =>
    ⟨(.struct_declarator_list'nt, [.NT .struct_declarator'nt, .T .COMMA't, .NT .struct_declarator_list'nt]),
     fun declt _2 declq => (declt :: declq)⟩
  | .Prod'struct_or_union'0 =>
    ⟨(.struct_or_union'nt, [.T .STRUCT't]),
     fun loc_ => ((structOrUnion.STRUCT, loc_))⟩
  | .Prod'struct_or_union'1 =>
    ⟨(.struct_or_union'nt, [.T .UNION't]),
     fun loc_ => ((structOrUnion.UNION, loc_))⟩
  | .Prod'struct_or_union_specifier'0 =>
    ⟨(.struct_or_union_specifier'nt, [.T .RBRACE't, .NT .struct_declaration_list'nt, .T .LBRACE't, .T .OTHER_NAME't, .NT .attribute_specifier_list'nt, .NT .struct_or_union'nt]),
     fun _6 decls _4 id attrs str_uni => ((typeSpecifier.Tstruct_union (Prod.fst str_uni) (some (Prod.fst id)) (some (List.reverse decls)) attrs, Prod.snd str_uni))⟩
  | .Prod'struct_or_union_specifier'1 =>
    ⟨(.struct_or_union_specifier'nt, [.T .RBRACE't, .NT .struct_declaration_list'nt, .T .LBRACE't, .NT .attribute_specifier_list'nt, .NT .struct_or_union'nt]),
     fun _5 decls _3 attrs str_uni => ((typeSpecifier.Tstruct_union (Prod.fst str_uni) none (some (List.reverse decls)) attrs, Prod.snd str_uni))⟩
  | .Prod'struct_or_union_specifier'2 =>
    ⟨(.struct_or_union_specifier'nt, [.T .OTHER_NAME't, .NT .attribute_specifier_list'nt, .NT .struct_or_union'nt]),
     fun id attrs str_uni => ((typeSpecifier.Tstruct_union (Prod.fst str_uni) (some (Prod.fst id)) none attrs, Prod.snd str_uni))⟩
  | .Prod'translation_unit'0 =>
    ⟨(.translation_unit'nt, [.NT .external_declaration'nt]),
     fun def_ => ([def_])⟩
  | .Prod'translation_unit'1 =>
    ⟨(.translation_unit'nt, [.NT .external_declaration'nt, .NT .translation_unit'nt]),
     fun deft defq => (deft :: defq)⟩
  | .Prod'translation_unit'2 =>
    ⟨(.translation_unit'nt, [.T .SEMICOLON't, .NT .translation_unit'nt]),
     fun _2 tu => (tu)⟩
  | .Prod'translation_unit'3 =>
    ⟨(.translation_unit'nt, [.T .SEMICOLON't]),
     fun _1 => ([])⟩
  | .Prod'translation_unit_file'0 =>
    ⟨(.translation_unit_file'nt, [.T .EOF't, .NT .translation_unit'nt]),
     fun _2 lst => (List.reverse lst)⟩
  | .Prod'translation_unit_file'1 =>
    ⟨(.translation_unit_file'nt, [.T .EOF't]),
     fun _1 => ([])⟩
  | .Prod'type_name'0 =>
    ⟨(.type_name'nt, [.NT .specifier_qualifier_list'nt]),
     fun specqual => ((Prod.fst specqual, decl_type.JUSTBASE))⟩
  | .Prod'type_name'1 =>
    ⟨(.type_name'nt, [.NT .abstract_declarator'nt, .NT .specifier_qualifier_list'nt]),
     fun typ specqual => ((Prod.fst specqual, typ))⟩
  | .Prod'type_qualifier'0 =>
    ⟨(.type_qualifier'nt, [.NT .type_qualifier_noattr'nt]),
     fun qual => (qual)⟩
  | .Prod'type_qualifier'1 =>
    ⟨(.type_qualifier'nt, [.NT .attribute_specifier'nt]),
     fun attr => ((cvspec.CV_ATTR (Prod.fst attr), Prod.snd attr))⟩
  | .Prod'type_qualifier_list'0 =>
    ⟨(.type_qualifier_list'nt, [.NT .type_qualifier'nt]),
     fun qual => ([Prod.fst qual])⟩
  | .Prod'type_qualifier_list'1 =>
    ⟨(.type_qualifier_list'nt, [.NT .type_qualifier'nt, .NT .type_qualifier_list'nt]),
     fun qualt qualq => (Prod.fst qualt :: qualq)⟩
  | .Prod'type_qualifier_noattr'0 =>
    ⟨(.type_qualifier_noattr'nt, [.T .CONST't]),
     fun loc_ => ((cvspec.CV_CONST, loc_))⟩
  | .Prod'type_qualifier_noattr'1 =>
    ⟨(.type_qualifier_noattr'nt, [.T .RESTRICT't]),
     fun loc_ => ((cvspec.CV_RESTRICT, loc_))⟩
  | .Prod'type_qualifier_noattr'2 =>
    ⟨(.type_qualifier_noattr'nt, [.T .VOLATILE't]),
     fun loc_ => ((cvspec.CV_VOLATILE, loc_))⟩
  | .Prod'type_specifier'0 =>
    ⟨(.type_specifier'nt, [.T .VOID't]),
     fun loc_ => ((typeSpecifier.Tvoid, loc_))⟩
  | .Prod'type_specifier'1 =>
    ⟨(.type_specifier'nt, [.T .CHAR't]),
     fun loc_ => ((typeSpecifier.Tchar, loc_))⟩
  | .Prod'type_specifier'2 =>
    ⟨(.type_specifier'nt, [.T .SHORT't]),
     fun loc_ => ((typeSpecifier.Tshort, loc_))⟩
  | .Prod'type_specifier'3 =>
    ⟨(.type_specifier'nt, [.T .INT't]),
     fun loc_ => ((typeSpecifier.Tint, loc_))⟩
  | .Prod'type_specifier'4 =>
    ⟨(.type_specifier'nt, [.T .LONG't]),
     fun loc_ => ((typeSpecifier.Tlong, loc_))⟩
  | .Prod'type_specifier'5 =>
    ⟨(.type_specifier'nt, [.T .FLOAT't]),
     fun loc_ => ((typeSpecifier.Tfloat, loc_))⟩
  | .Prod'type_specifier'6 =>
    ⟨(.type_specifier'nt, [.T .FLOAT16't]),
     fun loc_ => ((typeSpecifier.Tfloat16, loc_))⟩
  | .Prod'type_specifier'7 =>
    ⟨(.type_specifier'nt, [.T .DOUBLE't]),
     fun loc_ => ((typeSpecifier.Tdouble, loc_))⟩
  | .Prod'type_specifier'8 =>
    ⟨(.type_specifier'nt, [.T .SIGNED't]),
     fun loc_ => ((typeSpecifier.Tsigned, loc_))⟩
  | .Prod'type_specifier'9 =>
    ⟨(.type_specifier'nt, [.T .UNSIGNED't]),
     fun loc_ => ((typeSpecifier.Tunsigned, loc_))⟩
  | .Prod'type_specifier'10 =>
    ⟨(.type_specifier'nt, [.T .UNDERSCORE_BOOL't]),
     fun loc_ => ((typeSpecifier.T_Bool, loc_))⟩
  | .Prod'type_specifier'11 =>
    ⟨(.type_specifier'nt, [.NT .struct_or_union_specifier'nt]),
     fun spec => (spec)⟩
  | .Prod'type_specifier'12 =>
    ⟨(.type_specifier'nt, [.NT .enum_specifier'nt]),
     fun spec => (spec)⟩
  | .Prod'type_specifier'13 =>
    ⟨(.type_specifier'nt, [.T .TYPEDEF_NAME't]),
     fun id => ((typeSpecifier.Tnamed (Prod.fst id), Prod.snd id))⟩
  | .Prod'unary_expression'0 =>
    ⟨(.unary_expression'nt, [.NT .postfix_expression'nt]),
     fun expr => (expr)⟩
  | .Prod'unary_expression'1 =>
    ⟨(.unary_expression'nt, [.NT .unary_expression'nt, .T .INC't]),
     fun expr loc_ => ((expression.UNARY unary_operator.PREINCR (Prod.fst expr), loc_))⟩
  | .Prod'unary_expression'2 =>
    ⟨(.unary_expression'nt, [.NT .unary_expression'nt, .T .DEC't]),
     fun expr loc_ => ((expression.UNARY unary_operator.PREDECR (Prod.fst expr), loc_))⟩
  | .Prod'unary_expression'3 =>
    ⟨(.unary_expression'nt, [.NT .cast_expression'nt, .NT .unary_operator'nt]),
     fun expr op => ((expression.UNARY (Prod.fst op) (Prod.fst expr), Prod.snd op))⟩
  | .Prod'unary_expression'4 =>
    ⟨(.unary_expression'nt, [.NT .unary_expression'nt, .T .SIZEOF't]),
     fun expr loc_ => ((expression.EXPR_SIZEOF (Prod.fst expr), loc_))⟩
  | .Prod'unary_expression'5 =>
    ⟨(.unary_expression'nt, [.T .RPAREN't, .NT .type_name'nt, .T .LPAREN't, .T .SIZEOF't]),
     fun _4 typ _2 loc_ => ((expression.TYPE_SIZEOF typ, loc_))⟩
  | .Prod'unary_expression'6 =>
    ⟨(.unary_expression'nt, [.T .RPAREN't, .NT .type_name'nt, .T .LPAREN't, .T .ALIGNOF't]),
     fun _4 typ _2 loc_ => ((expression.ALIGNOF typ, loc_))⟩
  | .Prod'unary_operator'0 =>
    ⟨(.unary_operator'nt, [.T .AND't]),
     fun loc_ => ((unary_operator.ADDROF, loc_))⟩
  | .Prod'unary_operator'1 =>
    ⟨(.unary_operator'nt, [.T .STAR't]),
     fun loc_ => ((unary_operator.MEMOF, loc_))⟩
  | .Prod'unary_operator'2 =>
    ⟨(.unary_operator'nt, [.T .PLUS't]),
     fun loc_ => ((unary_operator.PLUS, loc_))⟩
  | .Prod'unary_operator'3 =>
    ⟨(.unary_operator'nt, [.T .MINUS't]),
     fun loc_ => ((unary_operator.MINUS, loc_))⟩
  | .Prod'unary_operator'4 =>
    ⟨(.unary_operator'nt, [.T .TILDE't]),
     fun loc_ => ((unary_operator.BNOT, loc_))⟩
  | .Prod'unary_operator'5 =>
    ⟨(.unary_operator'nt, [.T .BANG't]),
     fun loc_ => ((unary_operator.NOT, loc_))⟩

/-- Coq `prod_lhs`. -/
def prod_lhs (p : production) : nonterminal := (prod_contents p).1.1

/-- Coq `prod_rhs_rev`. -/
def prod_rhs_rev (p : production) : List symbol := (prod_contents p).1.2

/-- Coq `prod_action`. -/
def prod_action (p : production) :
    arrows_right (symbol_semantic_type (.NT (prod_lhs p)))
      ((prod_rhs_rev p).map symbol_semantic_type) :=
  (prod_contents p).2

/-- Coq module `Gram` as a MenhirLib `Grammar`.  Kept semireducible on
    purpose: with `@[reducible]` the elaborator reduces `grammar.token`
    away and MenhirLib's `HAppend (List G.token) (Buffer G)` instance is
    then no longer found. -/
def grammar : Grammar where
  terminal := terminal
  nonterminal := nonterminal
  TerminalAlph := terminalAlph
  NonTerminalAlph := nonterminalAlph
  symbol_semantic_type := symbol_semantic_type
  production := production
  ProductionAlph := productionAlph
  prod_lhs := prod_lhs
  prod_rhs_rev := prod_rhs_rev
  prod_action := prod_action
  token := token
  token_term := token_term
  token_sem := token_sem

end LCC.Cparser.Parser
