/-
  LCC — Lean C Compiler
  GENERATED FILE — DO NOT EDIT.
  Regenerate with `tools/translate_parser.py` (translates the
  menhir-generated `cparser/Parser.v` of CompCert).

  The goto table of the LR(1) automaton (Coq: `Aut.goto_table`),
  one definition per source state.
-/

import LCC.Cparser.Parser_tables3

set_option linter.unusedVariables false

namespace LCC.Cparser.Parser

open LCC.MenhirLib

/-- The result type of Coq `goto_table`. -/
abbrev GotoResult (nt : nonterminal) : Type :=
  Option { s : noninitstate // Symbol.NT nt = last_symb_of_non_init_state s }

/-- The empty row of Coq `goto_table`. -/
def goto_none (nt : nonterminal) : GotoResult nt := none

/-- Row of Coq `goto_table` for state `Init_Init_0`. -/
def goto_Init_Init_0 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .type_specifier'nt => some ⟨nis 481, rfl⟩
  | .type_qualifier_noattr'nt => some ⟨nis 470, rfl⟩
  | .translation_unit_file'nt => none
  | .translation_unit'nt => some ⟨nis 254, rfl⟩
  | .struct_or_union_specifier'nt => some ⟨nis 512, rfl⟩
  | .struct_or_union'nt => some ⟨nis 511, rfl⟩
  | .storage_class_specifier'nt => some ⟨nis 469, rfl⟩
  | .static_assert_declaration'nt => some ⟨nis 251, rfl⟩
  | .function_specifier'nt => some ⟨nis 468, rfl⟩
  | .function_definition'nt => some ⟨nis 250, rfl⟩
  | .external_declaration'nt => some ⟨nis 0, rfl⟩
  | .enum_specifier'nt => some ⟨nis 476, rfl⟩
  | .declaration_specifiers'nt => some ⟨nis 248, rfl⟩
  | .declaration'nt => some ⟨nis 1, rfl⟩
  | .attribute_specifier'nt => some ⟨nis 466, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_10`. -/
def goto_Ninit_Nis_10 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 605, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_OR_expression'nt => some ⟨nis 557, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 555, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .constant_expression'nt => some ⟨nis 262, rfl⟩
  | .conditional_expression'nt => some ⟨nis 375, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_15`. -/
def goto_Ninit_Nis_15 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 263, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_18`. -/
def goto_Ninit_Nis_18 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 598, rfl⟩
  | .type_specifier'nt => some ⟨nis 515, rfl⟩
  | .type_qualifier_noattr'nt => some ⟨nis 514, rfl⟩
  | .type_qualifier'nt => some ⟨nis 513, rfl⟩
  | .type_name'nt => some ⟨nis 265, rfl⟩
  | .struct_or_union_specifier'nt => some ⟨nis 512, rfl⟩
  | .struct_or_union'nt => some ⟨nis 511, rfl⟩
  | .specifier_qualifier_list'nt => some ⟨nis 359, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_OR_expression'nt => some ⟨nis 557, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 555, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .expression'nt => some ⟨nis 273, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .enum_specifier'nt => some ⟨nis 476, rfl⟩
  | .conditional_expression'nt => some ⟨nis 536, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .attribute_specifier'nt => some ⟨nis 497, rfl⟩
  | .assignment_expression'nt => some ⟨nis 532, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_23`. -/
def goto_Ninit_Nis_23 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 598, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_OR_expression'nt => some ⟨nis 557, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 555, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .conditional_expression'nt => some ⟨nis 536, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .assignment_expression'nt => some ⟨nis 528, rfl⟩
  | .argument_expression_list'nt => some ⟨nis 267, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_24`. -/
def goto_Ninit_Nis_24 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 598, rfl⟩
  | .type_specifier'nt => some ⟨nis 515, rfl⟩
  | .type_qualifier_noattr'nt => some ⟨nis 514, rfl⟩
  | .type_qualifier'nt => some ⟨nis 513, rfl⟩
  | .type_name'nt => some ⟨nis 270, rfl⟩
  | .struct_or_union_specifier'nt => some ⟨nis 512, rfl⟩
  | .struct_or_union'nt => some ⟨nis 511, rfl⟩
  | .specifier_qualifier_list'nt => some ⟨nis 359, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_OR_expression'nt => some ⟨nis 557, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 555, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .expression'nt => some ⟨nis 273, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .enum_specifier'nt => some ⟨nis 476, rfl⟩
  | .conditional_expression'nt => some ⟨nis 536, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .attribute_specifier'nt => some ⟨nis 497, rfl⟩
  | .assignment_expression'nt => some ⟨nis 532, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_27`. -/
def goto_Ninit_Nis_27 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 271, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_28`. -/
def goto_Ninit_Nis_28 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 598, rfl⟩
  | .type_specifier'nt => some ⟨nis 515, rfl⟩
  | .type_qualifier_noattr'nt => some ⟨nis 514, rfl⟩
  | .type_qualifier'nt => some ⟨nis 513, rfl⟩
  | .type_name'nt => some ⟨nis 294, rfl⟩
  | .struct_or_union_specifier'nt => some ⟨nis 512, rfl⟩
  | .struct_or_union'nt => some ⟨nis 511, rfl⟩
  | .specifier_qualifier_list'nt => some ⟨nis 359, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_OR_expression'nt => some ⟨nis 557, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 555, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .expression'nt => some ⟨nis 273, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .enum_specifier'nt => some ⟨nis 476, rfl⟩
  | .conditional_expression'nt => some ⟨nis 536, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .attribute_specifier'nt => some ⟨nis 497, rfl⟩
  | .assignment_expression'nt => some ⟨nis 532, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_30`. -/
def goto_Ninit_Nis_30 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 598, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_OR_expression'nt => some ⟨nis 557, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 555, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .conditional_expression'nt => some ⟨nis 536, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .assignment_expression'nt => some ⟨nis 307, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_31`. -/
def goto_Ninit_Nis_31 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 308, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_34`. -/
def goto_Ninit_Nis_34 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 598, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_OR_expression'nt => some ⟨nis 557, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 555, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .conditional_expression'nt => some ⟨nis 536, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .assignment_expression'nt => some ⟨nis 312, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_36`. -/
def goto_Ninit_Nis_36 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .type_specifier'nt => some ⟨nis 515, rfl⟩
  | .type_qualifier_noattr'nt => some ⟨nis 514, rfl⟩
  | .type_qualifier'nt => some ⟨nis 513, rfl⟩
  | .type_name'nt => some ⟨nis 325, rfl⟩
  | .struct_or_union_specifier'nt => some ⟨nis 512, rfl⟩
  | .struct_or_union'nt => some ⟨nis 511, rfl⟩
  | .specifier_qualifier_list'nt => some ⟨nis 359, rfl⟩
  | .enum_specifier'nt => some ⟨nis 476, rfl⟩
  | .attribute_specifier'nt => some ⟨nis 497, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_39`. -/
def goto_Ninit_Nis_39 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .attribute_specifier_list'nt => some ⟨nis 343, rfl⟩
  | .attribute_specifier'nt => some ⟨nis 389, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_42`. -/
def goto_Ninit_Nis_42 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .gcc_attribute_word'nt => some ⟨nis 618, rfl⟩
  | .gcc_attribute_list'nt => some ⟨nis 349, rfl⟩
  | .gcc_attribute'nt => some ⟨nis 344, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_47`. -/
def goto_Ninit_Nis_47 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 598, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_OR_expression'nt => some ⟨nis 557, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 555, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .conditional_expression'nt => some ⟨nis 536, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .assignment_expression'nt => some ⟨nis 528, rfl⟩
  | .argument_expression_list'nt => some ⟨nis 351, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_52`. -/
def goto_Ninit_Nis_52 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .type_specifier'nt => some ⟨nis 515, rfl⟩
  | .type_qualifier_noattr'nt => some ⟨nis 514, rfl⟩
  | .type_qualifier'nt => some ⟨nis 513, rfl⟩
  | .type_name'nt => some ⟨nis 353, rfl⟩
  | .struct_or_union_specifier'nt => some ⟨nis 512, rfl⟩
  | .struct_or_union'nt => some ⟨nis 511, rfl⟩
  | .specifier_qualifier_list'nt => some ⟨nis 359, rfl⟩
  | .enum_specifier'nt => some ⟨nis 476, rfl⟩
  | .attribute_specifier'nt => some ⟨nis 497, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_57`. -/
def goto_Ninit_Nis_57 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 598, rfl⟩
  | .type_specifier'nt => some ⟨nis 515, rfl⟩
  | .type_qualifier_noattr'nt => some ⟨nis 514, rfl⟩
  | .type_qualifier'nt => some ⟨nis 513, rfl⟩
  | .type_name'nt => some ⟨nis 361, rfl⟩
  | .struct_or_union_specifier'nt => some ⟨nis 512, rfl⟩
  | .struct_or_union'nt => some ⟨nis 511, rfl⟩
  | .specifier_qualifier_list'nt => some ⟨nis 359, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_OR_expression'nt => some ⟨nis 557, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 555, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .enum_specifier'nt => some ⟨nis 476, rfl⟩
  | .conditional_expression'nt => some ⟨nis 536, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .attribute_specifier'nt => some ⟨nis 497, rfl⟩
  | .assignment_expression'nt => some ⟨nis 528, rfl⟩
  | .argument_expression_list'nt => some ⟨nis 355, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_58`. -/
def goto_Ninit_Nis_58 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 605, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .cast_expression'nt => some ⟨nis 516, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_64`. -/
def goto_Ninit_Nis_64 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 598, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_OR_expression'nt => some ⟨nis 557, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 555, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .conditional_expression'nt => some ⟨nis 536, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .assignment_expression'nt => some ⟨nis 528, rfl⟩
  | .argument_expression_list'nt => some ⟨nis 527, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_66`. -/
def goto_Ninit_Nis_66 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .assignment_operator'nt => some ⟨nis 586, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_78`. -/
def goto_Ninit_Nis_78 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 598, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_OR_expression'nt => some ⟨nis 557, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 555, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .conditional_expression'nt => some ⟨nis 536, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .assignment_expression'nt => some ⟨nis 529, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_80`. -/
def goto_Ninit_Nis_80 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 605, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .additive_expression'nt => some ⟨nis 574, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_82`. -/
def goto_Ninit_Nis_82 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 605, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .cast_expression'nt => some ⟨nis 580, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_85`. -/
def goto_Ninit_Nis_85 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 605, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .cast_expression'nt => some ⟨nis 578, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_87`. -/
def goto_Ninit_Nis_87 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 605, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .cast_expression'nt => some ⟨nis 576, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_91`. -/
def goto_Ninit_Nis_91 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 605, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 572, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_93`. -/
def goto_Ninit_Nis_93 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 605, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 570, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_95`. -/
def goto_Ninit_Nis_95 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 605, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .additive_expression'nt => some ⟨nis 568, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_98`. -/
def goto_Ninit_Nis_98 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 605, rfl⟩
  | .shift_expression'nt => some ⟨nis 565, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_101`. -/
def goto_Ninit_Nis_101 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 605, rfl⟩
  | .shift_expression'nt => some ⟨nis 562, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_103`. -/
def goto_Ninit_Nis_103 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 605, rfl⟩
  | .shift_expression'nt => some ⟨nis 560, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_105`. -/
def goto_Ninit_Nis_105 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 605, rfl⟩
  | .shift_expression'nt => some ⟨nis 558, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_108`. -/
def goto_Ninit_Nis_108 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 598, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_OR_expression'nt => some ⟨nis 557, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 555, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .expression'nt => some ⟨nis 538, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .conditional_expression'nt => some ⟨nis 536, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .assignment_expression'nt => some ⟨nis 532, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_110`. -/
def goto_Ninit_Nis_110 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 605, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 553, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_112`. -/
def goto_Ninit_Nis_112 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 605, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 551, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_114`. -/
def goto_Ninit_Nis_114 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 605, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 544, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_116`. -/
def goto_Ninit_Nis_116 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 605, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .relational_expression'nt => some ⟨nis 547, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_118`. -/
def goto_Ninit_Nis_118 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 605, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .relational_expression'nt => some ⟨nis 545, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_121`. -/
def goto_Ninit_Nis_121 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 605, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .equality_expression'nt => some ⟨nis 542, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_127`. -/
def goto_Ninit_Nis_127 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 598, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_OR_expression'nt => some ⟨nis 557, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 555, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .conditional_expression'nt => some ⟨nis 536, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .assignment_expression'nt => some ⟨nis 535, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_130`. -/
def goto_Ninit_Nis_130 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 605, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_OR_expression'nt => some ⟨nis 557, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 555, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .conditional_expression'nt => some ⟨nis 533, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_133`. -/
def goto_Ninit_Nis_133 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 605, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 530, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_139`. -/
def goto_Ninit_Nis_139 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 598, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_OR_expression'nt => some ⟨nis 557, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 555, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .conditional_expression'nt => some ⟨nis 536, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .assignment_expression'nt => some ⟨nis 524, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_141`. -/
def goto_Ninit_Nis_141 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 598, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_OR_expression'nt => some ⟨nis 557, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 555, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .expression'nt => some ⟨nis 522, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .conditional_expression'nt => some ⟨nis 536, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .assignment_expression'nt => some ⟨nis 532, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_149`. -/
def goto_Ninit_Nis_149 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .type_specifier'nt => some ⟨nis 515, rfl⟩
  | .type_qualifier_noattr'nt => some ⟨nis 514, rfl⟩
  | .type_qualifier'nt => some ⟨nis 513, rfl⟩
  | .struct_or_union_specifier'nt => some ⟨nis 512, rfl⟩
  | .struct_or_union'nt => some ⟨nis 511, rfl⟩
  | .specifier_qualifier_list'nt => some ⟨nis 362, rfl⟩
  | .enum_specifier'nt => some ⟨nis 476, rfl⟩
  | .attribute_specifier'nt => some ⟨nis 497, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_151`. -/
def goto_Ninit_Nis_151 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .type_specifier'nt => some ⟨nis 515, rfl⟩
  | .type_qualifier_noattr'nt => some ⟨nis 514, rfl⟩
  | .type_qualifier'nt => some ⟨nis 513, rfl⟩
  | .struct_or_union_specifier'nt => some ⟨nis 512, rfl⟩
  | .struct_or_union'nt => some ⟨nis 511, rfl⟩
  | .specifier_qualifier_list'nt => some ⟨nis 363, rfl⟩
  | .enum_specifier'nt => some ⟨nis 476, rfl⟩
  | .attribute_specifier'nt => some ⟨nis 497, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_153`. -/
def goto_Ninit_Nis_153 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .attribute_specifier_list'nt => some ⟨nis 510, rfl⟩
  | .attribute_specifier'nt => some ⟨nis 389, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_156`. -/
def goto_Ninit_Nis_156 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .struct_declaration_list'nt => some ⟨nis 507, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_157`. -/
def goto_Ninit_Nis_157 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .type_specifier'nt => some ⟨nis 515, rfl⟩
  | .type_qualifier_noattr'nt => some ⟨nis 514, rfl⟩
  | .type_qualifier'nt => some ⟨nis 513, rfl⟩
  | .struct_or_union_specifier'nt => some ⟨nis 512, rfl⟩
  | .struct_or_union'nt => some ⟨nis 511, rfl⟩
  | .struct_declaration'nt => some ⟨nis 505, rfl⟩
  | .static_assert_declaration'nt => some ⟨nis 504, rfl⟩
  | .specifier_qualifier_list'nt => some ⟨nis 503, rfl⟩
  | .enum_specifier'nt => some ⟨nis 476, rfl⟩
  | .attribute_specifier'nt => some ⟨nis 497, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_161`. -/
def goto_Ninit_Nis_161 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .struct_declarator_list'nt => some ⟨nis 374, rfl⟩
  | .struct_declarator'nt => some ⟨nis 367, rfl⟩
  | .pointer'nt => some ⟨nis 492, rfl⟩
  | .direct_declarator'nt => some ⟨nis 410, rfl⟩
  | .declarator_noattrend'nt => some ⟨nis 391, rfl⟩
  | .declarator'nt => some ⟨nis 370, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_163`. -/
def goto_Ninit_Nis_163 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .type_qualifier_noattr'nt => some ⟨nis 514, rfl⟩
  | .type_qualifier_list'nt => some ⟨nis 500, rfl⟩
  | .type_qualifier'nt => some ⟨nis 496, rfl⟩
  | .pointer'nt => some ⟨nis 495, rfl⟩
  | .attribute_specifier'nt => some ⟨nis 497, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_164`. -/
def goto_Ninit_Nis_164 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .type_qualifier_noattr'nt => some ⟨nis 514, rfl⟩
  | .type_qualifier'nt => some ⟨nis 499, rfl⟩
  | .pointer'nt => some ⟨nis 498, rfl⟩
  | .attribute_specifier'nt => some ⟨nis 497, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_171`. -/
def goto_Ninit_Nis_171 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .pointer'nt => some ⟨nis 492, rfl⟩
  | .direct_declarator'nt => some ⟨nis 410, rfl⟩
  | .declarator_noattrend'nt => some ⟨nis 391, rfl⟩
  | .declarator'nt => some ⟨nis 387, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_172`. -/
def goto_Ninit_Nis_172 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .direct_declarator'nt => some ⟨nis 491, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_174`. -/
def goto_Ninit_Nis_174 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .type_specifier'nt => some ⟨nis 481, rfl⟩
  | .type_qualifier_noattr'nt => some ⟨nis 470, rfl⟩
  | .struct_or_union_specifier'nt => some ⟨nis 512, rfl⟩
  | .struct_or_union'nt => some ⟨nis 511, rfl⟩
  | .storage_class_specifier'nt => some ⟨nis 469, rfl⟩
  | .parameter_type_list'nt => some ⟨nis 462, rfl⟩
  | .parameter_list'nt => some ⟨nis 460, rfl⟩
  | .parameter_declaration'nt => some ⟨nis 430, rfl⟩
  | .identifier_list'nt => some ⟨nis 381, rfl⟩
  | .function_specifier'nt => some ⟨nis 468, rfl⟩
  | .enum_specifier'nt => some ⟨nis 476, rfl⟩
  | .declaration_specifiers'nt => some ⟨nis 456, rfl⟩
  | .attribute_specifier'nt => some ⟨nis 466, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_183`. -/
def goto_Ninit_Nis_183 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .type_specifier'nt => some ⟨nis 480, rfl⟩
  | .type_qualifier_noattr'nt => some ⟨nis 514, rfl⟩
  | .type_qualifier'nt => some ⟨nis 479, rfl⟩
  | .struct_or_union_specifier'nt => some ⟨nis 512, rfl⟩
  | .struct_or_union'nt => some ⟨nis 511, rfl⟩
  | .storage_class_specifier'nt => some ⟨nis 478, rfl⟩
  | .function_specifier'nt => some ⟨nis 477, rfl⟩
  | .enum_specifier'nt => some ⟨nis 476, rfl⟩
  | .declaration_specifiers_typespec_opt'nt => some ⟨nis 471, rfl⟩
  | .attribute_specifier'nt => some ⟨nis 497, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_184`. -/
def goto_Ninit_Nis_184 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .type_specifier'nt => some ⟨nis 480, rfl⟩
  | .type_qualifier_noattr'nt => some ⟨nis 514, rfl⟩
  | .type_qualifier'nt => some ⟨nis 479, rfl⟩
  | .struct_or_union_specifier'nt => some ⟨nis 512, rfl⟩
  | .struct_or_union'nt => some ⟨nis 511, rfl⟩
  | .storage_class_specifier'nt => some ⟨nis 478, rfl⟩
  | .function_specifier'nt => some ⟨nis 477, rfl⟩
  | .enum_specifier'nt => some ⟨nis 476, rfl⟩
  | .declaration_specifiers_typespec_opt'nt => some ⟨nis 472, rfl⟩
  | .attribute_specifier'nt => some ⟨nis 497, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_185`. -/
def goto_Ninit_Nis_185 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .type_specifier'nt => some ⟨nis 480, rfl⟩
  | .type_qualifier_noattr'nt => some ⟨nis 514, rfl⟩
  | .type_qualifier'nt => some ⟨nis 479, rfl⟩
  | .struct_or_union_specifier'nt => some ⟨nis 512, rfl⟩
  | .struct_or_union'nt => some ⟨nis 511, rfl⟩
  | .storage_class_specifier'nt => some ⟨nis 478, rfl⟩
  | .function_specifier'nt => some ⟨nis 477, rfl⟩
  | .enum_specifier'nt => some ⟨nis 476, rfl⟩
  | .declaration_specifiers_typespec_opt'nt => some ⟨nis 473, rfl⟩
  | .attribute_specifier'nt => some ⟨nis 497, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_186`. -/
def goto_Ninit_Nis_186 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .type_specifier'nt => some ⟨nis 480, rfl⟩
  | .type_qualifier_noattr'nt => some ⟨nis 514, rfl⟩
  | .type_qualifier'nt => some ⟨nis 479, rfl⟩
  | .struct_or_union_specifier'nt => some ⟨nis 512, rfl⟩
  | .struct_or_union'nt => some ⟨nis 511, rfl⟩
  | .storage_class_specifier'nt => some ⟨nis 478, rfl⟩
  | .function_specifier'nt => some ⟨nis 477, rfl⟩
  | .enum_specifier'nt => some ⟨nis 476, rfl⟩
  | .declaration_specifiers_typespec_opt'nt => some ⟨nis 474, rfl⟩
  | .attribute_specifier'nt => some ⟨nis 497, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_187`. -/
def goto_Ninit_Nis_187 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .type_specifier'nt => some ⟨nis 480, rfl⟩
  | .type_qualifier_noattr'nt => some ⟨nis 514, rfl⟩
  | .type_qualifier'nt => some ⟨nis 479, rfl⟩
  | .struct_or_union_specifier'nt => some ⟨nis 512, rfl⟩
  | .struct_or_union'nt => some ⟨nis 511, rfl⟩
  | .storage_class_specifier'nt => some ⟨nis 478, rfl⟩
  | .function_specifier'nt => some ⟨nis 477, rfl⟩
  | .enum_specifier'nt => some ⟨nis 476, rfl⟩
  | .declaration_specifiers_typespec_opt'nt => some ⟨nis 475, rfl⟩
  | .attribute_specifier'nt => some ⟨nis 497, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_194`. -/
def goto_Ninit_Nis_194 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .type_specifier'nt => some ⟨nis 481, rfl⟩
  | .type_qualifier_noattr'nt => some ⟨nis 470, rfl⟩
  | .struct_or_union_specifier'nt => some ⟨nis 512, rfl⟩
  | .struct_or_union'nt => some ⟨nis 511, rfl⟩
  | .storage_class_specifier'nt => some ⟨nis 469, rfl⟩
  | .function_specifier'nt => some ⟨nis 468, rfl⟩
  | .enum_specifier'nt => some ⟨nis 476, rfl⟩
  | .declaration_specifiers'nt => some ⟨nis 463, rfl⟩
  | .attribute_specifier'nt => some ⟨nis 466, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_195`. -/
def goto_Ninit_Nis_195 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .type_specifier'nt => some ⟨nis 481, rfl⟩
  | .type_qualifier_noattr'nt => some ⟨nis 470, rfl⟩
  | .struct_or_union_specifier'nt => some ⟨nis 512, rfl⟩
  | .struct_or_union'nt => some ⟨nis 511, rfl⟩
  | .storage_class_specifier'nt => some ⟨nis 469, rfl⟩
  | .function_specifier'nt => some ⟨nis 468, rfl⟩
  | .enum_specifier'nt => some ⟨nis 476, rfl⟩
  | .declaration_specifiers'nt => some ⟨nis 464, rfl⟩
  | .attribute_specifier'nt => some ⟨nis 466, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_196`. -/
def goto_Ninit_Nis_196 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .type_specifier'nt => some ⟨nis 481, rfl⟩
  | .type_qualifier_noattr'nt => some ⟨nis 470, rfl⟩
  | .struct_or_union_specifier'nt => some ⟨nis 512, rfl⟩
  | .struct_or_union'nt => some ⟨nis 511, rfl⟩
  | .storage_class_specifier'nt => some ⟨nis 469, rfl⟩
  | .function_specifier'nt => some ⟨nis 468, rfl⟩
  | .enum_specifier'nt => some ⟨nis 476, rfl⟩
  | .declaration_specifiers'nt => some ⟨nis 467, rfl⟩
  | .attribute_specifier'nt => some ⟨nis 466, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_198`. -/
def goto_Ninit_Nis_198 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .type_specifier'nt => some ⟨nis 481, rfl⟩
  | .type_qualifier_noattr'nt => some ⟨nis 470, rfl⟩
  | .struct_or_union_specifier'nt => some ⟨nis 512, rfl⟩
  | .struct_or_union'nt => some ⟨nis 511, rfl⟩
  | .storage_class_specifier'nt => some ⟨nis 469, rfl⟩
  | .function_specifier'nt => some ⟨nis 468, rfl⟩
  | .enum_specifier'nt => some ⟨nis 476, rfl⟩
  | .declaration_specifiers'nt => some ⟨nis 465, rfl⟩
  | .attribute_specifier'nt => some ⟨nis 466, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_205`. -/
def goto_Ninit_Nis_205 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .type_specifier'nt => some ⟨nis 481, rfl⟩
  | .type_qualifier_noattr'nt => some ⟨nis 470, rfl⟩
  | .struct_or_union_specifier'nt => some ⟨nis 512, rfl⟩
  | .struct_or_union'nt => some ⟨nis 511, rfl⟩
  | .storage_class_specifier'nt => some ⟨nis 469, rfl⟩
  | .parameter_declaration'nt => some ⟨nis 457, rfl⟩
  | .function_specifier'nt => some ⟨nis 468, rfl⟩
  | .enum_specifier'nt => some ⟨nis 476, rfl⟩
  | .declaration_specifiers'nt => some ⟨nis 456, rfl⟩
  | .attribute_specifier'nt => some ⟨nis 466, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_208`. -/
def goto_Ninit_Nis_208 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .pointer'nt => some ⟨nis 436, rfl⟩
  | .direct_declarator'nt => some ⟨nis 410, rfl⟩
  | .direct_abstract_declarator'nt => some ⟨nis 392, rfl⟩
  | .declarator_noattrend'nt => some ⟨nis 391, rfl⟩
  | .declarator'nt => some ⟨nis 383, rfl⟩
  | .abstract_declarator'nt => some ⟨nis 382, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_209`. -/
def goto_Ninit_Nis_209 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .type_specifier'nt => some ⟨nis 481, rfl⟩
  | .type_qualifier_noattr'nt => some ⟨nis 470, rfl⟩
  | .struct_or_union_specifier'nt => some ⟨nis 512, rfl⟩
  | .struct_or_union'nt => some ⟨nis 511, rfl⟩
  | .storage_class_specifier'nt => some ⟨nis 469, rfl⟩
  | .pointer'nt => some ⟨nis 436, rfl⟩
  | .parameter_type_list'nt => some ⟨nis 412, rfl⟩
  | .parameter_list'nt => some ⟨nis 460, rfl⟩
  | .parameter_declaration'nt => some ⟨nis 430, rfl⟩
  | .function_specifier'nt => some ⟨nis 468, rfl⟩
  | .enum_specifier'nt => some ⟨nis 476, rfl⟩
  | .direct_declarator'nt => some ⟨nis 410, rfl⟩
  | .direct_abstract_declarator'nt => some ⟨nis 392, rfl⟩
  | .declarator_noattrend'nt => some ⟨nis 391, rfl⟩
  | .declarator'nt => some ⟨nis 387, rfl⟩
  | .declaration_specifiers'nt => some ⟨nis 456, rfl⟩
  | .attribute_specifier'nt => some ⟨nis 466, rfl⟩
  | .abstract_declarator'nt => some ⟨nis 385, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_211`. -/
def goto_Ninit_Nis_211 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 598, rfl⟩
  | .type_qualifier_noattr'nt => some ⟨nis 514, rfl⟩
  | .type_qualifier_list'nt => some ⟨nis 445, rfl⟩
  | .type_qualifier'nt => some ⟨nis 496, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_OR_expression'nt => some ⟨nis 557, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 555, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .conditional_expression'nt => some ⟨nis 536, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .attribute_specifier'nt => some ⟨nis 497, rfl⟩
  | .assignment_expression'nt => some ⟨nis 438, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_212`. -/
def goto_Ninit_Nis_212 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 598, rfl⟩
  | .type_qualifier_noattr'nt => some ⟨nis 514, rfl⟩
  | .type_qualifier_list'nt => some ⟨nis 451, rfl⟩
  | .type_qualifier'nt => some ⟨nis 496, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_OR_expression'nt => some ⟨nis 557, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 555, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .conditional_expression'nt => some ⟨nis 536, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .attribute_specifier'nt => some ⟨nis 497, rfl⟩
  | .assignment_expression'nt => some ⟨nis 448, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_213`. -/
def goto_Ninit_Nis_213 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 598, rfl⟩
  | .type_qualifier_noattr'nt => some ⟨nis 514, rfl⟩
  | .type_qualifier'nt => some ⟨nis 499, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_OR_expression'nt => some ⟨nis 557, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 555, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .conditional_expression'nt => some ⟨nis 536, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .attribute_specifier'nt => some ⟨nis 497, rfl⟩
  | .assignment_expression'nt => some ⟨nis 450, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_219`. -/
def goto_Ninit_Nis_219 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 598, rfl⟩
  | .type_qualifier_noattr'nt => some ⟨nis 514, rfl⟩
  | .type_qualifier'nt => some ⟨nis 499, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_OR_expression'nt => some ⟨nis 557, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 555, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .conditional_expression'nt => some ⟨nis 536, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .attribute_specifier'nt => some ⟨nis 497, rfl⟩
  | .assignment_expression'nt => some ⟨nis 440, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_220`. -/
def goto_Ninit_Nis_220 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 598, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_OR_expression'nt => some ⟨nis 557, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 555, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .conditional_expression'nt => some ⟨nis 536, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .assignment_expression'nt => some ⟨nis 443, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_228`. -/
def goto_Ninit_Nis_228 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .direct_declarator'nt => some ⟨nis 491, rfl⟩
  | .direct_abstract_declarator'nt => some ⟨nis 435, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_230`. -/
def goto_Ninit_Nis_230 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .type_specifier'nt => some ⟨nis 481, rfl⟩
  | .type_qualifier_noattr'nt => some ⟨nis 470, rfl⟩
  | .struct_or_union_specifier'nt => some ⟨nis 512, rfl⟩
  | .struct_or_union'nt => some ⟨nis 511, rfl⟩
  | .storage_class_specifier'nt => some ⟨nis 469, rfl⟩
  | .parameter_type_list'nt => some ⟨nis 432, rfl⟩
  | .parameter_list'nt => some ⟨nis 460, rfl⟩
  | .parameter_declaration'nt => some ⟨nis 430, rfl⟩
  | .function_specifier'nt => some ⟨nis 468, rfl⟩
  | .enum_specifier'nt => some ⟨nis 476, rfl⟩
  | .declaration_specifiers'nt => some ⟨nis 456, rfl⟩
  | .attribute_specifier'nt => some ⟨nis 466, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_235`. -/
def goto_Ninit_Nis_235 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 598, rfl⟩
  | .type_qualifier_noattr'nt => some ⟨nis 514, rfl⟩
  | .type_qualifier_list'nt => some ⟨nis 421, rfl⟩
  | .type_qualifier'nt => some ⟨nis 496, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_OR_expression'nt => some ⟨nis 557, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 555, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .conditional_expression'nt => some ⟨nis 536, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .attribute_specifier'nt => some ⟨nis 497, rfl⟩
  | .assignment_expression'nt => some ⟨nis 414, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_236`. -/
def goto_Ninit_Nis_236 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 598, rfl⟩
  | .type_qualifier_noattr'nt => some ⟨nis 514, rfl⟩
  | .type_qualifier_list'nt => some ⟨nis 427, rfl⟩
  | .type_qualifier'nt => some ⟨nis 496, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_OR_expression'nt => some ⟨nis 557, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 555, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .conditional_expression'nt => some ⟨nis 536, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .attribute_specifier'nt => some ⟨nis 497, rfl⟩
  | .assignment_expression'nt => some ⟨nis 424, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_237`. -/
def goto_Ninit_Nis_237 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 598, rfl⟩
  | .type_qualifier_noattr'nt => some ⟨nis 514, rfl⟩
  | .type_qualifier'nt => some ⟨nis 499, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_OR_expression'nt => some ⟨nis 557, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 555, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .conditional_expression'nt => some ⟨nis 536, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .attribute_specifier'nt => some ⟨nis 497, rfl⟩
  | .assignment_expression'nt => some ⟨nis 426, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_243`. -/
def goto_Ninit_Nis_243 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 598, rfl⟩
  | .type_qualifier_noattr'nt => some ⟨nis 514, rfl⟩
  | .type_qualifier'nt => some ⟨nis 499, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_OR_expression'nt => some ⟨nis 557, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 555, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .conditional_expression'nt => some ⟨nis 536, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .attribute_specifier'nt => some ⟨nis 497, rfl⟩
  | .assignment_expression'nt => some ⟨nis 416, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_244`. -/
def goto_Ninit_Nis_244 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 598, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_OR_expression'nt => some ⟨nis 557, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 555, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .conditional_expression'nt => some ⟨nis 536, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .assignment_expression'nt => some ⟨nis 419, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_255`. -/
def goto_Ninit_Nis_255 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 598, rfl⟩
  | .type_qualifier_noattr'nt => some ⟨nis 514, rfl⟩
  | .type_qualifier_list'nt => some ⟨nis 401, rfl⟩
  | .type_qualifier'nt => some ⟨nis 496, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_OR_expression'nt => some ⟨nis 557, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 555, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .conditional_expression'nt => some ⟨nis 536, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .attribute_specifier'nt => some ⟨nis 497, rfl⟩
  | .assignment_expression'nt => some ⟨nis 394, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_256`. -/
def goto_Ninit_Nis_256 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 598, rfl⟩
  | .type_qualifier_noattr'nt => some ⟨nis 514, rfl⟩
  | .type_qualifier_list'nt => some ⟨nis 407, rfl⟩
  | .type_qualifier'nt => some ⟨nis 496, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_OR_expression'nt => some ⟨nis 557, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 555, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .conditional_expression'nt => some ⟨nis 536, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .attribute_specifier'nt => some ⟨nis 497, rfl⟩
  | .assignment_expression'nt => some ⟨nis 404, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_257`. -/
def goto_Ninit_Nis_257 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 598, rfl⟩
  | .type_qualifier_noattr'nt => some ⟨nis 514, rfl⟩
  | .type_qualifier'nt => some ⟨nis 499, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_OR_expression'nt => some ⟨nis 557, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 555, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .conditional_expression'nt => some ⟨nis 536, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .attribute_specifier'nt => some ⟨nis 497, rfl⟩
  | .assignment_expression'nt => some ⟨nis 406, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_263`. -/
def goto_Ninit_Nis_263 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 598, rfl⟩
  | .type_qualifier_noattr'nt => some ⟨nis 514, rfl⟩
  | .type_qualifier'nt => some ⟨nis 499, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_OR_expression'nt => some ⟨nis 557, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 555, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .conditional_expression'nt => some ⟨nis 536, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .attribute_specifier'nt => some ⟨nis 497, rfl⟩
  | .assignment_expression'nt => some ⟨nis 396, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_264`. -/
def goto_Ninit_Nis_264 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 598, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_OR_expression'nt => some ⟨nis 557, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 555, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .conditional_expression'nt => some ⟨nis 536, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .assignment_expression'nt => some ⟨nis 399, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_273`. -/
def goto_Ninit_Nis_273 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .attribute_specifier_list'nt => some ⟨nis 390, rfl⟩
  | .attribute_specifier'nt => some ⟨nis 389, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_275`. -/
def goto_Ninit_Nis_275 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .attribute_specifier_list'nt => some ⟨nis 388, rfl⟩
  | .attribute_specifier'nt => some ⟨nis 389, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_287`. -/
def goto_Ninit_Nis_287 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 605, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_OR_expression'nt => some ⟨nis 557, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 555, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .constant_expression'nt => some ⟨nis 376, rfl⟩
  | .conditional_expression'nt => some ⟨nis 375, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_292`. -/
def goto_Ninit_Nis_292 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .struct_declarator'nt => some ⟨nis 371, rfl⟩
  | .pointer'nt => some ⟨nis 492, rfl⟩
  | .direct_declarator'nt => some ⟨nis 410, rfl⟩
  | .declarator_noattrend'nt => some ⟨nis 391, rfl⟩
  | .declarator'nt => some ⟨nis 370, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_295`. -/
def goto_Ninit_Nis_295 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 605, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_OR_expression'nt => some ⟨nis 557, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 555, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .constant_expression'nt => some ⟨nis 368, rfl⟩
  | .conditional_expression'nt => some ⟨nis 375, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_298`. -/
def goto_Ninit_Nis_298 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .struct_declaration_list'nt => some ⟨nis 365, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_299`. -/
def goto_Ninit_Nis_299 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .type_specifier'nt => some ⟨nis 515, rfl⟩
  | .type_qualifier_noattr'nt => some ⟨nis 514, rfl⟩
  | .type_qualifier'nt => some ⟨nis 513, rfl⟩
  | .struct_or_union_specifier'nt => some ⟨nis 512, rfl⟩
  | .struct_or_union'nt => some ⟨nis 511, rfl⟩
  | .struct_declaration'nt => some ⟨nis 505, rfl⟩
  | .static_assert_declaration'nt => some ⟨nis 504, rfl⟩
  | .specifier_qualifier_list'nt => some ⟨nis 503, rfl⟩
  | .enum_specifier'nt => some ⟨nis 476, rfl⟩
  | .attribute_specifier'nt => some ⟨nis 497, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_305`. -/
def goto_Ninit_Nis_305 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .pointer'nt => some ⟨nis 357, rfl⟩
  | .direct_abstract_declarator'nt => some ⟨nis 392, rfl⟩
  | .abstract_declarator'nt => some ⟨nis 356, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_306`. -/
def goto_Ninit_Nis_306 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .type_specifier'nt => some ⟨nis 481, rfl⟩
  | .type_qualifier_noattr'nt => some ⟨nis 470, rfl⟩
  | .struct_or_union_specifier'nt => some ⟨nis 512, rfl⟩
  | .struct_or_union'nt => some ⟨nis 511, rfl⟩
  | .storage_class_specifier'nt => some ⟨nis 469, rfl⟩
  | .pointer'nt => some ⟨nis 357, rfl⟩
  | .parameter_type_list'nt => some ⟨nis 412, rfl⟩
  | .parameter_list'nt => some ⟨nis 460, rfl⟩
  | .parameter_declaration'nt => some ⟨nis 430, rfl⟩
  | .function_specifier'nt => some ⟨nis 468, rfl⟩
  | .enum_specifier'nt => some ⟨nis 476, rfl⟩
  | .direct_abstract_declarator'nt => some ⟨nis 392, rfl⟩
  | .declaration_specifiers'nt => some ⟨nis 456, rfl⟩
  | .attribute_specifier'nt => some ⟨nis 466, rfl⟩
  | .abstract_declarator'nt => some ⟨nis 385, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_307`. -/
def goto_Ninit_Nis_307 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .direct_abstract_declarator'nt => some ⟨nis 435, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_318`. -/
def goto_Ninit_Nis_318 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .gcc_attribute_word'nt => some ⟨nis 618, rfl⟩
  | .gcc_attribute'nt => some ⟨nis 345, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_323`. -/
def goto_Ninit_Nis_323 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .enumerator_list'nt => some ⟨nis 339, rfl⟩
  | .enumerator'nt => some ⟨nis 331, rfl⟩
  | .enumeration_constant'nt => some ⟨nis 334, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_327`. -/
def goto_Ninit_Nis_327 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .enumerator'nt => some ⟨nis 335, rfl⟩
  | .enumeration_constant'nt => some ⟨nis 334, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_331`. -/
def goto_Ninit_Nis_331 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 605, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_OR_expression'nt => some ⟨nis 557, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 555, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .constant_expression'nt => some ⟨nis 332, rfl⟩
  | .conditional_expression'nt => some ⟨nis 375, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_334`. -/
def goto_Ninit_Nis_334 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .enumerator_list'nt => some ⟨nis 329, rfl⟩
  | .enumerator'nt => some ⟨nis 331, rfl⟩
  | .enumeration_constant'nt => some ⟨nis 334, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_337`. -/
def goto_Ninit_Nis_337 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .enumerator'nt => some ⟨nis 335, rfl⟩
  | .enumeration_constant'nt => some ⟨nis 334, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_341`. -/
def goto_Ninit_Nis_341 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .designator_list'nt => some ⟨nis 316, rfl⟩
  | .designator'nt => some ⟨nis 313, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_343`. -/
def goto_Ninit_Nis_343 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 605, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_OR_expression'nt => some ⟨nis 557, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 555, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .constant_expression'nt => some ⟨nis 320, rfl⟩
  | .conditional_expression'nt => some ⟨nis 375, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_348`. -/
def goto_Ninit_Nis_348 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .designator'nt => some ⟨nis 314, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_353`. -/
def goto_Ninit_Nis_353 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .type_specifier'nt => some ⟨nis 515, rfl⟩
  | .type_qualifier_noattr'nt => some ⟨nis 514, rfl⟩
  | .type_qualifier'nt => some ⟨nis 513, rfl⟩
  | .type_name'nt => some ⟨nis 310, rfl⟩
  | .struct_or_union_specifier'nt => some ⟨nis 512, rfl⟩
  | .struct_or_union'nt => some ⟨nis 511, rfl⟩
  | .specifier_qualifier_list'nt => some ⟨nis 359, rfl⟩
  | .enum_specifier'nt => some ⟨nis 476, rfl⟩
  | .attribute_specifier'nt => some ⟨nis 497, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_358`. -/
def goto_Ninit_Nis_358 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .type_specifier'nt => some ⟨nis 515, rfl⟩
  | .type_qualifier_noattr'nt => some ⟨nis 514, rfl⟩
  | .type_qualifier'nt => some ⟨nis 513, rfl⟩
  | .type_name'nt => some ⟨nis 302, rfl⟩
  | .struct_or_union_specifier'nt => some ⟨nis 512, rfl⟩
  | .struct_or_union'nt => some ⟨nis 511, rfl⟩
  | .specifier_qualifier_list'nt => some ⟨nis 359, rfl⟩
  | .generic_association'nt => some ⟨nis 299, rfl⟩
  | .generic_assoc_list'nt => some ⟨nis 298, rfl⟩
  | .enum_specifier'nt => some ⟨nis 476, rfl⟩
  | .attribute_specifier'nt => some ⟨nis 497, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_360`. -/
def goto_Ninit_Nis_360 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 598, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_OR_expression'nt => some ⟨nis 557, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 555, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .conditional_expression'nt => some ⟨nis 536, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .assignment_expression'nt => some ⟨nis 303, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_363`. -/
def goto_Ninit_Nis_363 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 598, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_OR_expression'nt => some ⟨nis 557, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 555, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .conditional_expression'nt => some ⟨nis 536, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .assignment_expression'nt => some ⟨nis 300, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_368`. -/
def goto_Ninit_Nis_368 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .type_specifier'nt => some ⟨nis 515, rfl⟩
  | .type_qualifier_noattr'nt => some ⟨nis 514, rfl⟩
  | .type_qualifier'nt => some ⟨nis 513, rfl⟩
  | .type_name'nt => some ⟨nis 302, rfl⟩
  | .struct_or_union_specifier'nt => some ⟨nis 512, rfl⟩
  | .struct_or_union'nt => some ⟨nis 511, rfl⟩
  | .specifier_qualifier_list'nt => some ⟨nis 359, rfl⟩
  | .generic_association'nt => some ⟨nis 295, rfl⟩
  | .enum_specifier'nt => some ⟨nis 476, rfl⟩
  | .attribute_specifier'nt => some ⟨nis 497, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_372`. -/
def goto_Ninit_Nis_372 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 598, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_OR_expression'nt => some ⟨nis 557, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 555, rfl⟩
  | .initializer_list'nt => some ⟨nis 277, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .designator_list'nt => some ⟨nis 286, rfl⟩
  | .designator'nt => some ⟨nis 313, rfl⟩
  | .designation'nt => some ⟨nis 280, rfl⟩
  | .conditional_expression'nt => some ⟨nis 536, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .c_initializer'nt => some ⟨nis 278, rfl⟩
  | .assignment_expression'nt => some ⟨nis 282, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_373`. -/
def goto_Ninit_Nis_373 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 598, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_OR_expression'nt => some ⟨nis 557, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 555, rfl⟩
  | .initializer_list'nt => some ⟨nis 290, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .designator_list'nt => some ⟨nis 286, rfl⟩
  | .designator'nt => some ⟨nis 313, rfl⟩
  | .designation'nt => some ⟨nis 280, rfl⟩
  | .conditional_expression'nt => some ⟨nis 536, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .c_initializer'nt => some ⟨nis 278, rfl⟩
  | .assignment_expression'nt => some ⟨nis 282, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_376`. -/
def goto_Ninit_Nis_376 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 598, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_OR_expression'nt => some ⟨nis 557, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 555, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .designator_list'nt => some ⟨nis 286, rfl⟩
  | .designator'nt => some ⟨nis 313, rfl⟩
  | .designation'nt => some ⟨nis 284, rfl⟩
  | .conditional_expression'nt => some ⟨nis 536, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .c_initializer'nt => some ⟨nis 281, rfl⟩
  | .assignment_expression'nt => some ⟨nis 282, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_378`. -/
def goto_Ninit_Nis_378 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .designator'nt => some ⟨nis 314, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_380`. -/
def goto_Ninit_Nis_380 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 598, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_OR_expression'nt => some ⟨nis 557, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 555, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .conditional_expression'nt => some ⟨nis 536, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .c_initializer'nt => some ⟨nis 283, rfl⟩
  | .assignment_expression'nt => some ⟨nis 282, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_384`. -/
def goto_Ninit_Nis_384 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 598, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_OR_expression'nt => some ⟨nis 557, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 555, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .conditional_expression'nt => some ⟨nis 536, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .c_initializer'nt => some ⟨nis 279, rfl⟩
  | .assignment_expression'nt => some ⟨nis 282, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_389`. -/
def goto_Ninit_Nis_389 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 598, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_OR_expression'nt => some ⟨nis 557, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 555, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .designator_list'nt => some ⟨nis 286, rfl⟩
  | .designator'nt => some ⟨nis 313, rfl⟩
  | .designation'nt => some ⟨nis 284, rfl⟩
  | .conditional_expression'nt => some ⟨nis 536, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .c_initializer'nt => some ⟨nis 281, rfl⟩
  | .assignment_expression'nt => some ⟨nis 282, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_395`. -/
def goto_Ninit_Nis_395 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 605, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .cast_expression'nt => some ⟨nis 268, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_411`. -/
def goto_Ninit_Nis_411 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .type_specifier'nt => some ⟨nis 481, rfl⟩
  | .type_qualifier_noattr'nt => some ⟨nis 470, rfl⟩
  | .struct_or_union_specifier'nt => some ⟨nis 512, rfl⟩
  | .struct_or_union'nt => some ⟨nis 511, rfl⟩
  | .storage_class_specifier'nt => some ⟨nis 469, rfl⟩
  | .static_assert_declaration'nt => some ⟨nis 251, rfl⟩
  | .function_specifier'nt => some ⟨nis 468, rfl⟩
  | .function_definition'nt => some ⟨nis 250, rfl⟩
  | .external_declaration'nt => some ⟨nis 249, rfl⟩
  | .enum_specifier'nt => some ⟨nis 476, rfl⟩
  | .declaration_specifiers'nt => some ⟨nis 248, rfl⟩
  | .declaration'nt => some ⟨nis 1, rfl⟩
  | .attribute_specifier'nt => some ⟨nis 466, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_417`. -/
def goto_Ninit_Nis_417 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .pointer'nt => some ⟨nis 492, rfl⟩
  | .init_declarator_list'nt => some ⟨nis 246, rfl⟩
  | .init_declarator'nt => some ⟨nis 239, rfl⟩
  | .direct_declarator'nt => some ⟨nis 410, rfl⟩
  | .declarator_noattrend'nt => some ⟨nis 238, rfl⟩
  | .declarator'nt => some ⟨nis 3, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_421`. -/
def goto_Ninit_Nis_421 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .pointer'nt => some ⟨nis 492, rfl⟩
  | .init_declarator'nt => some ⟨nis 243, rfl⟩
  | .direct_declarator'nt => some ⟨nis 410, rfl⟩
  | .declarator_noattrend'nt => some ⟨nis 391, rfl⟩
  | .declarator'nt => some ⟨nis 242, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_424`. -/
def goto_Ninit_Nis_424 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 598, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_OR_expression'nt => some ⟨nis 557, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 555, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .conditional_expression'nt => some ⟨nis 536, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .c_initializer'nt => some ⟨nis 240, rfl⟩
  | .assignment_expression'nt => some ⟨nis 282, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_427`. -/
def goto_Ninit_Nis_427 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .type_specifier'nt => some ⟨nis 481, rfl⟩
  | .type_qualifier_noattr'nt => some ⟨nis 470, rfl⟩
  | .struct_or_union_specifier'nt => some ⟨nis 512, rfl⟩
  | .struct_or_union'nt => some ⟨nis 511, rfl⟩
  | .storage_class_specifier'nt => some ⟨nis 469, rfl⟩
  | .static_assert_declaration'nt => some ⟨nis 251, rfl⟩
  | .function_specifier'nt => some ⟨nis 468, rfl⟩
  | .enum_specifier'nt => some ⟨nis 476, rfl⟩
  | .declaration_specifiers'nt => some ⟨nis 237, rfl⟩
  | .declaration_list'nt => some ⟨nis 236, rfl⟩
  | .declaration'nt => some ⟨nis 5, rfl⟩
  | .attribute_specifier_list'nt => some ⟨nis 390, rfl⟩
  | .attribute_specifier'nt => some ⟨nis 4, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_428`. -/
def goto_Ninit_Nis_428 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .pointer'nt => some ⟨nis 492, rfl⟩
  | .init_declarator_list'nt => some ⟨nis 246, rfl⟩
  | .init_declarator'nt => some ⟨nis 239, rfl⟩
  | .direct_declarator'nt => some ⟨nis 410, rfl⟩
  | .declarator_noattrend'nt => some ⟨nis 391, rfl⟩
  | .declarator'nt => some ⟨nis 242, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_429`. -/
def goto_Ninit_Nis_429 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .type_specifier'nt => some ⟨nis 481, rfl⟩
  | .type_qualifier_noattr'nt => some ⟨nis 470, rfl⟩
  | .struct_or_union_specifier'nt => some ⟨nis 512, rfl⟩
  | .struct_or_union'nt => some ⟨nis 511, rfl⟩
  | .storage_class_specifier'nt => some ⟨nis 469, rfl⟩
  | .static_assert_declaration'nt => some ⟨nis 251, rfl⟩
  | .function_specifier'nt => some ⟨nis 468, rfl⟩
  | .enum_specifier'nt => some ⟨nis 476, rfl⟩
  | .declaration_specifiers'nt => some ⟨nis 237, rfl⟩
  | .declaration'nt => some ⟨nis 7, rfl⟩
  | .compound_statement'nt => some ⟨nis 6, rfl⟩
  | .attribute_specifier'nt => some ⟨nis 466, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_430`. -/
def goto_Ninit_Nis_430 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 598, rfl⟩
  | .type_specifier'nt => some ⟨nis 481, rfl⟩
  | .type_qualifier_noattr'nt => some ⟨nis 470, rfl⟩
  | .struct_or_union_specifier'nt => some ⟨nis 512, rfl⟩
  | .struct_or_union'nt => some ⟨nis 511, rfl⟩
  | .storage_class_specifier'nt => some ⟨nis 469, rfl⟩
  | .static_assert_declaration'nt => some ⟨nis 251, rfl⟩
  | .statement_dangerous'nt => some ⟨nis 13, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .selection_statement_dangerous'nt => some ⟨nis 144, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_OR_expression'nt => some ⟨nis 557, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 555, rfl⟩
  | .labeled_statement_statement_dangerous_'nt => some ⟨nis 143, rfl⟩
  | .jump_statement'nt => some ⟨nis 142, rfl⟩
  | .iteration_statement_statement_dangerous_'nt => some ⟨nis 141, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .function_specifier'nt => some ⟨nis 468, rfl⟩
  | .expression_statement'nt => some ⟨nis 140, rfl⟩
  | .expression'nt => some ⟨nis 139, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .enum_specifier'nt => some ⟨nis 476, rfl⟩
  | .declaration_specifiers'nt => some ⟨nis 237, rfl⟩
  | .declaration'nt => some ⟨nis 12, rfl⟩
  | .conditional_expression'nt => some ⟨nis 536, rfl⟩
  | .compound_statement'nt => some ⟨nis 137, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .block_item_list'nt => some ⟨nis 11, rfl⟩
  | .block_item'nt => some ⟨nis 8, rfl⟩
  | .attribute_specifier'nt => some ⟨nis 466, rfl⟩
  | .assignment_expression'nt => some ⟨nis 532, rfl⟩
  | .asm_statement'nt => some ⟨nis 136, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_432`. -/
def goto_Ninit_Nis_432 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 598, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_OR_expression'nt => some ⟨nis 557, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 555, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .expression'nt => some ⟨nis 232, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .conditional_expression'nt => some ⟨nis 536, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .assignment_expression'nt => some ⟨nis 532, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_434`. -/
def goto_Ninit_Nis_434 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 598, rfl⟩
  | .statement_dangerous'nt => some ⟨nis 18, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .selection_statement_dangerous'nt => some ⟨nis 144, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_OR_expression'nt => some ⟨nis 557, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 555, rfl⟩
  | .labeled_statement_statement_dangerous_'nt => some ⟨nis 143, rfl⟩
  | .jump_statement'nt => some ⟨nis 142, rfl⟩
  | .iteration_statement_statement_dangerous_'nt => some ⟨nis 141, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .expression_statement'nt => some ⟨nis 140, rfl⟩
  | .expression'nt => some ⟨nis 139, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .conditional_expression'nt => some ⟨nis 536, rfl⟩
  | .compound_statement'nt => some ⟨nis 137, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .assignment_expression'nt => some ⟨nis 532, rfl⟩
  | .asm_statement'nt => some ⟨nis 136, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_436`. -/
def goto_Ninit_Nis_436 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 598, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_OR_expression'nt => some ⟨nis 557, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 555, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .expression'nt => some ⟨nis 228, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .conditional_expression'nt => some ⟨nis 536, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .assignment_expression'nt => some ⟨nis 532, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_438`. -/
def goto_Ninit_Nis_438 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 598, rfl⟩
  | .statement_dangerous'nt => some ⟨nis 20, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .selection_statement_dangerous'nt => some ⟨nis 144, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_OR_expression'nt => some ⟨nis 557, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 555, rfl⟩
  | .labeled_statement_statement_dangerous_'nt => some ⟨nis 143, rfl⟩
  | .jump_statement'nt => some ⟨nis 142, rfl⟩
  | .iteration_statement_statement_dangerous_'nt => some ⟨nis 141, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .expression_statement'nt => some ⟨nis 140, rfl⟩
  | .expression'nt => some ⟨nis 139, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .conditional_expression'nt => some ⟨nis 536, rfl⟩
  | .compound_statement'nt => some ⟨nis 137, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .assignment_expression'nt => some ⟨nis 532, rfl⟩
  | .asm_statement'nt => some ⟨nis 136, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_440`. -/
def goto_Ninit_Nis_440 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 598, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_OR_expression'nt => some ⟨nis 557, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 555, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .expression'nt => some ⟨nis 223, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .conditional_expression'nt => some ⟨nis 536, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .assignment_expression'nt => some ⟨nis 532, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_445`. -/
def goto_Ninit_Nis_445 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 598, rfl⟩
  | .statement_dangerous'nt => some ⟨nis 22, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .selection_statement_dangerous'nt => some ⟨nis 144, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_OR_expression'nt => some ⟨nis 557, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 555, rfl⟩
  | .labeled_statement_statement_dangerous_'nt => some ⟨nis 143, rfl⟩
  | .jump_statement'nt => some ⟨nis 142, rfl⟩
  | .iteration_statement_statement_dangerous_'nt => some ⟨nis 141, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .expression_statement'nt => some ⟨nis 140, rfl⟩
  | .expression'nt => some ⟨nis 139, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .conditional_expression'nt => some ⟨nis 536, rfl⟩
  | .compound_statement'nt => some ⟨nis 137, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .assignment_expression'nt => some ⟨nis 532, rfl⟩
  | .asm_statement'nt => some ⟨nis 136, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_447`. -/
def goto_Ninit_Nis_447 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 598, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_OR_expression'nt => some ⟨nis 557, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 555, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .expression'nt => some ⟨nis 217, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .conditional_expression'nt => some ⟨nis 536, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .assignment_expression'nt => some ⟨nis 532, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_449`. -/
def goto_Ninit_Nis_449 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 598, rfl⟩
  | .statement_safe'nt => some ⟨nis 17, rfl⟩
  | .statement_dangerous'nt => some ⟨nis 24, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .selection_statement_safe'nt => some ⟨nis 76, rfl⟩
  | .selection_statement_dangerous'nt => some ⟨nis 144, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_OR_expression'nt => some ⟨nis 557, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 555, rfl⟩
  | .labeled_statement_statement_safe_'nt => some ⟨nis 75, rfl⟩
  | .labeled_statement_statement_dangerous_'nt => some ⟨nis 143, rfl⟩
  | .jump_statement'nt => some ⟨nis 74, rfl⟩
  | .iteration_statement_statement_safe_'nt => some ⟨nis 73, rfl⟩
  | .iteration_statement_statement_dangerous_'nt => some ⟨nis 141, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .expression_statement'nt => some ⟨nis 72, rfl⟩
  | .expression'nt => some ⟨nis 139, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .conditional_expression'nt => some ⟨nis 536, rfl⟩
  | .compound_statement'nt => some ⟨nis 71, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .assignment_expression'nt => some ⟨nis 532, rfl⟩
  | .asm_statement'nt => some ⟨nis 70, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_451`. -/
def goto_Ninit_Nis_451 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 598, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_OR_expression'nt => some ⟨nis 557, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 555, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .expression'nt => some ⟨nis 213, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .conditional_expression'nt => some ⟨nis 536, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .assignment_expression'nt => some ⟨nis 532, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_453`. -/
def goto_Ninit_Nis_453 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 598, rfl⟩
  | .statement_safe'nt => some ⟨nis 19, rfl⟩
  | .statement_dangerous'nt => some ⟨nis 18, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .selection_statement_safe'nt => some ⟨nis 76, rfl⟩
  | .selection_statement_dangerous'nt => some ⟨nis 144, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_OR_expression'nt => some ⟨nis 557, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 555, rfl⟩
  | .labeled_statement_statement_safe_'nt => some ⟨nis 75, rfl⟩
  | .labeled_statement_statement_dangerous_'nt => some ⟨nis 143, rfl⟩
  | .jump_statement'nt => some ⟨nis 74, rfl⟩
  | .iteration_statement_statement_safe_'nt => some ⟨nis 73, rfl⟩
  | .iteration_statement_statement_dangerous_'nt => some ⟨nis 141, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .expression_statement'nt => some ⟨nis 72, rfl⟩
  | .expression'nt => some ⟨nis 139, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .conditional_expression'nt => some ⟨nis 536, rfl⟩
  | .compound_statement'nt => some ⟨nis 71, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .assignment_expression'nt => some ⟨nis 532, rfl⟩
  | .asm_statement'nt => some ⟨nis 70, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_455`. -/
def goto_Ninit_Nis_455 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 598, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_OR_expression'nt => some ⟨nis 557, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 555, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .expression'nt => some ⟨nis 209, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .conditional_expression'nt => some ⟨nis 536, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .assignment_expression'nt => some ⟨nis 532, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_457`. -/
def goto_Ninit_Nis_457 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 598, rfl⟩
  | .statement_safe'nt => some ⟨nis 21, rfl⟩
  | .statement_dangerous'nt => some ⟨nis 20, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .selection_statement_safe'nt => some ⟨nis 76, rfl⟩
  | .selection_statement_dangerous'nt => some ⟨nis 144, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_OR_expression'nt => some ⟨nis 557, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 555, rfl⟩
  | .labeled_statement_statement_safe_'nt => some ⟨nis 75, rfl⟩
  | .labeled_statement_statement_dangerous_'nt => some ⟨nis 143, rfl⟩
  | .jump_statement'nt => some ⟨nis 74, rfl⟩
  | .iteration_statement_statement_safe_'nt => some ⟨nis 73, rfl⟩
  | .iteration_statement_statement_dangerous_'nt => some ⟨nis 141, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .expression_statement'nt => some ⟨nis 72, rfl⟩
  | .expression'nt => some ⟨nis 139, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .conditional_expression'nt => some ⟨nis 536, rfl⟩
  | .compound_statement'nt => some ⟨nis 71, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .assignment_expression'nt => some ⟨nis 532, rfl⟩
  | .asm_statement'nt => some ⟨nis 70, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_459`. -/
def goto_Ninit_Nis_459 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 598, rfl⟩
  | .statement_safe'nt => some ⟨nis 23, rfl⟩
  | .statement_dangerous'nt => some ⟨nis 22, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .selection_statement_safe'nt => some ⟨nis 76, rfl⟩
  | .selection_statement_dangerous'nt => some ⟨nis 144, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_OR_expression'nt => some ⟨nis 557, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 555, rfl⟩
  | .labeled_statement_statement_safe_'nt => some ⟨nis 75, rfl⟩
  | .labeled_statement_statement_dangerous_'nt => some ⟨nis 143, rfl⟩
  | .jump_statement'nt => some ⟨nis 74, rfl⟩
  | .iteration_statement_statement_safe_'nt => some ⟨nis 73, rfl⟩
  | .iteration_statement_statement_dangerous_'nt => some ⟨nis 141, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .expression_statement'nt => some ⟨nis 72, rfl⟩
  | .expression'nt => some ⟨nis 139, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .conditional_expression'nt => some ⟨nis 536, rfl⟩
  | .compound_statement'nt => some ⟨nis 71, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .assignment_expression'nt => some ⟨nis 532, rfl⟩
  | .asm_statement'nt => some ⟨nis 70, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_461`. -/
def goto_Ninit_Nis_461 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 598, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_OR_expression'nt => some ⟨nis 557, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 555, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .expression'nt => some ⟨nis 203, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .conditional_expression'nt => some ⟨nis 536, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .assignment_expression'nt => some ⟨nis 532, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_463`. -/
def goto_Ninit_Nis_463 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 598, rfl⟩
  | .statement_safe'nt => some ⟨nis 28, rfl⟩
  | .statement_dangerous'nt => some ⟨nis 24, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .selection_statement_safe'nt => some ⟨nis 76, rfl⟩
  | .selection_statement_dangerous'nt => some ⟨nis 144, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_OR_expression'nt => some ⟨nis 557, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 555, rfl⟩
  | .labeled_statement_statement_safe_'nt => some ⟨nis 75, rfl⟩
  | .labeled_statement_statement_dangerous_'nt => some ⟨nis 143, rfl⟩
  | .jump_statement'nt => some ⟨nis 74, rfl⟩
  | .iteration_statement_statement_safe_'nt => some ⟨nis 73, rfl⟩
  | .iteration_statement_statement_dangerous_'nt => some ⟨nis 141, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .expression_statement'nt => some ⟨nis 72, rfl⟩
  | .expression'nt => some ⟨nis 139, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .conditional_expression'nt => some ⟨nis 536, rfl⟩
  | .compound_statement'nt => some ⟨nis 71, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .assignment_expression'nt => some ⟨nis 532, rfl⟩
  | .asm_statement'nt => some ⟨nis 70, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_468`. -/
def goto_Ninit_Nis_468 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 598, rfl⟩
  | .type_specifier'nt => some ⟨nis 481, rfl⟩
  | .type_qualifier_noattr'nt => some ⟨nis 470, rfl⟩
  | .struct_or_union_specifier'nt => some ⟨nis 512, rfl⟩
  | .struct_or_union'nt => some ⟨nis 511, rfl⟩
  | .storage_class_specifier'nt => some ⟨nis 469, rfl⟩
  | .static_assert_declaration'nt => some ⟨nis 251, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_OR_expression'nt => some ⟨nis 557, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 555, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .function_specifier'nt => some ⟨nis 468, rfl⟩
  | .expression'nt => some ⟨nis 57, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .enum_specifier'nt => some ⟨nis 476, rfl⟩
  | .declaration_specifiers'nt => some ⟨nis 237, rfl⟩
  | .declaration'nt => some ⟨nis 42, rfl⟩
  | .conditional_expression'nt => some ⟨nis 536, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .attribute_specifier'nt => some ⟨nis 466, rfl⟩
  | .assignment_expression'nt => some ⟨nis 532, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_469`. -/
def goto_Ninit_Nis_469 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 598, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_OR_expression'nt => some ⟨nis 557, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 555, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .expression'nt => some ⟨nis 64, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .conditional_expression'nt => some ⟨nis 536, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .assignment_expression'nt => some ⟨nis 532, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_470`. -/
def goto_Ninit_Nis_470 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 598, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_OR_expression'nt => some ⟨nis 557, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 555, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .expression'nt => some ⟨nis 67, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .conditional_expression'nt => some ⟨nis 536, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .assignment_expression'nt => some ⟨nis 532, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_471`. -/
def goto_Ninit_Nis_471 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 598, rfl⟩
  | .statement_safe'nt => some ⟨nis 68, rfl⟩
  | .statement_dangerous'nt => some ⟨nis 128, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .selection_statement_safe'nt => some ⟨nis 76, rfl⟩
  | .selection_statement_dangerous'nt => some ⟨nis 144, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_OR_expression'nt => some ⟨nis 557, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 555, rfl⟩
  | .labeled_statement_statement_safe_'nt => some ⟨nis 75, rfl⟩
  | .labeled_statement_statement_dangerous_'nt => some ⟨nis 143, rfl⟩
  | .jump_statement'nt => some ⟨nis 74, rfl⟩
  | .iteration_statement_statement_safe_'nt => some ⟨nis 73, rfl⟩
  | .iteration_statement_statement_dangerous_'nt => some ⟨nis 141, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .expression_statement'nt => some ⟨nis 72, rfl⟩
  | .expression'nt => some ⟨nis 139, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .conditional_expression'nt => some ⟨nis 536, rfl⟩
  | .compound_statement'nt => some ⟨nis 71, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .assignment_expression'nt => some ⟨nis 532, rfl⟩
  | .asm_statement'nt => some ⟨nis 70, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_472`. -/
def goto_Ninit_Nis_472 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 598, rfl⟩
  | .statement_dangerous'nt => some ⟨nis 88, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .selection_statement_dangerous'nt => some ⟨nis 144, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_OR_expression'nt => some ⟨nis 557, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 555, rfl⟩
  | .labeled_statement_statement_dangerous_'nt => some ⟨nis 143, rfl⟩
  | .jump_statement'nt => some ⟨nis 142, rfl⟩
  | .iteration_statement_statement_dangerous_'nt => some ⟨nis 141, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .expression_statement'nt => some ⟨nis 140, rfl⟩
  | .expression'nt => some ⟨nis 139, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .conditional_expression'nt => some ⟨nis 536, rfl⟩
  | .compound_statement'nt => some ⟨nis 137, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .assignment_expression'nt => some ⟨nis 532, rfl⟩
  | .asm_statement'nt => some ⟨nis 136, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_474`. -/
def goto_Ninit_Nis_474 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 598, rfl⟩
  | .type_specifier'nt => some ⟨nis 481, rfl⟩
  | .type_qualifier_noattr'nt => some ⟨nis 470, rfl⟩
  | .struct_or_union_specifier'nt => some ⟨nis 512, rfl⟩
  | .struct_or_union'nt => some ⟨nis 511, rfl⟩
  | .storage_class_specifier'nt => some ⟨nis 469, rfl⟩
  | .static_assert_declaration'nt => some ⟨nis 251, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_OR_expression'nt => some ⟨nis 557, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 555, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .function_specifier'nt => some ⟨nis 468, rfl⟩
  | .expression'nt => some ⟨nis 117, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .enum_specifier'nt => some ⟨nis 476, rfl⟩
  | .declaration_specifiers'nt => some ⟨nis 237, rfl⟩
  | .declaration'nt => some ⟨nis 102, rfl⟩
  | .conditional_expression'nt => some ⟨nis 536, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .attribute_specifier'nt => some ⟨nis 466, rfl⟩
  | .assignment_expression'nt => some ⟨nis 532, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_475`. -/
def goto_Ninit_Nis_475 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 598, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_OR_expression'nt => some ⟨nis 557, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 555, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .expression'nt => some ⟨nis 124, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .conditional_expression'nt => some ⟨nis 536, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .assignment_expression'nt => some ⟨nis 532, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_476`. -/
def goto_Ninit_Nis_476 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 598, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_OR_expression'nt => some ⟨nis 557, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 555, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .expression'nt => some ⟨nis 127, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .conditional_expression'nt => some ⟨nis 536, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .assignment_expression'nt => some ⟨nis 532, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_477`. -/
def goto_Ninit_Nis_477 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 598, rfl⟩
  | .statement_dangerous'nt => some ⟨nis 128, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .selection_statement_dangerous'nt => some ⟨nis 144, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_OR_expression'nt => some ⟨nis 557, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 555, rfl⟩
  | .labeled_statement_statement_dangerous_'nt => some ⟨nis 143, rfl⟩
  | .jump_statement'nt => some ⟨nis 142, rfl⟩
  | .iteration_statement_statement_dangerous_'nt => some ⟨nis 141, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .expression_statement'nt => some ⟨nis 140, rfl⟩
  | .expression'nt => some ⟨nis 139, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .conditional_expression'nt => some ⟨nis 536, rfl⟩
  | .compound_statement'nt => some ⟨nis 137, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .assignment_expression'nt => some ⟨nis 532, rfl⟩
  | .asm_statement'nt => some ⟨nis 136, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_478`. -/
def goto_Ninit_Nis_478 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 598, rfl⟩
  | .statement_dangerous'nt => some ⟨nis 134, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .selection_statement_dangerous'nt => some ⟨nis 144, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_OR_expression'nt => some ⟨nis 557, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 555, rfl⟩
  | .labeled_statement_statement_dangerous_'nt => some ⟨nis 143, rfl⟩
  | .jump_statement'nt => some ⟨nis 142, rfl⟩
  | .iteration_statement_statement_dangerous_'nt => some ⟨nis 141, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .expression_statement'nt => some ⟨nis 140, rfl⟩
  | .expression'nt => some ⟨nis 139, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .conditional_expression'nt => some ⟨nis 536, rfl⟩
  | .compound_statement'nt => some ⟨nis 137, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .assignment_expression'nt => some ⟨nis 532, rfl⟩
  | .asm_statement'nt => some ⟨nis 136, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_480`. -/
def goto_Ninit_Nis_480 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 598, rfl⟩
  | .statement_dangerous'nt => some ⟨nis 135, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .selection_statement_dangerous'nt => some ⟨nis 144, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_OR_expression'nt => some ⟨nis 557, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 555, rfl⟩
  | .labeled_statement_statement_dangerous_'nt => some ⟨nis 143, rfl⟩
  | .jump_statement'nt => some ⟨nis 142, rfl⟩
  | .iteration_statement_statement_dangerous_'nt => some ⟨nis 141, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .expression_statement'nt => some ⟨nis 140, rfl⟩
  | .expression'nt => some ⟨nis 139, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .conditional_expression'nt => some ⟨nis 536, rfl⟩
  | .compound_statement'nt => some ⟨nis 137, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .assignment_expression'nt => some ⟨nis 532, rfl⟩
  | .asm_statement'nt => some ⟨nis 136, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_483`. -/
def goto_Ninit_Nis_483 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 605, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_OR_expression'nt => some ⟨nis 557, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 555, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .constant_expression'nt => some ⟨nis 181, rfl⟩
  | .conditional_expression'nt => some ⟨nis 375, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_485`. -/
def goto_Ninit_Nis_485 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 598, rfl⟩
  | .statement_dangerous'nt => some ⟨nis 145, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .selection_statement_dangerous'nt => some ⟨nis 144, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_OR_expression'nt => some ⟨nis 557, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 555, rfl⟩
  | .labeled_statement_statement_dangerous_'nt => some ⟨nis 143, rfl⟩
  | .jump_statement'nt => some ⟨nis 142, rfl⟩
  | .iteration_statement_statement_dangerous_'nt => some ⟨nis 141, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .expression_statement'nt => some ⟨nis 140, rfl⟩
  | .expression'nt => some ⟨nis 139, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .conditional_expression'nt => some ⟨nis 536, rfl⟩
  | .compound_statement'nt => some ⟨nis 137, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .assignment_expression'nt => some ⟨nis 532, rfl⟩
  | .asm_statement'nt => some ⟨nis 136, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_488`. -/
def goto_Ninit_Nis_488 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .asm_attributes'nt => some ⟨nis 172, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_489`. -/
def goto_Ninit_Nis_489 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .asm_attributes'nt => some ⟨nis 173, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_490`. -/
def goto_Ninit_Nis_490 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .asm_attributes'nt => some ⟨nis 174, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_495`. -/
def goto_Ninit_Nis_495 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .asm_arguments'nt => some ⟨nis 148, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_496`. -/
def goto_Ninit_Nis_496 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .asm_operands_ne'nt => some ⟨nis 165, rfl⟩
  | .asm_operands'nt => some ⟨nis 157, rfl⟩
  | .asm_operand'nt => some ⟨nis 149, rfl⟩
  | .asm_op_name'nt => some ⟨nis 162, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_501`. -/
def goto_Ninit_Nis_501 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .asm_operand'nt => some ⟨nis 163, rfl⟩
  | .asm_op_name'nt => some ⟨nis 162, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_505`. -/
def goto_Ninit_Nis_505 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 598, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_OR_expression'nt => some ⟨nis 557, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 555, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .expression'nt => some ⟨nis 159, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .conditional_expression'nt => some ⟨nis 536, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .assignment_expression'nt => some ⟨nis 532, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_509`. -/
def goto_Ninit_Nis_509 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .asm_operands_ne'nt => some ⟨nis 165, rfl⟩
  | .asm_operands'nt => some ⟨nis 155, rfl⟩
  | .asm_operand'nt => some ⟨nis 149, rfl⟩
  | .asm_op_name'nt => some ⟨nis 162, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_511`. -/
def goto_Ninit_Nis_511 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .asm_flags'nt => some ⟨nis 150, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_513`. -/
def goto_Ninit_Nis_513 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .asm_flags'nt => some ⟨nis 151, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_533`. -/
def goto_Ninit_Nis_533 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 598, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_OR_expression'nt => some ⟨nis 557, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 555, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .expression'nt => some ⟨nis 131, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .conditional_expression'nt => some ⟨nis 536, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .assignment_expression'nt => some ⟨nis 532, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_539`. -/
def goto_Ninit_Nis_539 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 598, rfl⟩
  | .statement_dangerous'nt => some ⟨nis 125, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .selection_statement_dangerous'nt => some ⟨nis 144, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_OR_expression'nt => some ⟨nis 557, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 555, rfl⟩
  | .labeled_statement_statement_dangerous_'nt => some ⟨nis 143, rfl⟩
  | .jump_statement'nt => some ⟨nis 142, rfl⟩
  | .iteration_statement_statement_dangerous_'nt => some ⟨nis 141, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .expression_statement'nt => some ⟨nis 140, rfl⟩
  | .expression'nt => some ⟨nis 139, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .conditional_expression'nt => some ⟨nis 536, rfl⟩
  | .compound_statement'nt => some ⟨nis 137, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .assignment_expression'nt => some ⟨nis 532, rfl⟩
  | .asm_statement'nt => some ⟨nis 136, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_542`. -/
def goto_Ninit_Nis_542 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 598, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_OR_expression'nt => some ⟨nis 557, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 555, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .expression'nt => some ⟨nis 120, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .conditional_expression'nt => some ⟨nis 536, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .assignment_expression'nt => some ⟨nis 532, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_543`. -/
def goto_Ninit_Nis_543 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 598, rfl⟩
  | .statement_dangerous'nt => some ⟨nis 121, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .selection_statement_dangerous'nt => some ⟨nis 144, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_OR_expression'nt => some ⟨nis 557, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 555, rfl⟩
  | .labeled_statement_statement_dangerous_'nt => some ⟨nis 143, rfl⟩
  | .jump_statement'nt => some ⟨nis 142, rfl⟩
  | .iteration_statement_statement_dangerous_'nt => some ⟨nis 141, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .expression_statement'nt => some ⟨nis 140, rfl⟩
  | .expression'nt => some ⟨nis 139, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .conditional_expression'nt => some ⟨nis 536, rfl⟩
  | .compound_statement'nt => some ⟨nis 137, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .assignment_expression'nt => some ⟨nis 532, rfl⟩
  | .asm_statement'nt => some ⟨nis 136, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_546`. -/
def goto_Ninit_Nis_546 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 598, rfl⟩
  | .statement_dangerous'nt => some ⟨nis 118, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .selection_statement_dangerous'nt => some ⟨nis 144, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_OR_expression'nt => some ⟨nis 557, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 555, rfl⟩
  | .labeled_statement_statement_dangerous_'nt => some ⟨nis 143, rfl⟩
  | .jump_statement'nt => some ⟨nis 142, rfl⟩
  | .iteration_statement_statement_dangerous_'nt => some ⟨nis 141, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .expression_statement'nt => some ⟨nis 140, rfl⟩
  | .expression'nt => some ⟨nis 139, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .conditional_expression'nt => some ⟨nis 536, rfl⟩
  | .compound_statement'nt => some ⟨nis 137, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .assignment_expression'nt => some ⟨nis 532, rfl⟩
  | .asm_statement'nt => some ⟨nis 136, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_549`. -/
def goto_Ninit_Nis_549 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 598, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_OR_expression'nt => some ⟨nis 557, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 555, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .expression'nt => some ⟨nis 109, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .conditional_expression'nt => some ⟨nis 536, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .assignment_expression'nt => some ⟨nis 532, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_550`. -/
def goto_Ninit_Nis_550 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 598, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_OR_expression'nt => some ⟨nis 557, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 555, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .expression'nt => some ⟨nis 112, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .conditional_expression'nt => some ⟨nis 536, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .assignment_expression'nt => some ⟨nis 532, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_551`. -/
def goto_Ninit_Nis_551 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 598, rfl⟩
  | .statement_dangerous'nt => some ⟨nis 113, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .selection_statement_dangerous'nt => some ⟨nis 144, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_OR_expression'nt => some ⟨nis 557, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 555, rfl⟩
  | .labeled_statement_statement_dangerous_'nt => some ⟨nis 143, rfl⟩
  | .jump_statement'nt => some ⟨nis 142, rfl⟩
  | .iteration_statement_statement_dangerous_'nt => some ⟨nis 141, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .expression_statement'nt => some ⟨nis 140, rfl⟩
  | .expression'nt => some ⟨nis 139, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .conditional_expression'nt => some ⟨nis 536, rfl⟩
  | .compound_statement'nt => some ⟨nis 137, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .assignment_expression'nt => some ⟨nis 532, rfl⟩
  | .asm_statement'nt => some ⟨nis 136, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_554`. -/
def goto_Ninit_Nis_554 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 598, rfl⟩
  | .statement_dangerous'nt => some ⟨nis 110, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .selection_statement_dangerous'nt => some ⟨nis 144, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_OR_expression'nt => some ⟨nis 557, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 555, rfl⟩
  | .labeled_statement_statement_dangerous_'nt => some ⟨nis 143, rfl⟩
  | .jump_statement'nt => some ⟨nis 142, rfl⟩
  | .iteration_statement_statement_dangerous_'nt => some ⟨nis 141, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .expression_statement'nt => some ⟨nis 140, rfl⟩
  | .expression'nt => some ⟨nis 139, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .conditional_expression'nt => some ⟨nis 536, rfl⟩
  | .compound_statement'nt => some ⟨nis 137, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .assignment_expression'nt => some ⟨nis 532, rfl⟩
  | .asm_statement'nt => some ⟨nis 136, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_557`. -/
def goto_Ninit_Nis_557 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 598, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_OR_expression'nt => some ⟨nis 557, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 555, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .expression'nt => some ⟨nis 105, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .conditional_expression'nt => some ⟨nis 536, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .assignment_expression'nt => some ⟨nis 532, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_558`. -/
def goto_Ninit_Nis_558 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 598, rfl⟩
  | .statement_dangerous'nt => some ⟨nis 106, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .selection_statement_dangerous'nt => some ⟨nis 144, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_OR_expression'nt => some ⟨nis 557, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 555, rfl⟩
  | .labeled_statement_statement_dangerous_'nt => some ⟨nis 143, rfl⟩
  | .jump_statement'nt => some ⟨nis 142, rfl⟩
  | .iteration_statement_statement_dangerous_'nt => some ⟨nis 141, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .expression_statement'nt => some ⟨nis 140, rfl⟩
  | .expression'nt => some ⟨nis 139, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .conditional_expression'nt => some ⟨nis 536, rfl⟩
  | .compound_statement'nt => some ⟨nis 137, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .assignment_expression'nt => some ⟨nis 532, rfl⟩
  | .asm_statement'nt => some ⟨nis 136, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_561`. -/
def goto_Ninit_Nis_561 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 598, rfl⟩
  | .statement_dangerous'nt => some ⟨nis 103, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .selection_statement_dangerous'nt => some ⟨nis 144, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_OR_expression'nt => some ⟨nis 557, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 555, rfl⟩
  | .labeled_statement_statement_dangerous_'nt => some ⟨nis 143, rfl⟩
  | .jump_statement'nt => some ⟨nis 142, rfl⟩
  | .iteration_statement_statement_dangerous_'nt => some ⟨nis 141, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .expression_statement'nt => some ⟨nis 140, rfl⟩
  | .expression'nt => some ⟨nis 139, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .conditional_expression'nt => some ⟨nis 536, rfl⟩
  | .compound_statement'nt => some ⟨nis 137, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .assignment_expression'nt => some ⟨nis 532, rfl⟩
  | .asm_statement'nt => some ⟨nis 136, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_563`. -/
def goto_Ninit_Nis_563 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 598, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_OR_expression'nt => some ⟨nis 557, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 555, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .expression'nt => some ⟨nis 95, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .conditional_expression'nt => some ⟨nis 536, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .assignment_expression'nt => some ⟨nis 532, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_564`. -/
def goto_Ninit_Nis_564 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 598, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_OR_expression'nt => some ⟨nis 557, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 555, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .expression'nt => some ⟨nis 98, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .conditional_expression'nt => some ⟨nis 536, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .assignment_expression'nt => some ⟨nis 532, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_565`. -/
def goto_Ninit_Nis_565 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 598, rfl⟩
  | .statement_dangerous'nt => some ⟨nis 99, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .selection_statement_dangerous'nt => some ⟨nis 144, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_OR_expression'nt => some ⟨nis 557, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 555, rfl⟩
  | .labeled_statement_statement_dangerous_'nt => some ⟨nis 143, rfl⟩
  | .jump_statement'nt => some ⟨nis 142, rfl⟩
  | .iteration_statement_statement_dangerous_'nt => some ⟨nis 141, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .expression_statement'nt => some ⟨nis 140, rfl⟩
  | .expression'nt => some ⟨nis 139, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .conditional_expression'nt => some ⟨nis 536, rfl⟩
  | .compound_statement'nt => some ⟨nis 137, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .assignment_expression'nt => some ⟨nis 532, rfl⟩
  | .asm_statement'nt => some ⟨nis 136, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_568`. -/
def goto_Ninit_Nis_568 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 598, rfl⟩
  | .statement_dangerous'nt => some ⟨nis 96, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .selection_statement_dangerous'nt => some ⟨nis 144, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_OR_expression'nt => some ⟨nis 557, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 555, rfl⟩
  | .labeled_statement_statement_dangerous_'nt => some ⟨nis 143, rfl⟩
  | .jump_statement'nt => some ⟨nis 142, rfl⟩
  | .iteration_statement_statement_dangerous_'nt => some ⟨nis 141, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .expression_statement'nt => some ⟨nis 140, rfl⟩
  | .expression'nt => some ⟨nis 139, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .conditional_expression'nt => some ⟨nis 536, rfl⟩
  | .compound_statement'nt => some ⟨nis 137, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .assignment_expression'nt => some ⟨nis 532, rfl⟩
  | .asm_statement'nt => some ⟨nis 136, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_571`. -/
def goto_Ninit_Nis_571 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 598, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_OR_expression'nt => some ⟨nis 557, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 555, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .expression'nt => some ⟨nis 91, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .conditional_expression'nt => some ⟨nis 536, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .assignment_expression'nt => some ⟨nis 532, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_572`. -/
def goto_Ninit_Nis_572 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 598, rfl⟩
  | .statement_dangerous'nt => some ⟨nis 92, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .selection_statement_dangerous'nt => some ⟨nis 144, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_OR_expression'nt => some ⟨nis 557, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 555, rfl⟩
  | .labeled_statement_statement_dangerous_'nt => some ⟨nis 143, rfl⟩
  | .jump_statement'nt => some ⟨nis 142, rfl⟩
  | .iteration_statement_statement_dangerous_'nt => some ⟨nis 141, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .expression_statement'nt => some ⟨nis 140, rfl⟩
  | .expression'nt => some ⟨nis 139, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .conditional_expression'nt => some ⟨nis 536, rfl⟩
  | .compound_statement'nt => some ⟨nis 137, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .assignment_expression'nt => some ⟨nis 532, rfl⟩
  | .asm_statement'nt => some ⟨nis 136, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_575`. -/
def goto_Ninit_Nis_575 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 598, rfl⟩
  | .statement_dangerous'nt => some ⟨nis 89, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .selection_statement_dangerous'nt => some ⟨nis 144, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_OR_expression'nt => some ⟨nis 557, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 555, rfl⟩
  | .labeled_statement_statement_dangerous_'nt => some ⟨nis 143, rfl⟩
  | .jump_statement'nt => some ⟨nis 142, rfl⟩
  | .iteration_statement_statement_dangerous_'nt => some ⟨nis 141, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .expression_statement'nt => some ⟨nis 140, rfl⟩
  | .expression'nt => some ⟨nis 139, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .conditional_expression'nt => some ⟨nis 536, rfl⟩
  | .compound_statement'nt => some ⟨nis 137, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .assignment_expression'nt => some ⟨nis 532, rfl⟩
  | .asm_statement'nt => some ⟨nis 136, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_579`. -/
def goto_Ninit_Nis_579 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 598, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_OR_expression'nt => some ⟨nis 557, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 555, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .expression'nt => some ⟨nis 85, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .conditional_expression'nt => some ⟨nis 536, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .assignment_expression'nt => some ⟨nis 532, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_584`. -/
def goto_Ninit_Nis_584 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 598, rfl⟩
  | .statement_safe'nt => some ⟨nis 69, rfl⟩
  | .statement_dangerous'nt => some ⟨nis 135, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .selection_statement_safe'nt => some ⟨nis 76, rfl⟩
  | .selection_statement_dangerous'nt => some ⟨nis 144, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_OR_expression'nt => some ⟨nis 557, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 555, rfl⟩
  | .labeled_statement_statement_safe_'nt => some ⟨nis 75, rfl⟩
  | .labeled_statement_statement_dangerous_'nt => some ⟨nis 143, rfl⟩
  | .jump_statement'nt => some ⟨nis 74, rfl⟩
  | .iteration_statement_statement_safe_'nt => some ⟨nis 73, rfl⟩
  | .iteration_statement_statement_dangerous_'nt => some ⟨nis 141, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .expression_statement'nt => some ⟨nis 72, rfl⟩
  | .expression'nt => some ⟨nis 139, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .conditional_expression'nt => some ⟨nis 536, rfl⟩
  | .compound_statement'nt => some ⟨nis 71, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .assignment_expression'nt => some ⟨nis 532, rfl⟩
  | .asm_statement'nt => some ⟨nis 70, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_585`. -/
def goto_Ninit_Nis_585 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 605, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_OR_expression'nt => some ⟨nis 557, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 555, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .constant_expression'nt => some ⟨nis 79, rfl⟩
  | .conditional_expression'nt => some ⟨nis 375, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_587`. -/
def goto_Ninit_Nis_587 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 598, rfl⟩
  | .statement_safe'nt => some ⟨nis 77, rfl⟩
  | .statement_dangerous'nt => some ⟨nis 145, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .selection_statement_safe'nt => some ⟨nis 76, rfl⟩
  | .selection_statement_dangerous'nt => some ⟨nis 144, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_OR_expression'nt => some ⟨nis 557, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 555, rfl⟩
  | .labeled_statement_statement_safe_'nt => some ⟨nis 75, rfl⟩
  | .labeled_statement_statement_dangerous_'nt => some ⟨nis 143, rfl⟩
  | .jump_statement'nt => some ⟨nis 74, rfl⟩
  | .iteration_statement_statement_safe_'nt => some ⟨nis 73, rfl⟩
  | .iteration_statement_statement_dangerous_'nt => some ⟨nis 141, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .expression_statement'nt => some ⟨nis 72, rfl⟩
  | .expression'nt => some ⟨nis 139, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .conditional_expression'nt => some ⟨nis 536, rfl⟩
  | .compound_statement'nt => some ⟨nis 71, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .assignment_expression'nt => some ⟨nis 532, rfl⟩
  | .asm_statement'nt => some ⟨nis 70, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_599`. -/
def goto_Ninit_Nis_599 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 598, rfl⟩
  | .statement_safe'nt => some ⟨nis 65, rfl⟩
  | .statement_dangerous'nt => some ⟨nis 125, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .selection_statement_safe'nt => some ⟨nis 76, rfl⟩
  | .selection_statement_dangerous'nt => some ⟨nis 144, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_OR_expression'nt => some ⟨nis 557, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 555, rfl⟩
  | .labeled_statement_statement_safe_'nt => some ⟨nis 75, rfl⟩
  | .labeled_statement_statement_dangerous_'nt => some ⟨nis 143, rfl⟩
  | .jump_statement'nt => some ⟨nis 74, rfl⟩
  | .iteration_statement_statement_safe_'nt => some ⟨nis 73, rfl⟩
  | .iteration_statement_statement_dangerous_'nt => some ⟨nis 141, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .expression_statement'nt => some ⟨nis 72, rfl⟩
  | .expression'nt => some ⟨nis 139, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .conditional_expression'nt => some ⟨nis 536, rfl⟩
  | .compound_statement'nt => some ⟨nis 71, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .assignment_expression'nt => some ⟨nis 532, rfl⟩
  | .asm_statement'nt => some ⟨nis 70, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_602`. -/
def goto_Ninit_Nis_602 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 598, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_OR_expression'nt => some ⟨nis 557, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 555, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .expression'nt => some ⟨nis 60, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .conditional_expression'nt => some ⟨nis 536, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .assignment_expression'nt => some ⟨nis 532, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_603`. -/
def goto_Ninit_Nis_603 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 598, rfl⟩
  | .statement_safe'nt => some ⟨nis 61, rfl⟩
  | .statement_dangerous'nt => some ⟨nis 121, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .selection_statement_safe'nt => some ⟨nis 76, rfl⟩
  | .selection_statement_dangerous'nt => some ⟨nis 144, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_OR_expression'nt => some ⟨nis 557, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 555, rfl⟩
  | .labeled_statement_statement_safe_'nt => some ⟨nis 75, rfl⟩
  | .labeled_statement_statement_dangerous_'nt => some ⟨nis 143, rfl⟩
  | .jump_statement'nt => some ⟨nis 74, rfl⟩
  | .iteration_statement_statement_safe_'nt => some ⟨nis 73, rfl⟩
  | .iteration_statement_statement_dangerous_'nt => some ⟨nis 141, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .expression_statement'nt => some ⟨nis 72, rfl⟩
  | .expression'nt => some ⟨nis 139, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .conditional_expression'nt => some ⟨nis 536, rfl⟩
  | .compound_statement'nt => some ⟨nis 71, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .assignment_expression'nt => some ⟨nis 532, rfl⟩
  | .asm_statement'nt => some ⟨nis 70, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_606`. -/
def goto_Ninit_Nis_606 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 598, rfl⟩
  | .statement_safe'nt => some ⟨nis 58, rfl⟩
  | .statement_dangerous'nt => some ⟨nis 118, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .selection_statement_safe'nt => some ⟨nis 76, rfl⟩
  | .selection_statement_dangerous'nt => some ⟨nis 144, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_OR_expression'nt => some ⟨nis 557, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 555, rfl⟩
  | .labeled_statement_statement_safe_'nt => some ⟨nis 75, rfl⟩
  | .labeled_statement_statement_dangerous_'nt => some ⟨nis 143, rfl⟩
  | .jump_statement'nt => some ⟨nis 74, rfl⟩
  | .iteration_statement_statement_safe_'nt => some ⟨nis 73, rfl⟩
  | .iteration_statement_statement_dangerous_'nt => some ⟨nis 141, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .expression_statement'nt => some ⟨nis 72, rfl⟩
  | .expression'nt => some ⟨nis 139, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .conditional_expression'nt => some ⟨nis 536, rfl⟩
  | .compound_statement'nt => some ⟨nis 71, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .assignment_expression'nt => some ⟨nis 532, rfl⟩
  | .asm_statement'nt => some ⟨nis 70, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_609`. -/
def goto_Ninit_Nis_609 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 598, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_OR_expression'nt => some ⟨nis 557, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 555, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .expression'nt => some ⟨nis 49, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .conditional_expression'nt => some ⟨nis 536, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .assignment_expression'nt => some ⟨nis 532, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_610`. -/
def goto_Ninit_Nis_610 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 598, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_OR_expression'nt => some ⟨nis 557, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 555, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .expression'nt => some ⟨nis 52, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .conditional_expression'nt => some ⟨nis 536, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .assignment_expression'nt => some ⟨nis 532, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_611`. -/
def goto_Ninit_Nis_611 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 598, rfl⟩
  | .statement_safe'nt => some ⟨nis 53, rfl⟩
  | .statement_dangerous'nt => some ⟨nis 113, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .selection_statement_safe'nt => some ⟨nis 76, rfl⟩
  | .selection_statement_dangerous'nt => some ⟨nis 144, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_OR_expression'nt => some ⟨nis 557, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 555, rfl⟩
  | .labeled_statement_statement_safe_'nt => some ⟨nis 75, rfl⟩
  | .labeled_statement_statement_dangerous_'nt => some ⟨nis 143, rfl⟩
  | .jump_statement'nt => some ⟨nis 74, rfl⟩
  | .iteration_statement_statement_safe_'nt => some ⟨nis 73, rfl⟩
  | .iteration_statement_statement_dangerous_'nt => some ⟨nis 141, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .expression_statement'nt => some ⟨nis 72, rfl⟩
  | .expression'nt => some ⟨nis 139, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .conditional_expression'nt => some ⟨nis 536, rfl⟩
  | .compound_statement'nt => some ⟨nis 71, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .assignment_expression'nt => some ⟨nis 532, rfl⟩
  | .asm_statement'nt => some ⟨nis 70, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_614`. -/
def goto_Ninit_Nis_614 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 598, rfl⟩
  | .statement_safe'nt => some ⟨nis 50, rfl⟩
  | .statement_dangerous'nt => some ⟨nis 110, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .selection_statement_safe'nt => some ⟨nis 76, rfl⟩
  | .selection_statement_dangerous'nt => some ⟨nis 144, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_OR_expression'nt => some ⟨nis 557, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 555, rfl⟩
  | .labeled_statement_statement_safe_'nt => some ⟨nis 75, rfl⟩
  | .labeled_statement_statement_dangerous_'nt => some ⟨nis 143, rfl⟩
  | .jump_statement'nt => some ⟨nis 74, rfl⟩
  | .iteration_statement_statement_safe_'nt => some ⟨nis 73, rfl⟩
  | .iteration_statement_statement_dangerous_'nt => some ⟨nis 141, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .expression_statement'nt => some ⟨nis 72, rfl⟩
  | .expression'nt => some ⟨nis 139, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .conditional_expression'nt => some ⟨nis 536, rfl⟩
  | .compound_statement'nt => some ⟨nis 71, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .assignment_expression'nt => some ⟨nis 532, rfl⟩
  | .asm_statement'nt => some ⟨nis 70, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_617`. -/
def goto_Ninit_Nis_617 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 598, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_OR_expression'nt => some ⟨nis 557, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 555, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .expression'nt => some ⟨nis 45, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .conditional_expression'nt => some ⟨nis 536, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .assignment_expression'nt => some ⟨nis 532, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_618`. -/
def goto_Ninit_Nis_618 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 598, rfl⟩
  | .statement_safe'nt => some ⟨nis 46, rfl⟩
  | .statement_dangerous'nt => some ⟨nis 106, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .selection_statement_safe'nt => some ⟨nis 76, rfl⟩
  | .selection_statement_dangerous'nt => some ⟨nis 144, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_OR_expression'nt => some ⟨nis 557, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 555, rfl⟩
  | .labeled_statement_statement_safe_'nt => some ⟨nis 75, rfl⟩
  | .labeled_statement_statement_dangerous_'nt => some ⟨nis 143, rfl⟩
  | .jump_statement'nt => some ⟨nis 74, rfl⟩
  | .iteration_statement_statement_safe_'nt => some ⟨nis 73, rfl⟩
  | .iteration_statement_statement_dangerous_'nt => some ⟨nis 141, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .expression_statement'nt => some ⟨nis 72, rfl⟩
  | .expression'nt => some ⟨nis 139, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .conditional_expression'nt => some ⟨nis 536, rfl⟩
  | .compound_statement'nt => some ⟨nis 71, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .assignment_expression'nt => some ⟨nis 532, rfl⟩
  | .asm_statement'nt => some ⟨nis 70, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_621`. -/
def goto_Ninit_Nis_621 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 598, rfl⟩
  | .statement_safe'nt => some ⟨nis 43, rfl⟩
  | .statement_dangerous'nt => some ⟨nis 103, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .selection_statement_safe'nt => some ⟨nis 76, rfl⟩
  | .selection_statement_dangerous'nt => some ⟨nis 144, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_OR_expression'nt => some ⟨nis 557, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 555, rfl⟩
  | .labeled_statement_statement_safe_'nt => some ⟨nis 75, rfl⟩
  | .labeled_statement_statement_dangerous_'nt => some ⟨nis 143, rfl⟩
  | .jump_statement'nt => some ⟨nis 74, rfl⟩
  | .iteration_statement_statement_safe_'nt => some ⟨nis 73, rfl⟩
  | .iteration_statement_statement_dangerous_'nt => some ⟨nis 141, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .expression_statement'nt => some ⟨nis 72, rfl⟩
  | .expression'nt => some ⟨nis 139, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .conditional_expression'nt => some ⟨nis 536, rfl⟩
  | .compound_statement'nt => some ⟨nis 71, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .assignment_expression'nt => some ⟨nis 532, rfl⟩
  | .asm_statement'nt => some ⟨nis 70, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_623`. -/
def goto_Ninit_Nis_623 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 598, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_OR_expression'nt => some ⟨nis 557, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 555, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .expression'nt => some ⟨nis 35, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .conditional_expression'nt => some ⟨nis 536, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .assignment_expression'nt => some ⟨nis 532, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_624`. -/
def goto_Ninit_Nis_624 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 598, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_OR_expression'nt => some ⟨nis 557, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 555, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .expression'nt => some ⟨nis 38, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .conditional_expression'nt => some ⟨nis 536, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .assignment_expression'nt => some ⟨nis 532, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_625`. -/
def goto_Ninit_Nis_625 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 598, rfl⟩
  | .statement_safe'nt => some ⟨nis 39, rfl⟩
  | .statement_dangerous'nt => some ⟨nis 99, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .selection_statement_safe'nt => some ⟨nis 76, rfl⟩
  | .selection_statement_dangerous'nt => some ⟨nis 144, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_OR_expression'nt => some ⟨nis 557, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 555, rfl⟩
  | .labeled_statement_statement_safe_'nt => some ⟨nis 75, rfl⟩
  | .labeled_statement_statement_dangerous_'nt => some ⟨nis 143, rfl⟩
  | .jump_statement'nt => some ⟨nis 74, rfl⟩
  | .iteration_statement_statement_safe_'nt => some ⟨nis 73, rfl⟩
  | .iteration_statement_statement_dangerous_'nt => some ⟨nis 141, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .expression_statement'nt => some ⟨nis 72, rfl⟩
  | .expression'nt => some ⟨nis 139, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .conditional_expression'nt => some ⟨nis 536, rfl⟩
  | .compound_statement'nt => some ⟨nis 71, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .assignment_expression'nt => some ⟨nis 532, rfl⟩
  | .asm_statement'nt => some ⟨nis 70, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_628`. -/
def goto_Ninit_Nis_628 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 598, rfl⟩
  | .statement_safe'nt => some ⟨nis 36, rfl⟩
  | .statement_dangerous'nt => some ⟨nis 96, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .selection_statement_safe'nt => some ⟨nis 76, rfl⟩
  | .selection_statement_dangerous'nt => some ⟨nis 144, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_OR_expression'nt => some ⟨nis 557, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 555, rfl⟩
  | .labeled_statement_statement_safe_'nt => some ⟨nis 75, rfl⟩
  | .labeled_statement_statement_dangerous_'nt => some ⟨nis 143, rfl⟩
  | .jump_statement'nt => some ⟨nis 74, rfl⟩
  | .iteration_statement_statement_safe_'nt => some ⟨nis 73, rfl⟩
  | .iteration_statement_statement_dangerous_'nt => some ⟨nis 141, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .expression_statement'nt => some ⟨nis 72, rfl⟩
  | .expression'nt => some ⟨nis 139, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .conditional_expression'nt => some ⟨nis 536, rfl⟩
  | .compound_statement'nt => some ⟨nis 71, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .assignment_expression'nt => some ⟨nis 532, rfl⟩
  | .asm_statement'nt => some ⟨nis 70, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_631`. -/
def goto_Ninit_Nis_631 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 598, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_OR_expression'nt => some ⟨nis 557, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 555, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .expression'nt => some ⟨nis 31, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .conditional_expression'nt => some ⟨nis 536, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .assignment_expression'nt => some ⟨nis 532, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_632`. -/
def goto_Ninit_Nis_632 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 598, rfl⟩
  | .statement_safe'nt => some ⟨nis 32, rfl⟩
  | .statement_dangerous'nt => some ⟨nis 92, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .selection_statement_safe'nt => some ⟨nis 76, rfl⟩
  | .selection_statement_dangerous'nt => some ⟨nis 144, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_OR_expression'nt => some ⟨nis 557, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 555, rfl⟩
  | .labeled_statement_statement_safe_'nt => some ⟨nis 75, rfl⟩
  | .labeled_statement_statement_dangerous_'nt => some ⟨nis 143, rfl⟩
  | .jump_statement'nt => some ⟨nis 74, rfl⟩
  | .iteration_statement_statement_safe_'nt => some ⟨nis 73, rfl⟩
  | .iteration_statement_statement_dangerous_'nt => some ⟨nis 141, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .expression_statement'nt => some ⟨nis 72, rfl⟩
  | .expression'nt => some ⟨nis 139, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .conditional_expression'nt => some ⟨nis 536, rfl⟩
  | .compound_statement'nt => some ⟨nis 71, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .assignment_expression'nt => some ⟨nis 532, rfl⟩
  | .asm_statement'nt => some ⟨nis 70, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_635`. -/
def goto_Ninit_Nis_635 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 598, rfl⟩
  | .statement_safe'nt => some ⟨nis 29, rfl⟩
  | .statement_dangerous'nt => some ⟨nis 89, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .selection_statement_safe'nt => some ⟨nis 76, rfl⟩
  | .selection_statement_dangerous'nt => some ⟨nis 144, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_OR_expression'nt => some ⟨nis 557, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 555, rfl⟩
  | .labeled_statement_statement_safe_'nt => some ⟨nis 75, rfl⟩
  | .labeled_statement_statement_dangerous_'nt => some ⟨nis 143, rfl⟩
  | .jump_statement'nt => some ⟨nis 74, rfl⟩
  | .iteration_statement_statement_safe_'nt => some ⟨nis 73, rfl⟩
  | .iteration_statement_statement_dangerous_'nt => some ⟨nis 141, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .expression_statement'nt => some ⟨nis 72, rfl⟩
  | .expression'nt => some ⟨nis 139, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .conditional_expression'nt => some ⟨nis 536, rfl⟩
  | .compound_statement'nt => some ⟨nis 71, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .assignment_expression'nt => some ⟨nis 532, rfl⟩
  | .asm_statement'nt => some ⟨nis 70, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_638`. -/
def goto_Ninit_Nis_638 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 598, rfl⟩
  | .statement_safe'nt => some ⟨nis 26, rfl⟩
  | .statement_dangerous'nt => some ⟨nis 25, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .selection_statement_safe'nt => some ⟨nis 76, rfl⟩
  | .selection_statement_dangerous'nt => some ⟨nis 144, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_OR_expression'nt => some ⟨nis 557, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 555, rfl⟩
  | .labeled_statement_statement_safe_'nt => some ⟨nis 75, rfl⟩
  | .labeled_statement_statement_dangerous_'nt => some ⟨nis 143, rfl⟩
  | .jump_statement'nt => some ⟨nis 74, rfl⟩
  | .iteration_statement_statement_safe_'nt => some ⟨nis 73, rfl⟩
  | .iteration_statement_statement_dangerous_'nt => some ⟨nis 141, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .expression_statement'nt => some ⟨nis 72, rfl⟩
  | .expression'nt => some ⟨nis 139, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .conditional_expression'nt => some ⟨nis 536, rfl⟩
  | .compound_statement'nt => some ⟨nis 71, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .assignment_expression'nt => some ⟨nis 532, rfl⟩
  | .asm_statement'nt => some ⟨nis 70, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_649`. -/
def goto_Ninit_Nis_649 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 598, rfl⟩
  | .statement_dangerous'nt => some ⟨nis 25, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .selection_statement_dangerous'nt => some ⟨nis 144, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_OR_expression'nt => some ⟨nis 557, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 555, rfl⟩
  | .labeled_statement_statement_dangerous_'nt => some ⟨nis 143, rfl⟩
  | .jump_statement'nt => some ⟨nis 142, rfl⟩
  | .iteration_statement_statement_dangerous_'nt => some ⟨nis 141, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .expression_statement'nt => some ⟨nis 140, rfl⟩
  | .expression'nt => some ⟨nis 139, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .conditional_expression'nt => some ⟨nis 536, rfl⟩
  | .compound_statement'nt => some ⟨nis 137, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .assignment_expression'nt => some ⟨nis 532, rfl⟩
  | .asm_statement'nt => some ⟨nis 136, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_654`. -/
def goto_Ninit_Nis_654 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .unary_operator'nt => some ⟨nis 606, rfl⟩
  | .unary_expression'nt => some ⟨nis 598, rfl⟩
  | .type_specifier'nt => some ⟨nis 481, rfl⟩
  | .type_qualifier_noattr'nt => some ⟨nis 470, rfl⟩
  | .struct_or_union_specifier'nt => some ⟨nis 512, rfl⟩
  | .struct_or_union'nt => some ⟨nis 511, rfl⟩
  | .storage_class_specifier'nt => some ⟨nis 469, rfl⟩
  | .static_assert_declaration'nt => some ⟨nis 251, rfl⟩
  | .statement_dangerous'nt => some ⟨nis 13, rfl⟩
  | .shift_expression'nt => some ⟨nis 585, rfl⟩
  | .selection_statement_dangerous'nt => some ⟨nis 144, rfl⟩
  | .relational_expression'nt => some ⟨nis 567, rfl⟩
  | .primary_expression'nt => some ⟨nis 604, rfl⟩
  | .postfix_expression'nt => some ⟨nis 603, rfl⟩
  | .multiplicative_expression'nt => some ⟨nis 583, rfl⟩
  | .logical_OR_expression'nt => some ⟨nis 557, rfl⟩
  | .logical_AND_expression'nt => some ⟨nis 555, rfl⟩
  | .labeled_statement_statement_dangerous_'nt => some ⟨nis 143, rfl⟩
  | .jump_statement'nt => some ⟨nis 142, rfl⟩
  | .iteration_statement_statement_dangerous_'nt => some ⟨nis 141, rfl⟩
  | .inclusive_OR_expression'nt => some ⟨nis 539, rfl⟩
  | .generic_selection'nt => some ⟨nis 581, rfl⟩
  | .function_specifier'nt => some ⟨nis 468, rfl⟩
  | .expression_statement'nt => some ⟨nis 140, rfl⟩
  | .expression'nt => some ⟨nis 139, rfl⟩
  | .exclusive_OR_expression'nt => some ⟨nis 540, rfl⟩
  | .equality_expression'nt => some ⟨nis 549, rfl⟩
  | .enum_specifier'nt => some ⟨nis 476, rfl⟩
  | .declaration_specifiers'nt => some ⟨nis 237, rfl⟩
  | .declaration'nt => some ⟨nis 12, rfl⟩
  | .conditional_expression'nt => some ⟨nis 536, rfl⟩
  | .compound_statement'nt => some ⟨nis 137, rfl⟩
  | .cast_expression'nt => some ⟨nis 575, rfl⟩
  | .block_item'nt => some ⟨nis 9, rfl⟩
  | .attribute_specifier'nt => some ⟨nis 466, rfl⟩
  | .assignment_expression'nt => some ⟨nis 532, rfl⟩
  | .asm_statement'nt => some ⟨nis 136, rfl⟩
  | .additive_expression'nt => some ⟨nis 564, rfl⟩
  | .AND_expression'nt => some ⟨nis 541, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_661`. -/
def goto_Ninit_Nis_661 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .type_specifier'nt => some ⟨nis 481, rfl⟩
  | .type_qualifier_noattr'nt => some ⟨nis 470, rfl⟩
  | .struct_or_union_specifier'nt => some ⟨nis 512, rfl⟩
  | .struct_or_union'nt => some ⟨nis 511, rfl⟩
  | .storage_class_specifier'nt => some ⟨nis 469, rfl⟩
  | .function_specifier'nt => some ⟨nis 468, rfl⟩
  | .enum_specifier'nt => some ⟨nis 476, rfl⟩
  | .declaration_specifiers'nt => some ⟨nis 465, rfl⟩
  | .attribute_specifier_list'nt => some ⟨nis 388, rfl⟩
  | .attribute_specifier'nt => some ⟨nis 4, rfl⟩
  | _ => none

/-- Row of Coq `goto_table` for state `Ninit_Nis_662`. -/
def goto_Ninit_Nis_662 (nt : nonterminal) : GotoResult nt :=
  match nt with
  | .compound_statement'nt => some ⟨nis 2, rfl⟩
  | _ => none

/-- Coq `goto_table` on non-initial states, keyed by state index. -/
def goto_table_aux (n : Nat) : ∀ nt : nonterminal, GotoResult nt :=
  if n < 332 then
    if n < 166 then
      if n < 83 then
        if n < 41 then
          if n < 20 then
            if n < 10 then
              if n < 5 then
                if n < 2 then
                  if n < 1 then
                    goto_none
                  else
                    goto_none
                else
                  if n < 3 then
                    goto_none
                  else
                    if n < 4 then
                      goto_Ninit_Nis_662
                    else
                      goto_Ninit_Nis_661
              else
                if n < 7 then
                  if n < 6 then
                    goto_none
                  else
                    goto_none
                else
                  if n < 8 then
                    goto_none
                  else
                    if n < 9 then
                      goto_none
                    else
                      goto_none
            else
              if n < 15 then
                if n < 12 then
                  if n < 11 then
                    goto_none
                  else
                    goto_Ninit_Nis_654
                else
                  if n < 13 then
                    goto_none
                  else
                    if n < 14 then
                      goto_none
                    else
                      goto_none
              else
                if n < 17 then
                  if n < 16 then
                    goto_none
                  else
                    goto_Ninit_Nis_649
                else
                  if n < 18 then
                    goto_none
                  else
                    if n < 19 then
                      goto_none
                    else
                      goto_none
          else
            if n < 30 then
              if n < 25 then
                if n < 22 then
                  if n < 21 then
                    goto_none
                  else
                    goto_none
                else
                  if n < 23 then
                    goto_none
                  else
                    if n < 24 then
                      goto_none
                    else
                      goto_none
              else
                if n < 27 then
                  if n < 26 then
                    goto_none
                  else
                    goto_none
                else
                  if n < 28 then
                    goto_Ninit_Nis_638
                  else
                    if n < 29 then
                      goto_none
                    else
                      goto_none
            else
              if n < 35 then
                if n < 32 then
                  if n < 31 then
                    goto_Ninit_Nis_635
                  else
                    goto_none
                else
                  if n < 33 then
                    goto_none
                  else
                    if n < 34 then
                      goto_Ninit_Nis_632
                    else
                      goto_Ninit_Nis_631
              else
                if n < 38 then
                  if n < 36 then
                    goto_none
                  else
                    if n < 37 then
                      goto_none
                    else
                      goto_Ninit_Nis_628
                else
                  if n < 39 then
                    goto_none
                  else
                    if n < 40 then
                      goto_none
                    else
                      goto_Ninit_Nis_625
        else
          if n < 62 then
            if n < 51 then
              if n < 46 then
                if n < 43 then
                  if n < 42 then
                    goto_Ninit_Nis_624
                  else
                    goto_Ninit_Nis_623
                else
                  if n < 44 then
                    goto_none
                  else
                    if n < 45 then
                      goto_Ninit_Nis_621
                    else
                      goto_none
              else
                if n < 48 then
                  if n < 47 then
                    goto_none
                  else
                    goto_Ninit_Nis_618
                else
                  if n < 49 then
                    goto_Ninit_Nis_617
                  else
                    if n < 50 then
                      goto_none
                    else
                      goto_none
            else
              if n < 56 then
                if n < 53 then
                  if n < 52 then
                    goto_Ninit_Nis_614
                  else
                    goto_none
                else
                  if n < 54 then
                    goto_none
                  else
                    if n < 55 then
                      goto_Ninit_Nis_611
                    else
                      goto_Ninit_Nis_610
              else
                if n < 59 then
                  if n < 57 then
                    goto_Ninit_Nis_609
                  else
                    if n < 58 then
                      goto_none
                    else
                      goto_none
                else
                  if n < 60 then
                    goto_Ninit_Nis_606
                  else
                    if n < 61 then
                      goto_none
                    else
                      goto_none
          else
            if n < 72 then
              if n < 67 then
                if n < 64 then
                  if n < 63 then
                    goto_Ninit_Nis_603
                  else
                    goto_Ninit_Nis_602
                else
                  if n < 65 then
                    goto_none
                  else
                    if n < 66 then
                      goto_none
                    else
                      goto_Ninit_Nis_599
              else
                if n < 69 then
                  if n < 68 then
                    goto_none
                  else
                    goto_none
                else
                  if n < 70 then
                    goto_none
                  else
                    if n < 71 then
                      goto_none
                    else
                      goto_none
            else
              if n < 77 then
                if n < 74 then
                  if n < 73 then
                    goto_none
                  else
                    goto_none
                else
                  if n < 75 then
                    goto_none
                  else
                    if n < 76 then
                      goto_none
                    else
                      goto_none
              else
                if n < 80 then
                  if n < 78 then
                    goto_none
                  else
                    if n < 79 then
                      goto_Ninit_Nis_587
                    else
                      goto_none
                else
                  if n < 81 then
                    goto_Ninit_Nis_585
                  else
                    if n < 82 then
                      goto_Ninit_Nis_584
                    else
                      goto_none
      else
        if n < 124 then
          if n < 103 then
            if n < 93 then
              if n < 88 then
                if n < 85 then
                  if n < 84 then
                    goto_none
                  else
                    goto_none
                else
                  if n < 86 then
                    goto_none
                  else
                    if n < 87 then
                      goto_Ninit_Nis_579
                    else
                      goto_none
              else
                if n < 90 then
                  if n < 89 then
                    goto_none
                  else
                    goto_none
                else
                  if n < 91 then
                    goto_Ninit_Nis_575
                  else
                    if n < 92 then
                      goto_none
                    else
                      goto_none
            else
              if n < 98 then
                if n < 95 then
                  if n < 94 then
                    goto_Ninit_Nis_572
                  else
                    goto_Ninit_Nis_571
                else
                  if n < 96 then
                    goto_none
                  else
                    if n < 97 then
                      goto_none
                    else
                      goto_Ninit_Nis_568
              else
                if n < 100 then
                  if n < 99 then
                    goto_none
                  else
                    goto_none
                else
                  if n < 101 then
                    goto_Ninit_Nis_565
                  else
                    if n < 102 then
                      goto_Ninit_Nis_564
                    else
                      goto_Ninit_Nis_563
          else
            if n < 113 then
              if n < 108 then
                if n < 105 then
                  if n < 104 then
                    goto_none
                  else
                    goto_Ninit_Nis_561
                else
                  if n < 106 then
                    goto_none
                  else
                    if n < 107 then
                      goto_none
                    else
                      goto_Ninit_Nis_558
              else
                if n < 110 then
                  if n < 109 then
                    goto_Ninit_Nis_557
                  else
                    goto_none
                else
                  if n < 111 then
                    goto_none
                  else
                    if n < 112 then
                      goto_Ninit_Nis_554
                    else
                      goto_none
            else
              if n < 118 then
                if n < 115 then
                  if n < 114 then
                    goto_none
                  else
                    goto_Ninit_Nis_551
                else
                  if n < 116 then
                    goto_Ninit_Nis_550
                  else
                    if n < 117 then
                      goto_Ninit_Nis_549
                    else
                      goto_none
              else
                if n < 121 then
                  if n < 119 then
                    goto_none
                  else
                    if n < 120 then
                      goto_Ninit_Nis_546
                    else
                      goto_none
                else
                  if n < 122 then
                    goto_none
                  else
                    if n < 123 then
                      goto_Ninit_Nis_543
                    else
                      goto_Ninit_Nis_542
        else
          if n < 145 then
            if n < 134 then
              if n < 129 then
                if n < 126 then
                  if n < 125 then
                    goto_none
                  else
                    goto_none
                else
                  if n < 127 then
                    goto_Ninit_Nis_539
                  else
                    if n < 128 then
                      goto_none
                    else
                      goto_none
              else
                if n < 131 then
                  if n < 130 then
                    goto_none
                  else
                    goto_none
                else
                  if n < 132 then
                    goto_none
                  else
                    if n < 133 then
                      goto_Ninit_Nis_533
                    else
                      goto_none
            else
              if n < 139 then
                if n < 136 then
                  if n < 135 then
                    goto_none
                  else
                    goto_none
                else
                  if n < 137 then
                    goto_none
                  else
                    if n < 138 then
                      goto_none
                    else
                      goto_none
              else
                if n < 142 then
                  if n < 140 then
                    goto_none
                  else
                    if n < 141 then
                      goto_none
                    else
                      goto_none
                else
                  if n < 143 then
                    goto_none
                  else
                    if n < 144 then
                      goto_none
                    else
                      goto_none
          else
            if n < 155 then
              if n < 150 then
                if n < 147 then
                  if n < 146 then
                    goto_none
                  else
                    goto_none
                else
                  if n < 148 then
                    goto_none
                  else
                    if n < 149 then
                      goto_none
                    else
                      goto_none
              else
                if n < 152 then
                  if n < 151 then
                    goto_none
                  else
                    goto_none
                else
                  if n < 153 then
                    goto_Ninit_Nis_513
                  else
                    if n < 154 then
                      goto_none
                    else
                      goto_Ninit_Nis_511
            else
              if n < 160 then
                if n < 157 then
                  if n < 156 then
                    goto_none
                  else
                    goto_Ninit_Nis_509
                else
                  if n < 158 then
                    goto_none
                  else
                    if n < 159 then
                      goto_none
                    else
                      goto_none
              else
                if n < 163 then
                  if n < 161 then
                    goto_Ninit_Nis_505
                  else
                    if n < 162 then
                      goto_none
                    else
                      goto_none
                else
                  if n < 164 then
                    goto_none
                  else
                    if n < 165 then
                      goto_Ninit_Nis_501
                    else
                      goto_none
    else
      if n < 249 then
        if n < 207 then
          if n < 186 then
            if n < 176 then
              if n < 171 then
                if n < 168 then
                  if n < 167 then
                    goto_none
                  else
                    goto_none
                else
                  if n < 169 then
                    goto_none
                  else
                    if n < 170 then
                      goto_Ninit_Nis_496
                    else
                      goto_Ninit_Nis_495
              else
                if n < 173 then
                  if n < 172 then
                    goto_none
                  else
                    goto_none
                else
                  if n < 174 then
                    goto_none
                  else
                    if n < 175 then
                      goto_none
                    else
                      goto_Ninit_Nis_490
            else
              if n < 181 then
                if n < 178 then
                  if n < 177 then
                    goto_Ninit_Nis_489
                  else
                    goto_Ninit_Nis_488
                else
                  if n < 179 then
                    goto_none
                  else
                    if n < 180 then
                      goto_none
                    else
                      goto_Ninit_Nis_485
              else
                if n < 183 then
                  if n < 182 then
                    goto_none
                  else
                    goto_Ninit_Nis_483
                else
                  if n < 184 then
                    goto_none
                  else
                    if n < 185 then
                      goto_none
                    else
                      goto_Ninit_Nis_480
          else
            if n < 196 then
              if n < 191 then
                if n < 188 then
                  if n < 187 then
                    goto_none
                  else
                    goto_Ninit_Nis_478
                else
                  if n < 189 then
                    goto_Ninit_Nis_477
                  else
                    if n < 190 then
                      goto_Ninit_Nis_476
                    else
                      goto_Ninit_Nis_475
              else
                if n < 193 then
                  if n < 192 then
                    goto_Ninit_Nis_474
                  else
                    goto_none
                else
                  if n < 194 then
                    goto_Ninit_Nis_472
                  else
                    if n < 195 then
                      goto_Ninit_Nis_471
                    else
                      goto_Ninit_Nis_470
            else
              if n < 201 then
                if n < 198 then
                  if n < 197 then
                    goto_Ninit_Nis_469
                  else
                    goto_Ninit_Nis_468
                else
                  if n < 199 then
                    goto_none
                  else
                    if n < 200 then
                      goto_none
                    else
                      goto_none
              else
                if n < 204 then
                  if n < 202 then
                    goto_none
                  else
                    if n < 203 then
                      goto_Ninit_Nis_463
                    else
                      goto_none
                else
                  if n < 205 then
                    goto_Ninit_Nis_461
                  else
                    if n < 206 then
                      goto_none
                    else
                      goto_Ninit_Nis_459
        else
          if n < 228 then
            if n < 217 then
              if n < 212 then
                if n < 209 then
                  if n < 208 then
                    goto_none
                  else
                    goto_Ninit_Nis_457
                else
                  if n < 210 then
                    goto_none
                  else
                    if n < 211 then
                      goto_Ninit_Nis_455
                    else
                      goto_none
              else
                if n < 214 then
                  if n < 213 then
                    goto_Ninit_Nis_453
                  else
                    goto_none
                else
                  if n < 215 then
                    goto_Ninit_Nis_451
                  else
                    if n < 216 then
                      goto_none
                    else
                      goto_Ninit_Nis_449
            else
              if n < 222 then
                if n < 219 then
                  if n < 218 then
                    goto_none
                  else
                    goto_Ninit_Nis_447
                else
                  if n < 220 then
                    goto_none
                  else
                    if n < 221 then
                      goto_Ninit_Nis_445
                    else
                      goto_none
              else
                if n < 225 then
                  if n < 223 then
                    goto_none
                  else
                    if n < 224 then
                      goto_none
                    else
                      goto_none
                else
                  if n < 226 then
                    goto_Ninit_Nis_440
                  else
                    if n < 227 then
                      goto_none
                    else
                      goto_Ninit_Nis_438
          else
            if n < 238 then
              if n < 233 then
                if n < 230 then
                  if n < 229 then
                    goto_none
                  else
                    goto_Ninit_Nis_436
                else
                  if n < 231 then
                    goto_none
                  else
                    if n < 232 then
                      goto_Ninit_Nis_434
                    else
                      goto_none
              else
                if n < 235 then
                  if n < 234 then
                    goto_Ninit_Nis_432
                  else
                    goto_none
                else
                  if n < 236 then
                    goto_Ninit_Nis_430
                  else
                    if n < 237 then
                      goto_Ninit_Nis_429
                    else
                      goto_Ninit_Nis_428
            else
              if n < 243 then
                if n < 240 then
                  if n < 239 then
                    goto_Ninit_Nis_427
                  else
                    goto_none
                else
                  if n < 241 then
                    goto_none
                  else
                    if n < 242 then
                      goto_Ninit_Nis_424
                    else
                      goto_none
              else
                if n < 246 then
                  if n < 244 then
                    goto_none
                  else
                    if n < 245 then
                      goto_Ninit_Nis_421
                    else
                      goto_none
                else
                  if n < 247 then
                    goto_none
                  else
                    if n < 248 then
                      goto_none
                    else
                      goto_Ninit_Nis_417
      else
        if n < 290 then
          if n < 269 then
            if n < 259 then
              if n < 254 then
                if n < 251 then
                  if n < 250 then
                    goto_none
                  else
                    goto_none
                else
                  if n < 252 then
                    goto_none
                  else
                    if n < 253 then
                      goto_none
                    else
                      goto_none
              else
                if n < 256 then
                  if n < 255 then
                    goto_Ninit_Nis_411
                  else
                    goto_none
                else
                  if n < 257 then
                    goto_none
                  else
                    if n < 258 then
                      goto_none
                    else
                      goto_none
            else
              if n < 264 then
                if n < 261 then
                  if n < 260 then
                    goto_none
                  else
                    goto_none
                else
                  if n < 262 then
                    goto_none
                  else
                    if n < 263 then
                      goto_none
                    else
                      goto_none
              else
                if n < 266 then
                  if n < 265 then
                    goto_none
                  else
                    goto_none
                else
                  if n < 267 then
                    goto_none
                  else
                    if n < 268 then
                      goto_none
                    else
                      goto_none
          else
            if n < 279 then
              if n < 274 then
                if n < 271 then
                  if n < 270 then
                    goto_Ninit_Nis_395
                  else
                    goto_none
                else
                  if n < 272 then
                    goto_none
                  else
                    if n < 273 then
                      goto_none
                    else
                      goto_none
              else
                if n < 276 then
                  if n < 275 then
                    goto_none
                  else
                    goto_Ninit_Nis_389
                else
                  if n < 277 then
                    goto_none
                  else
                    if n < 278 then
                      goto_none
                    else
                      goto_none
            else
              if n < 284 then
                if n < 281 then
                  if n < 280 then
                    goto_none
                  else
                    goto_Ninit_Nis_384
                else
                  if n < 282 then
                    goto_none
                  else
                    if n < 283 then
                      goto_none
                    else
                      goto_none
              else
                if n < 287 then
                  if n < 285 then
                    goto_Ninit_Nis_380
                  else
                    if n < 286 then
                      goto_none
                    else
                      goto_Ninit_Nis_378
                else
                  if n < 288 then
                    goto_none
                  else
                    if n < 289 then
                      goto_Ninit_Nis_376
                    else
                      goto_none
        else
          if n < 311 then
            if n < 300 then
              if n < 295 then
                if n < 292 then
                  if n < 291 then
                    goto_none
                  else
                    goto_Ninit_Nis_373
                else
                  if n < 293 then
                    goto_Ninit_Nis_372
                  else
                    if n < 294 then
                      goto_none
                    else
                      goto_none
              else
                if n < 297 then
                  if n < 296 then
                    goto_none
                  else
                    goto_Ninit_Nis_368
                else
                  if n < 298 then
                    goto_none
                  else
                    if n < 299 then
                      goto_none
                    else
                      goto_none
            else
              if n < 305 then
                if n < 302 then
                  if n < 301 then
                    goto_none
                  else
                    goto_Ninit_Nis_363
                else
                  if n < 303 then
                    goto_none
                  else
                    if n < 304 then
                      goto_none
                    else
                      goto_Ninit_Nis_360
              else
                if n < 308 then
                  if n < 306 then
                    goto_none
                  else
                    if n < 307 then
                      goto_Ninit_Nis_358
                    else
                      goto_none
                else
                  if n < 309 then
                    goto_none
                  else
                    if n < 310 then
                      goto_none
                    else
                      goto_none
          else
            if n < 321 then
              if n < 316 then
                if n < 313 then
                  if n < 312 then
                    goto_Ninit_Nis_353
                  else
                    goto_none
                else
                  if n < 314 then
                    goto_none
                  else
                    if n < 315 then
                      goto_none
                    else
                      goto_none
              else
                if n < 318 then
                  if n < 317 then
                    goto_Ninit_Nis_348
                  else
                    goto_none
                else
                  if n < 319 then
                    goto_none
                  else
                    if n < 320 then
                      goto_none
                    else
                      goto_none
            else
              if n < 326 then
                if n < 323 then
                  if n < 322 then
                    goto_Ninit_Nis_343
                  else
                    goto_none
                else
                  if n < 324 then
                    goto_Ninit_Nis_341
                  else
                    if n < 325 then
                      goto_none
                    else
                      goto_none
              else
                if n < 329 then
                  if n < 327 then
                    goto_none
                  else
                    if n < 328 then
                      goto_Ninit_Nis_337
                    else
                      goto_none
                else
                  if n < 330 then
                    goto_none
                  else
                    if n < 331 then
                      goto_Ninit_Nis_334
                    else
                      goto_none
  else
    if n < 498 then
      if n < 415 then
        if n < 373 then
          if n < 352 then
            if n < 342 then
              if n < 337 then
                if n < 334 then
                  if n < 333 then
                    goto_none
                  else
                    goto_Ninit_Nis_331
                else
                  if n < 335 then
                    goto_none
                  else
                    if n < 336 then
                      goto_none
                    else
                      goto_none
              else
                if n < 339 then
                  if n < 338 then
                    goto_Ninit_Nis_327
                  else
                    goto_none
                else
                  if n < 340 then
                    goto_none
                  else
                    if n < 341 then
                      goto_none
                    else
                      goto_Ninit_Nis_323
            else
              if n < 347 then
                if n < 344 then
                  if n < 343 then
                    goto_none
                  else
                    goto_none
                else
                  if n < 345 then
                    goto_none
                  else
                    if n < 346 then
                      goto_none
                    else
                      goto_Ninit_Nis_318
              else
                if n < 349 then
                  if n < 348 then
                    goto_none
                  else
                    goto_none
                else
                  if n < 350 then
                    goto_none
                  else
                    if n < 351 then
                      goto_none
                    else
                      goto_none
          else
            if n < 362 then
              if n < 357 then
                if n < 354 then
                  if n < 353 then
                    goto_none
                  else
                    goto_none
                else
                  if n < 355 then
                    goto_none
                  else
                    if n < 356 then
                      goto_none
                    else
                      goto_none
              else
                if n < 359 then
                  if n < 358 then
                    goto_Ninit_Nis_307
                  else
                    goto_Ninit_Nis_306
                else
                  if n < 360 then
                    goto_Ninit_Nis_305
                  else
                    if n < 361 then
                      goto_none
                    else
                      goto_none
            else
              if n < 367 then
                if n < 364 then
                  if n < 363 then
                    goto_none
                  else
                    goto_none
                else
                  if n < 365 then
                    goto_none
                  else
                    if n < 366 then
                      goto_Ninit_Nis_299
                    else
                      goto_Ninit_Nis_298
              else
                if n < 370 then
                  if n < 368 then
                    goto_none
                  else
                    if n < 369 then
                      goto_none
                    else
                      goto_Ninit_Nis_295
                else
                  if n < 371 then
                    goto_none
                  else
                    if n < 372 then
                      goto_none
                    else
                      goto_Ninit_Nis_292
        else
          if n < 394 then
            if n < 383 then
              if n < 378 then
                if n < 375 then
                  if n < 374 then
                    goto_none
                  else
                    goto_none
                else
                  if n < 376 then
                    goto_none
                  else
                    if n < 377 then
                      goto_none
                    else
                      goto_Ninit_Nis_287
              else
                if n < 380 then
                  if n < 379 then
                    goto_none
                  else
                    goto_none
                else
                  if n < 381 then
                    goto_none
                  else
                    if n < 382 then
                      goto_none
                    else
                      goto_none
            else
              if n < 388 then
                if n < 385 then
                  if n < 384 then
                    goto_none
                  else
                    goto_none
                else
                  if n < 386 then
                    goto_none
                  else
                    if n < 387 then
                      goto_none
                    else
                      goto_none
              else
                if n < 391 then
                  if n < 389 then
                    goto_none
                  else
                    if n < 390 then
                      goto_Ninit_Nis_275
                    else
                      goto_none
                else
                  if n < 392 then
                    goto_Ninit_Nis_273
                  else
                    if n < 393 then
                      goto_none
                    else
                      goto_none
          else
            if n < 404 then
              if n < 399 then
                if n < 396 then
                  if n < 395 then
                    goto_none
                  else
                    goto_none
                else
                  if n < 397 then
                    goto_none
                  else
                    if n < 398 then
                      goto_none
                    else
                      goto_none
              else
                if n < 401 then
                  if n < 400 then
                    goto_none
                  else
                    goto_Ninit_Nis_264
                else
                  if n < 402 then
                    goto_Ninit_Nis_263
                  else
                    if n < 403 then
                      goto_none
                    else
                      goto_none
            else
              if n < 409 then
                if n < 406 then
                  if n < 405 then
                    goto_none
                  else
                    goto_none
                else
                  if n < 407 then
                    goto_none
                  else
                    if n < 408 then
                      goto_Ninit_Nis_257
                    else
                      goto_Ninit_Nis_256
              else
                if n < 412 then
                  if n < 410 then
                    goto_Ninit_Nis_255
                  else
                    if n < 411 then
                      goto_none
                    else
                      goto_none
                else
                  if n < 413 then
                    goto_none
                  else
                    if n < 414 then
                      goto_none
                    else
                      goto_none
      else
        if n < 456 then
          if n < 435 then
            if n < 425 then
              if n < 420 then
                if n < 417 then
                  if n < 416 then
                    goto_none
                  else
                    goto_none
                else
                  if n < 418 then
                    goto_none
                  else
                    if n < 419 then
                      goto_none
                    else
                      goto_none
              else
                if n < 422 then
                  if n < 421 then
                    goto_Ninit_Nis_244
                  else
                    goto_Ninit_Nis_243
                else
                  if n < 423 then
                    goto_none
                  else
                    if n < 424 then
                      goto_none
                    else
                      goto_none
            else
              if n < 430 then
                if n < 427 then
                  if n < 426 then
                    goto_none
                  else
                    goto_none
                else
                  if n < 428 then
                    goto_Ninit_Nis_237
                  else
                    if n < 429 then
                      goto_Ninit_Nis_236
                    else
                      goto_Ninit_Nis_235
              else
                if n < 432 then
                  if n < 431 then
                    goto_none
                  else
                    goto_none
                else
                  if n < 433 then
                    goto_none
                  else
                    if n < 434 then
                      goto_none
                    else
                      goto_Ninit_Nis_230
          else
            if n < 445 then
              if n < 440 then
                if n < 437 then
                  if n < 436 then
                    goto_none
                  else
                    goto_Ninit_Nis_228
                else
                  if n < 438 then
                    goto_none
                  else
                    if n < 439 then
                      goto_none
                    else
                      goto_none
              else
                if n < 442 then
                  if n < 441 then
                    goto_none
                  else
                    goto_none
                else
                  if n < 443 then
                    goto_none
                  else
                    if n < 444 then
                      goto_none
                    else
                      goto_Ninit_Nis_220
            else
              if n < 450 then
                if n < 447 then
                  if n < 446 then
                    goto_Ninit_Nis_219
                  else
                    goto_none
                else
                  if n < 448 then
                    goto_none
                  else
                    if n < 449 then
                      goto_none
                    else
                      goto_none
              else
                if n < 453 then
                  if n < 451 then
                    goto_none
                  else
                    if n < 452 then
                      goto_Ninit_Nis_213
                    else
                      goto_Ninit_Nis_212
                else
                  if n < 454 then
                    goto_Ninit_Nis_211
                  else
                    if n < 455 then
                      goto_none
                    else
                      goto_Ninit_Nis_209
        else
          if n < 477 then
            if n < 466 then
              if n < 461 then
                if n < 458 then
                  if n < 457 then
                    goto_Ninit_Nis_208
                  else
                    goto_none
                else
                  if n < 459 then
                    goto_none
                  else
                    if n < 460 then
                      goto_Ninit_Nis_205
                    else
                      goto_none
              else
                if n < 463 then
                  if n < 462 then
                    goto_none
                  else
                    goto_none
                else
                  if n < 464 then
                    goto_none
                  else
                    if n < 465 then
                      goto_none
                    else
                      goto_none
            else
              if n < 471 then
                if n < 468 then
                  if n < 467 then
                    goto_Ninit_Nis_198
                  else
                    goto_none
                else
                  if n < 469 then
                    goto_Ninit_Nis_196
                  else
                    if n < 470 then
                      goto_Ninit_Nis_195
                    else
                      goto_Ninit_Nis_194
              else
                if n < 474 then
                  if n < 472 then
                    goto_none
                  else
                    if n < 473 then
                      goto_none
                    else
                      goto_none
                else
                  if n < 475 then
                    goto_none
                  else
                    if n < 476 then
                      goto_none
                    else
                      goto_none
          else
            if n < 487 then
              if n < 482 then
                if n < 479 then
                  if n < 478 then
                    goto_Ninit_Nis_187
                  else
                    goto_Ninit_Nis_186
                else
                  if n < 480 then
                    goto_Ninit_Nis_185
                  else
                    if n < 481 then
                      goto_Ninit_Nis_184
                    else
                      goto_Ninit_Nis_183
              else
                if n < 484 then
                  if n < 483 then
                    goto_none
                  else
                    goto_none
                else
                  if n < 485 then
                    goto_none
                  else
                    if n < 486 then
                      goto_none
                    else
                      goto_none
            else
              if n < 492 then
                if n < 489 then
                  if n < 488 then
                    goto_none
                  else
                    goto_none
                else
                  if n < 490 then
                    goto_none
                  else
                    if n < 491 then
                      goto_Ninit_Nis_174
                    else
                      goto_none
              else
                if n < 495 then
                  if n < 493 then
                    goto_Ninit_Nis_172
                  else
                    if n < 494 then
                      goto_Ninit_Nis_171
                    else
                      goto_none
                else
                  if n < 496 then
                    goto_none
                  else
                    if n < 497 then
                      goto_none
                    else
                      goto_none
    else
      if n < 581 then
        if n < 539 then
          if n < 518 then
            if n < 508 then
              if n < 503 then
                if n < 500 then
                  if n < 499 then
                    goto_none
                  else
                    goto_none
                else
                  if n < 501 then
                    goto_Ninit_Nis_164
                  else
                    if n < 502 then
                      goto_Ninit_Nis_163
                    else
                      goto_none
              else
                if n < 505 then
                  if n < 504 then
                    goto_Ninit_Nis_161
                  else
                    goto_none
                else
                  if n < 506 then
                    goto_none
                  else
                    if n < 507 then
                      goto_none
                    else
                      goto_Ninit_Nis_157
            else
              if n < 513 then
                if n < 510 then
                  if n < 509 then
                    goto_Ninit_Nis_156
                  else
                    goto_none
                else
                  if n < 511 then
                    goto_none
                  else
                    if n < 512 then
                      goto_Ninit_Nis_153
                    else
                      goto_none
              else
                if n < 515 then
                  if n < 514 then
                    goto_Ninit_Nis_151
                  else
                    goto_none
                else
                  if n < 516 then
                    goto_Ninit_Nis_149
                  else
                    if n < 517 then
                      goto_none
                    else
                      goto_none
          else
            if n < 528 then
              if n < 523 then
                if n < 520 then
                  if n < 519 then
                    goto_none
                  else
                    goto_none
                else
                  if n < 521 then
                    goto_none
                  else
                    if n < 522 then
                      goto_none
                    else
                      goto_none
              else
                if n < 525 then
                  if n < 524 then
                    goto_Ninit_Nis_141
                  else
                    goto_none
                else
                  if n < 526 then
                    goto_Ninit_Nis_139
                  else
                    if n < 527 then
                      goto_none
                    else
                      goto_none
            else
              if n < 533 then
                if n < 530 then
                  if n < 529 then
                    goto_none
                  else
                    goto_none
                else
                  if n < 531 then
                    goto_none
                  else
                    if n < 532 then
                      goto_Ninit_Nis_133
                    else
                      goto_none
              else
                if n < 536 then
                  if n < 534 then
                    goto_none
                  else
                    if n < 535 then
                      goto_Ninit_Nis_130
                    else
                      goto_none
                else
                  if n < 537 then
                    goto_none
                  else
                    if n < 538 then
                      goto_Ninit_Nis_127
                    else
                      goto_none
        else
          if n < 560 then
            if n < 549 then
              if n < 544 then
                if n < 541 then
                  if n < 540 then
                    goto_none
                  else
                    goto_none
                else
                  if n < 542 then
                    goto_none
                  else
                    if n < 543 then
                      goto_none
                    else
                      goto_Ninit_Nis_121
              else
                if n < 546 then
                  if n < 545 then
                    goto_none
                  else
                    goto_none
                else
                  if n < 547 then
                    goto_Ninit_Nis_118
                  else
                    if n < 548 then
                      goto_none
                    else
                      goto_Ninit_Nis_116
            else
              if n < 554 then
                if n < 551 then
                  if n < 550 then
                    goto_none
                  else
                    goto_Ninit_Nis_114
                else
                  if n < 552 then
                    goto_none
                  else
                    if n < 553 then
                      goto_Ninit_Nis_112
                    else
                      goto_none
              else
                if n < 557 then
                  if n < 555 then
                    goto_Ninit_Nis_110
                  else
                    if n < 556 then
                      goto_none
                    else
                      goto_Ninit_Nis_108
                else
                  if n < 558 then
                    goto_none
                  else
                    if n < 559 then
                      goto_none
                    else
                      goto_Ninit_Nis_105
          else
            if n < 570 then
              if n < 565 then
                if n < 562 then
                  if n < 561 then
                    goto_none
                  else
                    goto_Ninit_Nis_103
                else
                  if n < 563 then
                    goto_none
                  else
                    if n < 564 then
                      goto_Ninit_Nis_101
                    else
                      goto_none
              else
                if n < 567 then
                  if n < 566 then
                    goto_none
                  else
                    goto_Ninit_Nis_98
                else
                  if n < 568 then
                    goto_none
                  else
                    if n < 569 then
                      goto_none
                    else
                      goto_Ninit_Nis_95
            else
              if n < 575 then
                if n < 572 then
                  if n < 571 then
                    goto_none
                  else
                    goto_Ninit_Nis_93
                else
                  if n < 573 then
                    goto_none
                  else
                    if n < 574 then
                      goto_Ninit_Nis_91
                    else
                      goto_none
              else
                if n < 578 then
                  if n < 576 then
                    goto_none
                  else
                    if n < 577 then
                      goto_none
                    else
                      goto_Ninit_Nis_87
                else
                  if n < 579 then
                    goto_none
                  else
                    if n < 580 then
                      goto_Ninit_Nis_85
                    else
                      goto_none
      else
        if n < 622 then
          if n < 601 then
            if n < 591 then
              if n < 586 then
                if n < 583 then
                  if n < 582 then
                    goto_none
                  else
                    goto_Ninit_Nis_82
                else
                  if n < 584 then
                    goto_none
                  else
                    if n < 585 then
                      goto_Ninit_Nis_80
                    else
                      goto_none
              else
                if n < 588 then
                  if n < 587 then
                    goto_Ninit_Nis_78
                  else
                    goto_none
                else
                  if n < 589 then
                    goto_none
                  else
                    if n < 590 then
                      goto_none
                    else
                      goto_none
            else
              if n < 596 then
                if n < 593 then
                  if n < 592 then
                    goto_none
                  else
                    goto_none
                else
                  if n < 594 then
                    goto_none
                  else
                    if n < 595 then
                      goto_none
                    else
                      goto_none
              else
                if n < 598 then
                  if n < 597 then
                    goto_none
                  else
                    goto_none
                else
                  if n < 599 then
                    goto_Ninit_Nis_66
                  else
                    if n < 600 then
                      goto_none
                    else
                      goto_Ninit_Nis_64
          else
            if n < 611 then
              if n < 606 then
                if n < 603 then
                  if n < 602 then
                    goto_none
                  else
                    goto_none
                else
                  if n < 604 then
                    goto_none
                  else
                    if n < 605 then
                      goto_none
                    else
                      goto_none
              else
                if n < 608 then
                  if n < 607 then
                    goto_Ninit_Nis_58
                  else
                    goto_Ninit_Nis_57
                else
                  if n < 609 then
                    goto_none
                  else
                    if n < 610 then
                      goto_none
                    else
                      goto_none
            else
              if n < 616 then
                if n < 613 then
                  if n < 612 then
                    goto_none
                  else
                    goto_Ninit_Nis_52
                else
                  if n < 614 then
                    goto_none
                  else
                    if n < 615 then
                      goto_none
                    else
                      goto_none
              else
                if n < 619 then
                  if n < 617 then
                    goto_none
                  else
                    if n < 618 then
                      goto_Ninit_Nis_47
                    else
                      goto_none
                else
                  if n < 620 then
                    goto_none
                  else
                    if n < 621 then
                      goto_none
                    else
                      goto_none
        else
          if n < 643 then
            if n < 632 then
              if n < 627 then
                if n < 624 then
                  if n < 623 then
                    goto_Ninit_Nis_42
                  else
                    goto_none
                else
                  if n < 625 then
                    goto_none
                  else
                    if n < 626 then
                      goto_Ninit_Nis_39
                    else
                      goto_none
              else
                if n < 629 then
                  if n < 628 then
                    goto_none
                  else
                    goto_Ninit_Nis_36
                else
                  if n < 630 then
                    goto_none
                  else
                    if n < 631 then
                      goto_Ninit_Nis_34
                    else
                      goto_none
            else
              if n < 637 then
                if n < 634 then
                  if n < 633 then
                    goto_none
                  else
                    goto_Ninit_Nis_31
                else
                  if n < 635 then
                    goto_Ninit_Nis_30
                  else
                    if n < 636 then
                      goto_none
                    else
                      goto_Ninit_Nis_28
              else
                if n < 640 then
                  if n < 638 then
                    goto_Ninit_Nis_27
                  else
                    if n < 639 then
                      goto_none
                    else
                      goto_none
                else
                  if n < 641 then
                    goto_Ninit_Nis_24
                  else
                    if n < 642 then
                      goto_Ninit_Nis_23
                    else
                      goto_none
          else
            if n < 653 then
              if n < 648 then
                if n < 645 then
                  if n < 644 then
                    goto_none
                  else
                    goto_none
                else
                  if n < 646 then
                    goto_none
                  else
                    if n < 647 then
                      goto_Ninit_Nis_18
                    else
                      goto_none
              else
                if n < 650 then
                  if n < 649 then
                    goto_none
                  else
                    goto_Ninit_Nis_15
                else
                  if n < 651 then
                    goto_none
                  else
                    if n < 652 then
                      goto_none
                    else
                      goto_none
            else
              if n < 658 then
                if n < 655 then
                  if n < 654 then
                    goto_none
                  else
                    goto_Ninit_Nis_10
                else
                  if n < 656 then
                    goto_none
                  else
                    if n < 657 then
                      goto_none
                    else
                      goto_none
              else
                if n < 661 then
                  if n < 659 then
                    goto_none
                  else
                    if n < 660 then
                      goto_none
                    else
                      goto_none
                else
                  if n < 662 then
                    goto_none
                  else
                    if n < 663 then
                      goto_none
                    else
                      goto_none

/-- Coq `goto_table`. -/
def goto_table : state → ∀ nt : nonterminal, GotoResult nt
  | .Init .Init'0 => goto_Init_Init_0
  | .Ninit n => goto_table_aux n.val

end LCC.Cparser.Parser
