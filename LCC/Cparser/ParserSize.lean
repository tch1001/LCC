/-
  LCC — Lean C Compiler
  A linear size bound for every derivation of the actual C grammar.
  An independent kernel check validates one inequality per production.
-/
import LCC.Cparser.Parser_tables2

namespace LCC.Cparser.Parser

open LCC.MenhirLib

/-- For each symbol, an upper bound on (nodes - 32 * tokens).
    Certificate construction: start at -31, repeatedly raise each lhs
    to at least one plus the sum of the RHS bounds. This computation
    need not be trusted: every constraint is checked below. -/
def nodeOffset : symbol → Int
  | .T _ => -31
  | .NT .asm_operand'nt | .NT .asm_statement'nt | .NT .attribute_specifier'nt
  | .NT .compound_statement'nt | .NT .designation'nt | .NT .designator'nt
  | .NT .direct_abstract_declarator'nt | .NT .enum_specifier'nt
  | .NT .function_definition'nt | .NT .generic_association'nt | .NT .generic_selection'nt
  | .NT .iteration_statement_statement_dangerous_'nt
  | .NT .iteration_statement_statement_safe_'nt | .NT .jump_statement'nt
  | .NT .labeled_statement_statement_dangerous_'nt
  | .NT .labeled_statement_statement_safe_'nt | .NT .selection_statement_dangerous'nt
  | .NT .selection_statement_safe'nt | .NT .static_assert_declaration'nt
  | .NT .struct_or_union_specifier'nt => -31
  | .NT .asm_flags'nt | .NT .asm_operands_ne'nt | .NT .assignment_operator'nt
  | .NT .declaration'nt | .NT .designator_list'nt | .NT .direct_declarator'nt
  | .NT .enumeration_constant'nt | .NT .expression_statement'nt
  | .NT .function_specifier'nt | .NT .gcc_attribute_word'nt | .NT .generic_assoc_list'nt
  | .NT .identifier_list'nt | .NT .pointer'nt | .NT .primary_expression'nt
  | .NT .storage_class_specifier'nt | .NT .struct_declaration'nt
  | .NT .struct_or_union'nt | .NT .translation_unit_file'nt
  | .NT .type_qualifier_noattr'nt | .NT .type_specifier'nt | .NT .unary_operator'nt => -30
  | .NT .abstract_declarator'nt | .NT .declaration_list'nt | .NT .declarator_noattrend'nt
  | .NT .enumerator'nt | .NT .external_declaration'nt | .NT .postfix_expression'nt
  | .NT .statement_dangerous'nt | .NT .statement_safe'nt | .NT .type_qualifier'nt => -29
  | .NT .block_item'nt | .NT .declaration_specifiers'nt | .NT .enumerator_list'nt
  | .NT .specifier_qualifier_list'nt | .NT .translation_unit'nt
  | .NT .type_qualifier_list'nt | .NT .unary_expression'nt => -28
  | .NT .block_item_list'nt | .NT .cast_expression'nt | .NT .declarator'nt
  | .NT .parameter_declaration'nt | .NT .type_name'nt => -27
  | .NT .init_declarator'nt | .NT .multiplicative_expression'nt | .NT .parameter_list'nt
  | .NT .struct_declarator'nt => -26
  | .NT .additive_expression'nt | .NT .init_declarator_list'nt
  | .NT .parameter_type_list'nt | .NT .struct_declarator_list'nt => -25
  | .NT .shift_expression'nt => -24
  | .NT .relational_expression'nt => -23
  | .NT .equality_expression'nt => -22
  | .NT .AND_expression'nt => -21
  | .NT .exclusive_OR_expression'nt => -20
  | .NT .inclusive_OR_expression'nt => -19
  | .NT .logical_AND_expression'nt => -18
  | .NT .logical_OR_expression'nt => -17
  | .NT .conditional_expression'nt => -16
  | .NT .assignment_expression'nt | .NT .constant_expression'nt => -15
  | .NT .argument_expression_list'nt | .NT .c_initializer'nt | .NT .expression'nt => -14
  | .NT .initializer_list'nt => -13
  | .NT .asm_arguments'nt | .NT .asm_attributes'nt | .NT .asm_op_name'nt
  | .NT .asm_operands'nt | .NT .attribute_specifier_list'nt
  | .NT .declaration_specifiers_typespec_opt'nt | .NT .gcc_attribute'nt
  | .NT .struct_declaration_list'nt => 1
  | .NT .gcc_attribute_list'nt => 2

def rhsNodeOffset (rhs : List symbol) : Int := (rhs.map nodeOffset).sum

private def sizeRule (p : production) : Bool :=
  decide (rhsNodeOffset (prod_rhs_rev p) + 1 ≤ nodeOffset (.NT (prod_lhs p)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem checked : (all_list : List production).all sizeRule = true := by
  decide +kernel

theorem production_node_bound (p : production) :
    rhsNodeOffset (prod_rhs_rev p) + 1 ≤ nodeOffset (.NT (prod_lhs p)) :=
  of_decide_eq_true (List.all_eq_true.mp checked p (all_list_forall p))

private theorem size_bound {s : grammar.symbol} {w : List grammar.token}
    (tree : ParseTree grammar s w) :
    (pt_size tree : Int) ≤ 32 * w.length + nodeOffset s := by
  refine ParseTree.rec
    (motive_1 := fun head word t => (pt_size t : Int) ≤ 32 * word.length + nodeOffset head)
    (motive_2 := fun heads word ts => (ptl_size ts : Int) ≤
      32 * word.length + rhsNodeOffset heads)
    ?_ ?_ ?_ ?_ tree
  · intro tok
    change (1 : Int) ≤ 32 * 1 + -31
    decide
  · intro prod word children ih
    have hc : rhsNodeOffset (grammar.prod_rhs_rev prod) + 1 ≤
        nodeOffset (.NT (grammar.prod_lhs prod)) := production_node_bound prod
    rw [pt_size]
    change ((ptl_size children + 1 : Nat) : Int) ≤
      32 * word.length + nodeOffset (.NT (grammar.prod_lhs prod))
    omega
  · change (0 : Int) ≤ 32 * 0 + 0
    decide
  · intro heads xs children head ys child hxs hys
    have hsum : rhsNodeOffset (head :: heads) = nodeOffset head + rhsNodeOffset heads :=
      List.sum_cons
    rw [ptl_size, List.length_append]
    change ((pt_size child + ptl_size children : Nat) : Int) ≤
      32 * ((xs.length + ys.length : Nat) : Int) + rhsNodeOffset (head :: heads)
    rw [hsum]
    omega

/-- This covers every tree, including the empty-file production.
    The EOF token contributes to the length. -/
theorem translation_unit_file_size {word : List token}
    (tree : ParseTree grammar (.NT .translation_unit_file'nt) word) :
    pt_size tree + 30 ≤ 32 * word.length := by
  have h := size_bound tree
  change (pt_size tree : Int) ≤ 32 * word.length + -30 at h
  omega

end LCC.Cparser.Parser
