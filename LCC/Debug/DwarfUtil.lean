/-
  LCC — Lean C Compiler
  Pure port of CompCert `debug/DwarfUtil.ml`.

  The source utility module is deliberately small but is shared by both
  DWARF printers.  Folds, arithmetic helpers, and the callback-based tree
  walk are structural/pure; the walk uses an explicit finite action stack and
  fuel derived from the entry tree size.  No OCaml-style mutable counters or
  references are retained.
-/
import LCC.Debug.DwarfTypes

namespace LCC
namespace Debug
namespace DwarfUtil

open DwarfTypes

/-! ## Entry construction and tree traversal -/

def new_entry (id : reference) (tag : dw_tag) : dw_entry :=
  { tag := tag, children := [], id := id }

def add_child (entry child : dw_entry) : dw_entry :=
  { entry with children := child :: entry.children }

def add_children (entry : dw_entry) (children : List dw_entry) : dw_entry :=
  { entry with children := entry.children ++ children }

def list_iter_with_next (f : Option reference → dw_entry → Unit) :
    List dw_entry → Unit
  | [] => ()
  | [entry] =>
      let _ := f none entry
      ()
  | entry :: next :: rest =>
      let _ := f (some next.id) entry
      list_iter_with_next f (next :: rest)

/-! Iterate a tree in depth-first order, passing each node's next sibling to
    `f` and calling `g` after that node's subtree.  An explicit fuel budget
    makes the stack traversal structurally terminating; twice the recursive
    entry size is enough for one enter/leave action per node. -/

private inductive walk_action : Type where
  | enter (sibling : Option reference) (entry : dw_entry)
  | leave (entry : dw_entry)

private def child_actions (children : List dw_entry) : List walk_action :=
  let next_siblings : List (Option reference) :=
    (children.drop 1).map (fun child => some child.id) ++ [none]
  (children.zip next_siblings).flatMap fun (child, sibling) =>
    [.enter sibling child, .leave child]

mutual
  private def entry_tree_size : dw_entry → Nat
    | ⟨_, children, _⟩ => 1 + entry_tree_size_list children
  termination_by entry => dw_entry._sizeOf_1 entry
  decreasing_by
    unfold dw_entry._sizeOf_1 dw_entry._sizeOf_2
    dsimp
    omega

  private def entry_tree_size_list : List dw_entry → Nat
    | [] => 0
    | child :: rest => entry_tree_size child + entry_tree_size_list rest
  termination_by entries => dw_entry._sizeOf_2 entries
  decreasing_by
    all_goals
      unfold dw_entry._sizeOf_2
      try unfold dw_entry._sizeOf_1
      dsimp
      omega
end

private def walk_actions (f : Option reference → dw_entry → Unit)
    (g : dw_entry → Unit) : Nat → List walk_action → Unit
  | 0, _ => ()
  | _fuel + 1, [] => ()
  | fuel + 1, .enter sibling entry :: rest =>
      let _ := f sibling entry
      walk_actions f g fuel
        (child_actions entry.children ++ (.leave entry :: rest))
  | fuel + 1, .leave entry :: rest =>
      let _ := g entry
      walk_actions f g fuel rest

def entry_iter_sib (f : Option reference → dw_entry → Unit)
    (g : dw_entry → Unit) (entry : dw_entry) : Unit :=
  walk_actions f g (2 * entry_tree_size entry + 1) [.enter none entry]

/-! `entry_fold` uses the recursive size functions generated for the nested
    `dw_entry`/`List dw_entry` datatype as its well-founded measures.  This
    keeps the fold structural without relying on a partial definition. -/

mutual
  private def entry_fold_entry (f : α → dw_tag → α) (acc : α) : dw_entry → α
    | ⟨tag, children, _⟩ => entry_fold_children f (f acc tag) children
  termination_by entry => dw_entry._sizeOf_1 entry
  decreasing_by
    unfold dw_entry._sizeOf_1 dw_entry._sizeOf_2
    dsimp
    omega

  private def entry_fold_children (f : α → dw_tag → α) (acc : α) :
      List dw_entry → α
    | [] => acc
    | child :: rest => entry_fold_children f (entry_fold_entry f acc child) rest
  termination_by entries => dw_entry._sizeOf_2 entries
  decreasing_by
    all_goals
      unfold dw_entry._sizeOf_2
      try unfold dw_entry._sizeOf_1
      dsimp
      omega
end

def entry_fold (f : α → dw_tag → α) (acc : α) (entry : dw_entry) : α :=
  entry_fold_entry f acc entry

/-! ## DWARF forms and operation codes -/

def code_of_dw_form : dw_form → Int × String
  | .DW_FORM_addr => (0x01, "DW_FORM_addr")
  | .DW_FORM_block2 => (0x03, "DW_FORM_block2")
  | .DW_FORM_block4 => (0x04, "DW_FORM_block4")
  | .DW_FORM_data2 => (0x05, "DW_FORM_data2")
  | .DW_FORM_data4 => (0x06, "DW_FORM_data4")
  | .DW_FORM_data8 => (0x07, "DW_FORM_data8")
  | .DW_FORM_string => (0x08, "DW_FORM_string")
  | .DW_FORM_block => (0x09, "DW_FORM_block")
  | .DW_FORM_block1 => (0x0a, "DW_FORM_block1")
  | .DW_FORM_data1 => (0x0b, "DW_FORM_data1")
  | .DW_FORM_flag => (0x0c, "DW_FORM_flag")
  | .DW_FORM_sdata => (0x0d, "DW_FORM_sdata")
  | .DW_FORM_strp => (0x0e, "DW_FORM_strp")
  | .DW_FORM_udata => (0x0f, "DW_FORM_udata")
  | .DW_FORM_ref_addr => (0x10, "DW_FORM_ref_addr")
  | .DW_FORM_ref1 => (0x11, "DW_FORM_ref1")
  | .DW_FORM_ref2 => (0x12, "DW_FORM_ref2")
  | .DW_FORM_ref4 => (0x13, "DW_FORM_ref4")
  | .DW_FORM_ref8 => (0x14, "DW_FORM_ref8")
  | .DW_FORM_ref_udata => (0x15, "DW_FORM_ref_udata")
  | .DW_FORM_ref_indirect => (0x16, "DW_FORM_ref_indirect")

def dw_form_addr : Int := 0x01
def dw_form_block2 : Int := 0x03
def dw_form_block4 : Int := 0x04
def dw_form_data2 : Int := 0x05
def dw_form_data4 : Int := 0x06
def dw_form_data8 : Int := 0x07
def dw_form_string : Int := 0x08
def dw_form_block : Int := 0x09
def dw_form_block1 : Int := 0x0a
def dw_form_data1 : Int := 0x0b
def dw_form_flag : Int := 0x0c
def dw_form_sdata : Int := 0x0d
def dw_form_strp : Int := 0x0e
def dw_form_udata : Int := 0x0f
def dw_form_ref_addr : Int := 0x10
def dw_form_ref1 : Int := 0x11
def dw_form_ref2 : Int := 0x12
def dw_form_ref4 : Int := 0x13
def dw_form_ref8 : Int := 0x14
def dw_ref_udata : Int := 0x15
def dw_ref_indirect : Int := 0x16

def dw_op_addr : Int := 0x03
def dw_op_plus_uconst : Int := 0x23
def dw_op_reg0 : Int := 0x50
def dw_op_regx : Int := 0x90
def dw_op_bregx : Int := 0x92
def dw_op_piece : Int := 0x93

def string_of_dw_tag : dw_tag → String
  | .DW_TAG_array_type _ => "DW_TAG_array_type"
  | .DW_TAG_compile_unit _ => "DW_TAG_compile_unit"
  | .DW_TAG_base_type _ => "DW_TAG_base_type"
  | .DW_TAG_const_type _ => "DW_TAG_const_type"
  | .DW_TAG_enumeration_type _ => "DW_TAG_enumeration_type"
  | .DW_TAG_enumerator _ => "DW_TAG_enumerator"
  | .DW_TAG_formal_parameter _ => "DW_TAG_formal_parameter"
  | .DW_TAG_label _ => "DW_TAG_label"
  | .DW_TAG_lexical_block _ => "DW_TAG_lexical_block"
  | .DW_TAG_member _ => "DW_TAG_member"
  | .DW_TAG_pointer_type _ => "DW_TAG_pointer_type"
  | .DW_TAG_structure_type _ => "DW_TAG_structure_type"
  | .DW_TAG_subprogram _ => "DW_TAG_subprogram"
  | .DW_TAG_subrange_type _ => "DW_TAG_subrange_type"
  | .DW_TAG_subroutine_type _ => "DW_TAG_subroutine_type"
  | .DW_TAG_typedef _ => "DW_TAG_typedef"
  | .DW_TAG_union_type _ => "DW_TAG_union_type"
  | .DW_TAG_unspecified_parameter _ => "DW_TAG_unspecified_parameter"
  | .DW_TAG_variable _ => "DW_TAG_variable"
  | .DW_TAG_volatile_type _ => "DW_TAG_volatile_type"

/-! ## ULEB128/SLEB128 sizes -/

private def sizeof_uleb128_nat (value : Nat) : Nat :=
  if value < 128 then 1 else 1 + sizeof_uleb128_nat (value / 128)
termination_by value
decreasing_by omega

/-- Number of bytes in the unsigned LEB128 encoding.  DWARF callers supply
    non-negative constants; `toNat` makes that precondition explicit in the
    total Lean function. -/
def sizeof_uleb128 (value : Int) : Int :=
  sizeof_uleb128_nat value.toNat

private def sizeof_sleb128_nat (value : Int) (fuel : Nat) : Nat :=
  match fuel with
  | 0 => 0
  | fuel + 1 =>
      let byte := value % 128
      let next := Int.shiftRight value 7
      if (next = 0 && byte < 64) || (next = -1 && byte >= 64) then
        1
      else
        1 + sizeof_sleb128_nat next fuel

/-- Number of bytes in the signed LEB128 encoding.  The explicit fuel is
    derived from the input magnitude, making the implementation total while
    retaining the source algorithm's arithmetic right-shift termination. -/
def sizeof_sleb128 (value : Int) : Int :=
  sizeof_sleb128_nat value (value.natAbs + 2)

/-! ## Location-expression sizes -/

def size_of_loc_expr : location_expression → Int
  | .DW_OP_bregx a b =>
      1 + sizeof_uleb128 a + sizeof_sleb128 b.toInt
  | .DW_OP_plus_uconst a
  | .DW_OP_piece a =>
      1 + sizeof_uleb128 a
  | .DW_OP_reg i =>
      if i < 32 then 1 else 1 + sizeof_uleb128 i

end DwarfUtil
end Debug
end LCC
