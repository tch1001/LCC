/-
  LCC — Lean C Compiler
  GENERATED FILE — DO NOT EDIT.
  Regenerate with `tools/translate_parser.py` (translates the
  menhir-generated `cparser/Parser.v` of CompCert).

  The action table of the LR(1) automaton (Coq: `Aut.action_table`).
  Each row that inspects the lookahead becomes its own definition.
-/

import LCC.Cparser.Parser_tables3

set_option linter.unusedVariables false

namespace LCC.Cparser.Parser

open LCC.MenhirLib

/-- Lookahead row of Coq `action_table` for state `Init_Init_0`. -/
def lookahead_Init_Init_0 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VOLATILE't => .Shift_act (nis 663) rfl
  | .VOID't => .Shift_act (nis 662) rfl
  | .UNSIGNED't => .Shift_act (nis 661) rfl
  | .UNION't => .Shift_act (nis 660) rfl
  | .UNDERSCORE_BOOL't => .Shift_act (nis 659) rfl
  | .TYPEDEF_NAME't => .Shift_act (nis 658) rfl
  | .TYPEDEF't => .Shift_act (nis 657) rfl
  | .STRUCT't => .Shift_act (nis 656) rfl
  | .STATIC_ASSERT't => .Shift_act (nis 655) rfl
  | .STATIC't => .Shift_act (nis 488) rfl
  | .SIGNED't => .Shift_act (nis 645) rfl
  | .SHORT't => .Shift_act (nis 644) rfl
  | .SEMICOLON't => .Shift_act (nis 257) rfl
  | .RESTRICT't => .Shift_act (nis 643) rfl
  | .REGISTER't => .Shift_act (nis 486) rfl
  | .PRAGMA't => .Shift_act (nis 256) rfl
  | .PACKED't => .Shift_act (nis 642) rfl
  | .NORETURN't => .Shift_act (nis 485) rfl
  | .LONG't => .Shift_act (nis 639) rfl
  | .INT't => .Shift_act (nis 638) rfl
  | .INLINE't => .Shift_act (nis 484) rfl
  | .FLOAT16't => .Shift_act (nis 627) rfl
  | .FLOAT't => .Shift_act (nis 626) rfl
  | .EXTERN't => .Shift_act (nis 483) rfl
  | .EOF't => .Shift_act (nis 255) rfl
  | .ENUM't => .Shift_act (nis 625) rfl
  | .DOUBLE't => .Shift_act (nis 611) rfl
  | .CONST't => .Shift_act (nis 610) rfl
  | .CHAR't => .Shift_act (nis 609) rfl
  | .AUTO't => .Shift_act (nis 482) rfl
  | .ATTRIBUTE't => .Shift_act (nis 624) rfl
  | .ALIGNAS't => .Shift_act (nis 608) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_9`. -/
def lookahead_Ninit_Nis_9 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .LPAREN't => .Shift_act (nis 654) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_10`. -/
def lookahead_Ninit_Nis_10 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_15`. -/
def lookahead_Ninit_Nis_15 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 646) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_18`. -/
def lookahead_Ninit_Nis_18 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VOLATILE't => .Shift_act (nis 663) rfl
  | .VOID't => .Shift_act (nis 662) rfl
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .UNSIGNED't => .Shift_act (nis 661) rfl
  | .UNION't => .Shift_act (nis 660) rfl
  | .UNDERSCORE_BOOL't => .Shift_act (nis 659) rfl
  | .TYPEDEF_NAME't => .Shift_act (nis 658) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .STRUCT't => .Shift_act (nis 656) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .SIGNED't => .Shift_act (nis 645) rfl
  | .SHORT't => .Shift_act (nis 644) rfl
  | .RESTRICT't => .Shift_act (nis 643) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .PACKED't => .Shift_act (nis 642) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .LONG't => .Shift_act (nis 639) rfl
  | .INT't => .Shift_act (nis 638) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .FLOAT16't => .Shift_act (nis 627) rfl
  | .FLOAT't => .Shift_act (nis 626) rfl
  | .ENUM't => .Shift_act (nis 625) rfl
  | .DOUBLE't => .Shift_act (nis 611) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .CONST't => .Shift_act (nis 610) rfl
  | .CHAR't => .Shift_act (nis 609) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .ATTRIBUTE't => .Shift_act (nis 624) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | .ALIGNAS't => .Shift_act (nis 608) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_22`. -/
def lookahead_Ninit_Nis_22 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .LPAREN't => .Shift_act (nis 641) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_23`. -/
def lookahead_Ninit_Nis_23 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_24`. -/
def lookahead_Ninit_Nis_24 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VOLATILE't => .Shift_act (nis 663) rfl
  | .VOID't => .Shift_act (nis 662) rfl
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .UNSIGNED't => .Shift_act (nis 661) rfl
  | .UNION't => .Shift_act (nis 660) rfl
  | .UNDERSCORE_BOOL't => .Shift_act (nis 659) rfl
  | .TYPEDEF_NAME't => .Shift_act (nis 658) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .STRUCT't => .Shift_act (nis 656) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .SIGNED't => .Shift_act (nis 645) rfl
  | .SHORT't => .Shift_act (nis 644) rfl
  | .RESTRICT't => .Shift_act (nis 643) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .PACKED't => .Shift_act (nis 642) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .LONG't => .Shift_act (nis 639) rfl
  | .INT't => .Shift_act (nis 638) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .FLOAT16't => .Shift_act (nis 627) rfl
  | .FLOAT't => .Shift_act (nis 626) rfl
  | .ENUM't => .Shift_act (nis 625) rfl
  | .DOUBLE't => .Shift_act (nis 611) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .CONST't => .Shift_act (nis 610) rfl
  | .CHAR't => .Shift_act (nis 609) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .ATTRIBUTE't => .Shift_act (nis 624) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | .ALIGNAS't => .Shift_act (nis 608) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_27`. -/
def lookahead_Ninit_Nis_27 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 636) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_28`. -/
def lookahead_Ninit_Nis_28 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VOLATILE't => .Shift_act (nis 663) rfl
  | .VOID't => .Shift_act (nis 662) rfl
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .UNSIGNED't => .Shift_act (nis 661) rfl
  | .UNION't => .Shift_act (nis 660) rfl
  | .UNDERSCORE_BOOL't => .Shift_act (nis 659) rfl
  | .TYPEDEF_NAME't => .Shift_act (nis 658) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .STRUCT't => .Shift_act (nis 656) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .SIGNED't => .Shift_act (nis 645) rfl
  | .SHORT't => .Shift_act (nis 644) rfl
  | .RESTRICT't => .Shift_act (nis 643) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .PACKED't => .Shift_act (nis 642) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .LONG't => .Shift_act (nis 639) rfl
  | .INT't => .Shift_act (nis 638) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .FLOAT16't => .Shift_act (nis 627) rfl
  | .FLOAT't => .Shift_act (nis 626) rfl
  | .ENUM't => .Shift_act (nis 625) rfl
  | .DOUBLE't => .Shift_act (nis 611) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .CONST't => .Shift_act (nis 610) rfl
  | .CHAR't => .Shift_act (nis 609) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .ATTRIBUTE't => .Shift_act (nis 624) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | .ALIGNAS't => .Shift_act (nis 608) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_29`. -/
def lookahead_Ninit_Nis_29 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .LPAREN't => .Shift_act (nis 634) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_30`. -/
def lookahead_Ninit_Nis_30 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_31`. -/
def lookahead_Ninit_Nis_31 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 636) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_33`. -/
def lookahead_Ninit_Nis_33 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .LPAREN't => .Shift_act (nis 630) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_34`. -/
def lookahead_Ninit_Nis_34 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_35`. -/
def lookahead_Ninit_Nis_35 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .LPAREN't => .Shift_act (nis 628) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_36`. -/
def lookahead_Ninit_Nis_36 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VOLATILE't => .Shift_act (nis 663) rfl
  | .VOID't => .Shift_act (nis 662) rfl
  | .UNSIGNED't => .Shift_act (nis 661) rfl
  | .UNION't => .Shift_act (nis 660) rfl
  | .UNDERSCORE_BOOL't => .Shift_act (nis 659) rfl
  | .TYPEDEF_NAME't => .Shift_act (nis 658) rfl
  | .STRUCT't => .Shift_act (nis 656) rfl
  | .SIGNED't => .Shift_act (nis 645) rfl
  | .SHORT't => .Shift_act (nis 644) rfl
  | .RESTRICT't => .Shift_act (nis 643) rfl
  | .PACKED't => .Shift_act (nis 642) rfl
  | .LONG't => .Shift_act (nis 639) rfl
  | .INT't => .Shift_act (nis 638) rfl
  | .FLOAT16't => .Shift_act (nis 627) rfl
  | .FLOAT't => .Shift_act (nis 626) rfl
  | .ENUM't => .Shift_act (nis 625) rfl
  | .DOUBLE't => .Shift_act (nis 611) rfl
  | .CONST't => .Shift_act (nis 610) rfl
  | .CHAR't => .Shift_act (nis 609) rfl
  | .ATTRIBUTE't => .Shift_act (nis 624) rfl
  | .ALIGNAS't => .Shift_act (nis 608) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_39`. -/
def lookahead_Ninit_Nis_39 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .PACKED't => .Shift_act (nis 642) rfl
  | .OTHER_NAME't => .Reduce_act .Prod'attribute_specifier_list'0
  | .LBRACE't => .Reduce_act .Prod'attribute_specifier_list'0
  | .ATTRIBUTE't => .Shift_act (nis 624) rfl
  | .ALIGNAS't => .Shift_act (nis 608) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_40`. -/
def lookahead_Ninit_Nis_40 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .LPAREN't => .Shift_act (nis 623) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_41`. -/
def lookahead_Ninit_Nis_41 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .LPAREN't => .Shift_act (nis 622) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_42`. -/
def lookahead_Ninit_Nis_42 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .RPAREN't => .Reduce_act .Prod'gcc_attribute'0
  | .PACKED't => .Shift_act (nis 621) rfl
  | .OTHER_NAME't => .Shift_act (nis 620) rfl
  | .CONST't => .Shift_act (nis 619) rfl
  | .COMMA't => .Reduce_act .Prod'gcc_attribute'0
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_46`. -/
def lookahead_Ninit_Nis_46 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .RPAREN't => .Reduce_act .Prod'gcc_attribute'1
  | .LPAREN't => .Shift_act (nis 617) rfl
  | .COMMA't => .Reduce_act .Prod'gcc_attribute'1
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_47`. -/
def lookahead_Ninit_Nis_47 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .RPAREN't => .Shift_act (nis 616) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_51`. -/
def lookahead_Ninit_Nis_51 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .LPAREN't => .Shift_act (nis 612) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_52`. -/
def lookahead_Ninit_Nis_52 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VOLATILE't => .Shift_act (nis 663) rfl
  | .VOID't => .Shift_act (nis 662) rfl
  | .UNSIGNED't => .Shift_act (nis 661) rfl
  | .UNION't => .Shift_act (nis 660) rfl
  | .UNDERSCORE_BOOL't => .Shift_act (nis 659) rfl
  | .TYPEDEF_NAME't => .Shift_act (nis 658) rfl
  | .STRUCT't => .Shift_act (nis 656) rfl
  | .SIGNED't => .Shift_act (nis 645) rfl
  | .SHORT't => .Shift_act (nis 644) rfl
  | .RESTRICT't => .Shift_act (nis 643) rfl
  | .PACKED't => .Shift_act (nis 642) rfl
  | .LONG't => .Shift_act (nis 639) rfl
  | .INT't => .Shift_act (nis 638) rfl
  | .FLOAT16't => .Shift_act (nis 627) rfl
  | .FLOAT't => .Shift_act (nis 626) rfl
  | .ENUM't => .Shift_act (nis 625) rfl
  | .DOUBLE't => .Shift_act (nis 611) rfl
  | .CONST't => .Shift_act (nis 610) rfl
  | .CHAR't => .Shift_act (nis 609) rfl
  | .ATTRIBUTE't => .Shift_act (nis 624) rfl
  | .ALIGNAS't => .Shift_act (nis 608) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_56`. -/
def lookahead_Ninit_Nis_56 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .LPAREN't => .Shift_act (nis 607) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_57`. -/
def lookahead_Ninit_Nis_57 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VOLATILE't => .Shift_act (nis 663) rfl
  | .VOID't => .Shift_act (nis 662) rfl
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .UNSIGNED't => .Shift_act (nis 661) rfl
  | .UNION't => .Shift_act (nis 660) rfl
  | .UNDERSCORE_BOOL't => .Shift_act (nis 659) rfl
  | .TYPEDEF_NAME't => .Shift_act (nis 658) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .STRUCT't => .Shift_act (nis 656) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .SIGNED't => .Shift_act (nis 645) rfl
  | .SHORT't => .Shift_act (nis 644) rfl
  | .RESTRICT't => .Shift_act (nis 643) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .PACKED't => .Shift_act (nis 642) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .LONG't => .Shift_act (nis 639) rfl
  | .INT't => .Shift_act (nis 638) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .FLOAT16't => .Shift_act (nis 627) rfl
  | .FLOAT't => .Shift_act (nis 626) rfl
  | .ENUM't => .Shift_act (nis 625) rfl
  | .DOUBLE't => .Shift_act (nis 611) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .CONST't => .Shift_act (nis 610) rfl
  | .CHAR't => .Shift_act (nis 609) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .ATTRIBUTE't => .Shift_act (nis 624) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | .ALIGNAS't => .Shift_act (nis 608) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_58`. -/
def lookahead_Ninit_Nis_58 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_61`. -/
def lookahead_Ninit_Nis_61 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .XOR_ASSIGN't => .Reduce_act .Prod'unary_expression'0
  | .SUB_ASSIGN't => .Reduce_act .Prod'unary_expression'0
  | .STAR't => .Reduce_act .Prod'unary_expression'0
  | .SLASH't => .Reduce_act .Prod'unary_expression'0
  | .SEMICOLON't => .Reduce_act .Prod'unary_expression'0
  | .RPAREN't => .Reduce_act .Prod'unary_expression'0
  | .RIGHT_ASSIGN't => .Reduce_act .Prod'unary_expression'0
  | .RIGHT't => .Reduce_act .Prod'unary_expression'0
  | .RBRACK't => .Reduce_act .Prod'unary_expression'0
  | .RBRACE't => .Reduce_act .Prod'unary_expression'0
  | .QUESTION't => .Reduce_act .Prod'unary_expression'0
  | .PTR't => .Shift_act (nis 602) rfl
  | .PLUS't => .Reduce_act .Prod'unary_expression'0
  | .PERCENT't => .Reduce_act .Prod'unary_expression'0
  | .OR_ASSIGN't => .Reduce_act .Prod'unary_expression'0
  | .NEQ't => .Reduce_act .Prod'unary_expression'0
  | .MUL_ASSIGN't => .Reduce_act .Prod'unary_expression'0
  | .MOD_ASSIGN't => .Reduce_act .Prod'unary_expression'0
  | .MINUS't => .Reduce_act .Prod'unary_expression'0
  | .LT't => .Reduce_act .Prod'unary_expression'0
  | .LPAREN't => .Shift_act (nis 600) rfl
  | .LEQ't => .Reduce_act .Prod'unary_expression'0
  | .LEFT_ASSIGN't => .Reduce_act .Prod'unary_expression'0
  | .LEFT't => .Reduce_act .Prod'unary_expression'0
  | .LBRACK't => .Shift_act (nis 523) rfl
  | .INC't => .Shift_act (nis 520) rfl
  | .HAT't => .Reduce_act .Prod'unary_expression'0
  | .GT't => .Reduce_act .Prod'unary_expression'0
  | .GEQ't => .Reduce_act .Prod'unary_expression'0
  | .EQEQ't => .Reduce_act .Prod'unary_expression'0
  | .EQ't => .Reduce_act .Prod'unary_expression'0
  | .DOT't => .Shift_act (nis 519) rfl
  | .DIV_ASSIGN't => .Reduce_act .Prod'unary_expression'0
  | .DEC't => .Shift_act (nis 517) rfl
  | .COMMA't => .Reduce_act .Prod'unary_expression'0
  | .COLON't => .Reduce_act .Prod'unary_expression'0
  | .BARBAR't => .Reduce_act .Prod'unary_expression'0
  | .BAR't => .Reduce_act .Prod'unary_expression'0
  | .AND_ASSIGN't => .Reduce_act .Prod'unary_expression'0
  | .ANDAND't => .Reduce_act .Prod'unary_expression'0
  | .AND't => .Reduce_act .Prod'unary_expression'0
  | .ADD_ASSIGN't => .Reduce_act .Prod'unary_expression'0
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_62`. -/
def lookahead_Ninit_Nis_62 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .OTHER_NAME't => .Shift_act (nis 601) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_64`. -/
def lookahead_Ninit_Nis_64 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .RPAREN't => .Shift_act (nis 599) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_66`. -/
def lookahead_Ninit_Nis_66 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .XOR_ASSIGN't => .Shift_act (nis 597) rfl
  | .SUB_ASSIGN't => .Shift_act (nis 596) rfl
  | .STAR't => .Reduce_act .Prod'cast_expression'0
  | .SLASH't => .Reduce_act .Prod'cast_expression'0
  | .SEMICOLON't => .Reduce_act .Prod'cast_expression'0
  | .RPAREN't => .Reduce_act .Prod'cast_expression'0
  | .RIGHT_ASSIGN't => .Shift_act (nis 595) rfl
  | .RIGHT't => .Reduce_act .Prod'cast_expression'0
  | .RBRACK't => .Reduce_act .Prod'cast_expression'0
  | .RBRACE't => .Reduce_act .Prod'cast_expression'0
  | .QUESTION't => .Reduce_act .Prod'cast_expression'0
  | .PLUS't => .Reduce_act .Prod'cast_expression'0
  | .PERCENT't => .Reduce_act .Prod'cast_expression'0
  | .OR_ASSIGN't => .Shift_act (nis 594) rfl
  | .NEQ't => .Reduce_act .Prod'cast_expression'0
  | .MUL_ASSIGN't => .Shift_act (nis 593) rfl
  | .MOD_ASSIGN't => .Shift_act (nis 592) rfl
  | .MINUS't => .Reduce_act .Prod'cast_expression'0
  | .LT't => .Reduce_act .Prod'cast_expression'0
  | .LEQ't => .Reduce_act .Prod'cast_expression'0
  | .LEFT_ASSIGN't => .Shift_act (nis 591) rfl
  | .LEFT't => .Reduce_act .Prod'cast_expression'0
  | .HAT't => .Reduce_act .Prod'cast_expression'0
  | .GT't => .Reduce_act .Prod'cast_expression'0
  | .GEQ't => .Reduce_act .Prod'cast_expression'0
  | .EQEQ't => .Reduce_act .Prod'cast_expression'0
  | .EQ't => .Shift_act (nis 590) rfl
  | .DIV_ASSIGN't => .Shift_act (nis 589) rfl
  | .COMMA't => .Reduce_act .Prod'cast_expression'0
  | .COLON't => .Reduce_act .Prod'cast_expression'0
  | .BARBAR't => .Reduce_act .Prod'cast_expression'0
  | .BAR't => .Reduce_act .Prod'cast_expression'0
  | .AND_ASSIGN't => .Shift_act (nis 588) rfl
  | .ANDAND't => .Reduce_act .Prod'cast_expression'0
  | .AND't => .Reduce_act .Prod'cast_expression'0
  | .ADD_ASSIGN't => .Shift_act (nis 587) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_78`. -/
def lookahead_Ninit_Nis_78 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_79`. -/
def lookahead_Ninit_Nis_79 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .SEMICOLON't => .Reduce_act .Prod'relational_expression'0
  | .RPAREN't => .Reduce_act .Prod'relational_expression'0
  | .RIGHT't => .Shift_act (nis 584) rfl
  | .RBRACK't => .Reduce_act .Prod'relational_expression'0
  | .RBRACE't => .Reduce_act .Prod'relational_expression'0
  | .QUESTION't => .Reduce_act .Prod'relational_expression'0
  | .NEQ't => .Reduce_act .Prod'relational_expression'0
  | .LT't => .Reduce_act .Prod'relational_expression'0
  | .LEQ't => .Reduce_act .Prod'relational_expression'0
  | .LEFT't => .Shift_act (nis 569) rfl
  | .HAT't => .Reduce_act .Prod'relational_expression'0
  | .GT't => .Reduce_act .Prod'relational_expression'0
  | .GEQ't => .Reduce_act .Prod'relational_expression'0
  | .EQEQ't => .Reduce_act .Prod'relational_expression'0
  | .COMMA't => .Reduce_act .Prod'relational_expression'0
  | .COLON't => .Reduce_act .Prod'relational_expression'0
  | .BARBAR't => .Reduce_act .Prod'relational_expression'0
  | .BAR't => .Reduce_act .Prod'relational_expression'0
  | .ANDAND't => .Reduce_act .Prod'relational_expression'0
  | .AND't => .Reduce_act .Prod'relational_expression'0
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_80`. -/
def lookahead_Ninit_Nis_80 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_81`. -/
def lookahead_Ninit_Nis_81 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .STAR't => .Shift_act (nis 582) rfl
  | .SLASH't => .Shift_act (nis 579) rfl
  | .SEMICOLON't => .Reduce_act .Prod'additive_expression'0
  | .RPAREN't => .Reduce_act .Prod'additive_expression'0
  | .RIGHT't => .Reduce_act .Prod'additive_expression'0
  | .RBRACK't => .Reduce_act .Prod'additive_expression'0
  | .RBRACE't => .Reduce_act .Prod'additive_expression'0
  | .QUESTION't => .Reduce_act .Prod'additive_expression'0
  | .PLUS't => .Reduce_act .Prod'additive_expression'0
  | .PERCENT't => .Shift_act (nis 577) rfl
  | .NEQ't => .Reduce_act .Prod'additive_expression'0
  | .MINUS't => .Reduce_act .Prod'additive_expression'0
  | .LT't => .Reduce_act .Prod'additive_expression'0
  | .LEQ't => .Reduce_act .Prod'additive_expression'0
  | .LEFT't => .Reduce_act .Prod'additive_expression'0
  | .HAT't => .Reduce_act .Prod'additive_expression'0
  | .GT't => .Reduce_act .Prod'additive_expression'0
  | .GEQ't => .Reduce_act .Prod'additive_expression'0
  | .EQEQ't => .Reduce_act .Prod'additive_expression'0
  | .COMMA't => .Reduce_act .Prod'additive_expression'0
  | .COLON't => .Reduce_act .Prod'additive_expression'0
  | .BARBAR't => .Reduce_act .Prod'additive_expression'0
  | .BAR't => .Reduce_act .Prod'additive_expression'0
  | .ANDAND't => .Reduce_act .Prod'additive_expression'0
  | .AND't => .Reduce_act .Prod'additive_expression'0
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_82`. -/
def lookahead_Ninit_Nis_82 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_85`. -/
def lookahead_Ninit_Nis_85 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_87`. -/
def lookahead_Ninit_Nis_87 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_90`. -/
def lookahead_Ninit_Nis_90 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .SEMICOLON't => .Reduce_act .Prod'shift_expression'2
  | .RPAREN't => .Reduce_act .Prod'shift_expression'2
  | .RIGHT't => .Reduce_act .Prod'shift_expression'2
  | .RBRACK't => .Reduce_act .Prod'shift_expression'2
  | .RBRACE't => .Reduce_act .Prod'shift_expression'2
  | .QUESTION't => .Reduce_act .Prod'shift_expression'2
  | .PLUS't => .Shift_act (nis 573) rfl
  | .NEQ't => .Reduce_act .Prod'shift_expression'2
  | .MINUS't => .Shift_act (nis 571) rfl
  | .LT't => .Reduce_act .Prod'shift_expression'2
  | .LEQ't => .Reduce_act .Prod'shift_expression'2
  | .LEFT't => .Reduce_act .Prod'shift_expression'2
  | .HAT't => .Reduce_act .Prod'shift_expression'2
  | .GT't => .Reduce_act .Prod'shift_expression'2
  | .GEQ't => .Reduce_act .Prod'shift_expression'2
  | .EQEQ't => .Reduce_act .Prod'shift_expression'2
  | .COMMA't => .Reduce_act .Prod'shift_expression'2
  | .COLON't => .Reduce_act .Prod'shift_expression'2
  | .BARBAR't => .Reduce_act .Prod'shift_expression'2
  | .BAR't => .Reduce_act .Prod'shift_expression'2
  | .ANDAND't => .Reduce_act .Prod'shift_expression'2
  | .AND't => .Reduce_act .Prod'shift_expression'2
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_91`. -/
def lookahead_Ninit_Nis_91 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_92`. -/
def lookahead_Ninit_Nis_92 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .STAR't => .Shift_act (nis 582) rfl
  | .SLASH't => .Shift_act (nis 579) rfl
  | .SEMICOLON't => .Reduce_act .Prod'additive_expression'1
  | .RPAREN't => .Reduce_act .Prod'additive_expression'1
  | .RIGHT't => .Reduce_act .Prod'additive_expression'1
  | .RBRACK't => .Reduce_act .Prod'additive_expression'1
  | .RBRACE't => .Reduce_act .Prod'additive_expression'1
  | .QUESTION't => .Reduce_act .Prod'additive_expression'1
  | .PLUS't => .Reduce_act .Prod'additive_expression'1
  | .PERCENT't => .Shift_act (nis 577) rfl
  | .NEQ't => .Reduce_act .Prod'additive_expression'1
  | .MINUS't => .Reduce_act .Prod'additive_expression'1
  | .LT't => .Reduce_act .Prod'additive_expression'1
  | .LEQ't => .Reduce_act .Prod'additive_expression'1
  | .LEFT't => .Reduce_act .Prod'additive_expression'1
  | .HAT't => .Reduce_act .Prod'additive_expression'1
  | .GT't => .Reduce_act .Prod'additive_expression'1
  | .GEQ't => .Reduce_act .Prod'additive_expression'1
  | .EQEQ't => .Reduce_act .Prod'additive_expression'1
  | .COMMA't => .Reduce_act .Prod'additive_expression'1
  | .COLON't => .Reduce_act .Prod'additive_expression'1
  | .BARBAR't => .Reduce_act .Prod'additive_expression'1
  | .BAR't => .Reduce_act .Prod'additive_expression'1
  | .ANDAND't => .Reduce_act .Prod'additive_expression'1
  | .AND't => .Reduce_act .Prod'additive_expression'1
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_93`. -/
def lookahead_Ninit_Nis_93 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_94`. -/
def lookahead_Ninit_Nis_94 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .STAR't => .Shift_act (nis 582) rfl
  | .SLASH't => .Shift_act (nis 579) rfl
  | .SEMICOLON't => .Reduce_act .Prod'additive_expression'2
  | .RPAREN't => .Reduce_act .Prod'additive_expression'2
  | .RIGHT't => .Reduce_act .Prod'additive_expression'2
  | .RBRACK't => .Reduce_act .Prod'additive_expression'2
  | .RBRACE't => .Reduce_act .Prod'additive_expression'2
  | .QUESTION't => .Reduce_act .Prod'additive_expression'2
  | .PLUS't => .Reduce_act .Prod'additive_expression'2
  | .PERCENT't => .Shift_act (nis 577) rfl
  | .NEQ't => .Reduce_act .Prod'additive_expression'2
  | .MINUS't => .Reduce_act .Prod'additive_expression'2
  | .LT't => .Reduce_act .Prod'additive_expression'2
  | .LEQ't => .Reduce_act .Prod'additive_expression'2
  | .LEFT't => .Reduce_act .Prod'additive_expression'2
  | .HAT't => .Reduce_act .Prod'additive_expression'2
  | .GT't => .Reduce_act .Prod'additive_expression'2
  | .GEQ't => .Reduce_act .Prod'additive_expression'2
  | .EQEQ't => .Reduce_act .Prod'additive_expression'2
  | .COMMA't => .Reduce_act .Prod'additive_expression'2
  | .COLON't => .Reduce_act .Prod'additive_expression'2
  | .BARBAR't => .Reduce_act .Prod'additive_expression'2
  | .BAR't => .Reduce_act .Prod'additive_expression'2
  | .ANDAND't => .Reduce_act .Prod'additive_expression'2
  | .AND't => .Reduce_act .Prod'additive_expression'2
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_95`. -/
def lookahead_Ninit_Nis_95 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_96`. -/
def lookahead_Ninit_Nis_96 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .SEMICOLON't => .Reduce_act .Prod'shift_expression'1
  | .RPAREN't => .Reduce_act .Prod'shift_expression'1
  | .RIGHT't => .Reduce_act .Prod'shift_expression'1
  | .RBRACK't => .Reduce_act .Prod'shift_expression'1
  | .RBRACE't => .Reduce_act .Prod'shift_expression'1
  | .QUESTION't => .Reduce_act .Prod'shift_expression'1
  | .PLUS't => .Shift_act (nis 573) rfl
  | .NEQ't => .Reduce_act .Prod'shift_expression'1
  | .MINUS't => .Shift_act (nis 571) rfl
  | .LT't => .Reduce_act .Prod'shift_expression'1
  | .LEQ't => .Reduce_act .Prod'shift_expression'1
  | .LEFT't => .Reduce_act .Prod'shift_expression'1
  | .HAT't => .Reduce_act .Prod'shift_expression'1
  | .GT't => .Reduce_act .Prod'shift_expression'1
  | .GEQ't => .Reduce_act .Prod'shift_expression'1
  | .EQEQ't => .Reduce_act .Prod'shift_expression'1
  | .COMMA't => .Reduce_act .Prod'shift_expression'1
  | .COLON't => .Reduce_act .Prod'shift_expression'1
  | .BARBAR't => .Reduce_act .Prod'shift_expression'1
  | .BAR't => .Reduce_act .Prod'shift_expression'1
  | .ANDAND't => .Reduce_act .Prod'shift_expression'1
  | .AND't => .Reduce_act .Prod'shift_expression'1
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_97`. -/
def lookahead_Ninit_Nis_97 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .SEMICOLON't => .Reduce_act .Prod'equality_expression'0
  | .RPAREN't => .Reduce_act .Prod'equality_expression'0
  | .RBRACK't => .Reduce_act .Prod'equality_expression'0
  | .RBRACE't => .Reduce_act .Prod'equality_expression'0
  | .QUESTION't => .Reduce_act .Prod'equality_expression'0
  | .NEQ't => .Reduce_act .Prod'equality_expression'0
  | .LT't => .Shift_act (nis 566) rfl
  | .LEQ't => .Shift_act (nis 563) rfl
  | .HAT't => .Reduce_act .Prod'equality_expression'0
  | .GT't => .Shift_act (nis 561) rfl
  | .GEQ't => .Shift_act (nis 559) rfl
  | .EQEQ't => .Reduce_act .Prod'equality_expression'0
  | .COMMA't => .Reduce_act .Prod'equality_expression'0
  | .COLON't => .Reduce_act .Prod'equality_expression'0
  | .BARBAR't => .Reduce_act .Prod'equality_expression'0
  | .BAR't => .Reduce_act .Prod'equality_expression'0
  | .ANDAND't => .Reduce_act .Prod'equality_expression'0
  | .AND't => .Reduce_act .Prod'equality_expression'0
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_98`. -/
def lookahead_Ninit_Nis_98 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_99`. -/
def lookahead_Ninit_Nis_99 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .SEMICOLON't => .Reduce_act .Prod'relational_expression'1
  | .RPAREN't => .Reduce_act .Prod'relational_expression'1
  | .RIGHT't => .Shift_act (nis 584) rfl
  | .RBRACK't => .Reduce_act .Prod'relational_expression'1
  | .RBRACE't => .Reduce_act .Prod'relational_expression'1
  | .QUESTION't => .Reduce_act .Prod'relational_expression'1
  | .NEQ't => .Reduce_act .Prod'relational_expression'1
  | .LT't => .Reduce_act .Prod'relational_expression'1
  | .LEQ't => .Reduce_act .Prod'relational_expression'1
  | .LEFT't => .Shift_act (nis 569) rfl
  | .HAT't => .Reduce_act .Prod'relational_expression'1
  | .GT't => .Reduce_act .Prod'relational_expression'1
  | .GEQ't => .Reduce_act .Prod'relational_expression'1
  | .EQEQ't => .Reduce_act .Prod'relational_expression'1
  | .COMMA't => .Reduce_act .Prod'relational_expression'1
  | .COLON't => .Reduce_act .Prod'relational_expression'1
  | .BARBAR't => .Reduce_act .Prod'relational_expression'1
  | .BAR't => .Reduce_act .Prod'relational_expression'1
  | .ANDAND't => .Reduce_act .Prod'relational_expression'1
  | .AND't => .Reduce_act .Prod'relational_expression'1
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_100`. -/
def lookahead_Ninit_Nis_100 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .SEMICOLON't => .Reduce_act .Prod'shift_expression'0
  | .RPAREN't => .Reduce_act .Prod'shift_expression'0
  | .RIGHT't => .Reduce_act .Prod'shift_expression'0
  | .RBRACK't => .Reduce_act .Prod'shift_expression'0
  | .RBRACE't => .Reduce_act .Prod'shift_expression'0
  | .QUESTION't => .Reduce_act .Prod'shift_expression'0
  | .PLUS't => .Shift_act (nis 573) rfl
  | .NEQ't => .Reduce_act .Prod'shift_expression'0
  | .MINUS't => .Shift_act (nis 571) rfl
  | .LT't => .Reduce_act .Prod'shift_expression'0
  | .LEQ't => .Reduce_act .Prod'shift_expression'0
  | .LEFT't => .Reduce_act .Prod'shift_expression'0
  | .HAT't => .Reduce_act .Prod'shift_expression'0
  | .GT't => .Reduce_act .Prod'shift_expression'0
  | .GEQ't => .Reduce_act .Prod'shift_expression'0
  | .EQEQ't => .Reduce_act .Prod'shift_expression'0
  | .COMMA't => .Reduce_act .Prod'shift_expression'0
  | .COLON't => .Reduce_act .Prod'shift_expression'0
  | .BARBAR't => .Reduce_act .Prod'shift_expression'0
  | .BAR't => .Reduce_act .Prod'shift_expression'0
  | .ANDAND't => .Reduce_act .Prod'shift_expression'0
  | .AND't => .Reduce_act .Prod'shift_expression'0
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_101`. -/
def lookahead_Ninit_Nis_101 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_102`. -/
def lookahead_Ninit_Nis_102 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .SEMICOLON't => .Reduce_act .Prod'relational_expression'3
  | .RPAREN't => .Reduce_act .Prod'relational_expression'3
  | .RIGHT't => .Shift_act (nis 584) rfl
  | .RBRACK't => .Reduce_act .Prod'relational_expression'3
  | .RBRACE't => .Reduce_act .Prod'relational_expression'3
  | .QUESTION't => .Reduce_act .Prod'relational_expression'3
  | .NEQ't => .Reduce_act .Prod'relational_expression'3
  | .LT't => .Reduce_act .Prod'relational_expression'3
  | .LEQ't => .Reduce_act .Prod'relational_expression'3
  | .LEFT't => .Shift_act (nis 569) rfl
  | .HAT't => .Reduce_act .Prod'relational_expression'3
  | .GT't => .Reduce_act .Prod'relational_expression'3
  | .GEQ't => .Reduce_act .Prod'relational_expression'3
  | .EQEQ't => .Reduce_act .Prod'relational_expression'3
  | .COMMA't => .Reduce_act .Prod'relational_expression'3
  | .COLON't => .Reduce_act .Prod'relational_expression'3
  | .BARBAR't => .Reduce_act .Prod'relational_expression'3
  | .BAR't => .Reduce_act .Prod'relational_expression'3
  | .ANDAND't => .Reduce_act .Prod'relational_expression'3
  | .AND't => .Reduce_act .Prod'relational_expression'3
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_103`. -/
def lookahead_Ninit_Nis_103 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_104`. -/
def lookahead_Ninit_Nis_104 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .SEMICOLON't => .Reduce_act .Prod'relational_expression'2
  | .RPAREN't => .Reduce_act .Prod'relational_expression'2
  | .RIGHT't => .Shift_act (nis 584) rfl
  | .RBRACK't => .Reduce_act .Prod'relational_expression'2
  | .RBRACE't => .Reduce_act .Prod'relational_expression'2
  | .QUESTION't => .Reduce_act .Prod'relational_expression'2
  | .NEQ't => .Reduce_act .Prod'relational_expression'2
  | .LT't => .Reduce_act .Prod'relational_expression'2
  | .LEQ't => .Reduce_act .Prod'relational_expression'2
  | .LEFT't => .Shift_act (nis 569) rfl
  | .HAT't => .Reduce_act .Prod'relational_expression'2
  | .GT't => .Reduce_act .Prod'relational_expression'2
  | .GEQ't => .Reduce_act .Prod'relational_expression'2
  | .EQEQ't => .Reduce_act .Prod'relational_expression'2
  | .COMMA't => .Reduce_act .Prod'relational_expression'2
  | .COLON't => .Reduce_act .Prod'relational_expression'2
  | .BARBAR't => .Reduce_act .Prod'relational_expression'2
  | .BAR't => .Reduce_act .Prod'relational_expression'2
  | .ANDAND't => .Reduce_act .Prod'relational_expression'2
  | .AND't => .Reduce_act .Prod'relational_expression'2
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_105`. -/
def lookahead_Ninit_Nis_105 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_106`. -/
def lookahead_Ninit_Nis_106 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .SEMICOLON't => .Reduce_act .Prod'relational_expression'4
  | .RPAREN't => .Reduce_act .Prod'relational_expression'4
  | .RIGHT't => .Shift_act (nis 584) rfl
  | .RBRACK't => .Reduce_act .Prod'relational_expression'4
  | .RBRACE't => .Reduce_act .Prod'relational_expression'4
  | .QUESTION't => .Reduce_act .Prod'relational_expression'4
  | .NEQ't => .Reduce_act .Prod'relational_expression'4
  | .LT't => .Reduce_act .Prod'relational_expression'4
  | .LEQ't => .Reduce_act .Prod'relational_expression'4
  | .LEFT't => .Shift_act (nis 569) rfl
  | .HAT't => .Reduce_act .Prod'relational_expression'4
  | .GT't => .Reduce_act .Prod'relational_expression'4
  | .GEQ't => .Reduce_act .Prod'relational_expression'4
  | .EQEQ't => .Reduce_act .Prod'relational_expression'4
  | .COMMA't => .Reduce_act .Prod'relational_expression'4
  | .COLON't => .Reduce_act .Prod'relational_expression'4
  | .BARBAR't => .Reduce_act .Prod'relational_expression'4
  | .BAR't => .Reduce_act .Prod'relational_expression'4
  | .ANDAND't => .Reduce_act .Prod'relational_expression'4
  | .AND't => .Reduce_act .Prod'relational_expression'4
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_107`. -/
def lookahead_Ninit_Nis_107 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .SEMICOLON't => .Reduce_act .Prod'conditional_expression'0
  | .RPAREN't => .Reduce_act .Prod'conditional_expression'0
  | .RBRACK't => .Reduce_act .Prod'conditional_expression'0
  | .RBRACE't => .Reduce_act .Prod'conditional_expression'0
  | .QUESTION't => .Shift_act (nis 556) rfl
  | .COMMA't => .Reduce_act .Prod'conditional_expression'0
  | .COLON't => .Reduce_act .Prod'conditional_expression'0
  | .BARBAR't => .Shift_act (nis 531) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_108`. -/
def lookahead_Ninit_Nis_108 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_109`. -/
def lookahead_Ninit_Nis_109 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .SEMICOLON't => .Reduce_act .Prod'logical_OR_expression'0
  | .RPAREN't => .Reduce_act .Prod'logical_OR_expression'0
  | .RBRACK't => .Reduce_act .Prod'logical_OR_expression'0
  | .RBRACE't => .Reduce_act .Prod'logical_OR_expression'0
  | .QUESTION't => .Reduce_act .Prod'logical_OR_expression'0
  | .COMMA't => .Reduce_act .Prod'logical_OR_expression'0
  | .COLON't => .Reduce_act .Prod'logical_OR_expression'0
  | .BARBAR't => .Reduce_act .Prod'logical_OR_expression'0
  | .ANDAND't => .Shift_act (nis 554) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_110`. -/
def lookahead_Ninit_Nis_110 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_111`. -/
def lookahead_Ninit_Nis_111 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .SEMICOLON't => .Reduce_act .Prod'logical_AND_expression'1
  | .RPAREN't => .Reduce_act .Prod'logical_AND_expression'1
  | .RBRACK't => .Reduce_act .Prod'logical_AND_expression'1
  | .RBRACE't => .Reduce_act .Prod'logical_AND_expression'1
  | .QUESTION't => .Reduce_act .Prod'logical_AND_expression'1
  | .COMMA't => .Reduce_act .Prod'logical_AND_expression'1
  | .COLON't => .Reduce_act .Prod'logical_AND_expression'1
  | .BARBAR't => .Reduce_act .Prod'logical_AND_expression'1
  | .BAR't => .Shift_act (nis 552) rfl
  | .ANDAND't => .Reduce_act .Prod'logical_AND_expression'1
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_112`. -/
def lookahead_Ninit_Nis_112 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_113`. -/
def lookahead_Ninit_Nis_113 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .SEMICOLON't => .Reduce_act .Prod'inclusive_OR_expression'1
  | .RPAREN't => .Reduce_act .Prod'inclusive_OR_expression'1
  | .RBRACK't => .Reduce_act .Prod'inclusive_OR_expression'1
  | .RBRACE't => .Reduce_act .Prod'inclusive_OR_expression'1
  | .QUESTION't => .Reduce_act .Prod'inclusive_OR_expression'1
  | .HAT't => .Shift_act (nis 550) rfl
  | .COMMA't => .Reduce_act .Prod'inclusive_OR_expression'1
  | .COLON't => .Reduce_act .Prod'inclusive_OR_expression'1
  | .BARBAR't => .Reduce_act .Prod'inclusive_OR_expression'1
  | .BAR't => .Reduce_act .Prod'inclusive_OR_expression'1
  | .ANDAND't => .Reduce_act .Prod'inclusive_OR_expression'1
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_114`. -/
def lookahead_Ninit_Nis_114 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_115`. -/
def lookahead_Ninit_Nis_115 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .SEMICOLON't => .Reduce_act .Prod'AND_expression'0
  | .RPAREN't => .Reduce_act .Prod'AND_expression'0
  | .RBRACK't => .Reduce_act .Prod'AND_expression'0
  | .RBRACE't => .Reduce_act .Prod'AND_expression'0
  | .QUESTION't => .Reduce_act .Prod'AND_expression'0
  | .NEQ't => .Shift_act (nis 548) rfl
  | .HAT't => .Reduce_act .Prod'AND_expression'0
  | .EQEQ't => .Shift_act (nis 546) rfl
  | .COMMA't => .Reduce_act .Prod'AND_expression'0
  | .COLON't => .Reduce_act .Prod'AND_expression'0
  | .BARBAR't => .Reduce_act .Prod'AND_expression'0
  | .BAR't => .Reduce_act .Prod'AND_expression'0
  | .ANDAND't => .Reduce_act .Prod'AND_expression'0
  | .AND't => .Reduce_act .Prod'AND_expression'0
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_116`. -/
def lookahead_Ninit_Nis_116 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_117`. -/
def lookahead_Ninit_Nis_117 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .SEMICOLON't => .Reduce_act .Prod'equality_expression'2
  | .RPAREN't => .Reduce_act .Prod'equality_expression'2
  | .RBRACK't => .Reduce_act .Prod'equality_expression'2
  | .RBRACE't => .Reduce_act .Prod'equality_expression'2
  | .QUESTION't => .Reduce_act .Prod'equality_expression'2
  | .NEQ't => .Reduce_act .Prod'equality_expression'2
  | .LT't => .Shift_act (nis 566) rfl
  | .LEQ't => .Shift_act (nis 563) rfl
  | .HAT't => .Reduce_act .Prod'equality_expression'2
  | .GT't => .Shift_act (nis 561) rfl
  | .GEQ't => .Shift_act (nis 559) rfl
  | .EQEQ't => .Reduce_act .Prod'equality_expression'2
  | .COMMA't => .Reduce_act .Prod'equality_expression'2
  | .COLON't => .Reduce_act .Prod'equality_expression'2
  | .BARBAR't => .Reduce_act .Prod'equality_expression'2
  | .BAR't => .Reduce_act .Prod'equality_expression'2
  | .ANDAND't => .Reduce_act .Prod'equality_expression'2
  | .AND't => .Reduce_act .Prod'equality_expression'2
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_118`. -/
def lookahead_Ninit_Nis_118 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_119`. -/
def lookahead_Ninit_Nis_119 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .SEMICOLON't => .Reduce_act .Prod'equality_expression'1
  | .RPAREN't => .Reduce_act .Prod'equality_expression'1
  | .RBRACK't => .Reduce_act .Prod'equality_expression'1
  | .RBRACE't => .Reduce_act .Prod'equality_expression'1
  | .QUESTION't => .Reduce_act .Prod'equality_expression'1
  | .NEQ't => .Reduce_act .Prod'equality_expression'1
  | .LT't => .Shift_act (nis 566) rfl
  | .LEQ't => .Shift_act (nis 563) rfl
  | .HAT't => .Reduce_act .Prod'equality_expression'1
  | .GT't => .Shift_act (nis 561) rfl
  | .GEQ't => .Shift_act (nis 559) rfl
  | .EQEQ't => .Reduce_act .Prod'equality_expression'1
  | .COMMA't => .Reduce_act .Prod'equality_expression'1
  | .COLON't => .Reduce_act .Prod'equality_expression'1
  | .BARBAR't => .Reduce_act .Prod'equality_expression'1
  | .BAR't => .Reduce_act .Prod'equality_expression'1
  | .ANDAND't => .Reduce_act .Prod'equality_expression'1
  | .AND't => .Reduce_act .Prod'equality_expression'1
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_120`. -/
def lookahead_Ninit_Nis_120 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .SEMICOLON't => .Reduce_act .Prod'exclusive_OR_expression'1
  | .RPAREN't => .Reduce_act .Prod'exclusive_OR_expression'1
  | .RBRACK't => .Reduce_act .Prod'exclusive_OR_expression'1
  | .RBRACE't => .Reduce_act .Prod'exclusive_OR_expression'1
  | .QUESTION't => .Reduce_act .Prod'exclusive_OR_expression'1
  | .HAT't => .Reduce_act .Prod'exclusive_OR_expression'1
  | .COMMA't => .Reduce_act .Prod'exclusive_OR_expression'1
  | .COLON't => .Reduce_act .Prod'exclusive_OR_expression'1
  | .BARBAR't => .Reduce_act .Prod'exclusive_OR_expression'1
  | .BAR't => .Reduce_act .Prod'exclusive_OR_expression'1
  | .ANDAND't => .Reduce_act .Prod'exclusive_OR_expression'1
  | .AND't => .Shift_act (nis 543) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_121`. -/
def lookahead_Ninit_Nis_121 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_122`. -/
def lookahead_Ninit_Nis_122 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .SEMICOLON't => .Reduce_act .Prod'AND_expression'1
  | .RPAREN't => .Reduce_act .Prod'AND_expression'1
  | .RBRACK't => .Reduce_act .Prod'AND_expression'1
  | .RBRACE't => .Reduce_act .Prod'AND_expression'1
  | .QUESTION't => .Reduce_act .Prod'AND_expression'1
  | .NEQ't => .Shift_act (nis 548) rfl
  | .HAT't => .Reduce_act .Prod'AND_expression'1
  | .EQEQ't => .Shift_act (nis 546) rfl
  | .COMMA't => .Reduce_act .Prod'AND_expression'1
  | .COLON't => .Reduce_act .Prod'AND_expression'1
  | .BARBAR't => .Reduce_act .Prod'AND_expression'1
  | .BAR't => .Reduce_act .Prod'AND_expression'1
  | .ANDAND't => .Reduce_act .Prod'AND_expression'1
  | .AND't => .Reduce_act .Prod'AND_expression'1
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_123`. -/
def lookahead_Ninit_Nis_123 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .SEMICOLON't => .Reduce_act .Prod'exclusive_OR_expression'0
  | .RPAREN't => .Reduce_act .Prod'exclusive_OR_expression'0
  | .RBRACK't => .Reduce_act .Prod'exclusive_OR_expression'0
  | .RBRACE't => .Reduce_act .Prod'exclusive_OR_expression'0
  | .QUESTION't => .Reduce_act .Prod'exclusive_OR_expression'0
  | .HAT't => .Reduce_act .Prod'exclusive_OR_expression'0
  | .COMMA't => .Reduce_act .Prod'exclusive_OR_expression'0
  | .COLON't => .Reduce_act .Prod'exclusive_OR_expression'0
  | .BARBAR't => .Reduce_act .Prod'exclusive_OR_expression'0
  | .BAR't => .Reduce_act .Prod'exclusive_OR_expression'0
  | .ANDAND't => .Reduce_act .Prod'exclusive_OR_expression'0
  | .AND't => .Shift_act (nis 543) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_124`. -/
def lookahead_Ninit_Nis_124 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .SEMICOLON't => .Reduce_act .Prod'inclusive_OR_expression'0
  | .RPAREN't => .Reduce_act .Prod'inclusive_OR_expression'0
  | .RBRACK't => .Reduce_act .Prod'inclusive_OR_expression'0
  | .RBRACE't => .Reduce_act .Prod'inclusive_OR_expression'0
  | .QUESTION't => .Reduce_act .Prod'inclusive_OR_expression'0
  | .HAT't => .Shift_act (nis 550) rfl
  | .COMMA't => .Reduce_act .Prod'inclusive_OR_expression'0
  | .COLON't => .Reduce_act .Prod'inclusive_OR_expression'0
  | .BARBAR't => .Reduce_act .Prod'inclusive_OR_expression'0
  | .BAR't => .Reduce_act .Prod'inclusive_OR_expression'0
  | .ANDAND't => .Reduce_act .Prod'inclusive_OR_expression'0
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_125`. -/
def lookahead_Ninit_Nis_125 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .SEMICOLON't => .Reduce_act .Prod'logical_AND_expression'0
  | .RPAREN't => .Reduce_act .Prod'logical_AND_expression'0
  | .RBRACK't => .Reduce_act .Prod'logical_AND_expression'0
  | .RBRACE't => .Reduce_act .Prod'logical_AND_expression'0
  | .QUESTION't => .Reduce_act .Prod'logical_AND_expression'0
  | .COMMA't => .Reduce_act .Prod'logical_AND_expression'0
  | .COLON't => .Reduce_act .Prod'logical_AND_expression'0
  | .BARBAR't => .Reduce_act .Prod'logical_AND_expression'0
  | .BAR't => .Shift_act (nis 552) rfl
  | .ANDAND't => .Reduce_act .Prod'logical_AND_expression'0
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_126`. -/
def lookahead_Ninit_Nis_126 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .COMMA't => .Shift_act (nis 537) rfl
  | .COLON't => .Shift_act (nis 534) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_127`. -/
def lookahead_Ninit_Nis_127 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_130`. -/
def lookahead_Ninit_Nis_130 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_133`. -/
def lookahead_Ninit_Nis_133 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_134`. -/
def lookahead_Ninit_Nis_134 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .SEMICOLON't => .Reduce_act .Prod'logical_OR_expression'1
  | .RPAREN't => .Reduce_act .Prod'logical_OR_expression'1
  | .RBRACK't => .Reduce_act .Prod'logical_OR_expression'1
  | .RBRACE't => .Reduce_act .Prod'logical_OR_expression'1
  | .QUESTION't => .Reduce_act .Prod'logical_OR_expression'1
  | .COMMA't => .Reduce_act .Prod'logical_OR_expression'1
  | .COLON't => .Reduce_act .Prod'logical_OR_expression'1
  | .BARBAR't => .Reduce_act .Prod'logical_OR_expression'1
  | .ANDAND't => .Shift_act (nis 554) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_137`. -/
def lookahead_Ninit_Nis_137 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .RPAREN't => .Shift_act (nis 526) rfl
  | .COMMA't => .Shift_act (nis 525) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_139`. -/
def lookahead_Ninit_Nis_139 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_141`. -/
def lookahead_Ninit_Nis_141 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_142`. -/
def lookahead_Ninit_Nis_142 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .RBRACK't => .Shift_act (nis 521) rfl
  | .COMMA't => .Shift_act (nis 537) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_145`. -/
def lookahead_Ninit_Nis_145 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .OTHER_NAME't => .Shift_act (nis 518) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_149`. -/
def lookahead_Ninit_Nis_149 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VOLATILE't => .Shift_act (nis 663) rfl
  | .VOID't => .Shift_act (nis 662) rfl
  | .VAR_NAME't => .Reduce_act .Prod'specifier_qualifier_list'1
  | .UNSIGNED't => .Shift_act (nis 661) rfl
  | .UNION't => .Shift_act (nis 660) rfl
  | .UNDERSCORE_BOOL't => .Shift_act (nis 659) rfl
  | .TYPEDEF_NAME't => .Shift_act (nis 658) rfl
  | .STRUCT't => .Shift_act (nis 656) rfl
  | .STAR't => .Reduce_act .Prod'specifier_qualifier_list'1
  | .SIGNED't => .Shift_act (nis 645) rfl
  | .SHORT't => .Shift_act (nis 644) rfl
  | .SEMICOLON't => .Reduce_act .Prod'specifier_qualifier_list'1
  | .RPAREN't => .Reduce_act .Prod'specifier_qualifier_list'1
  | .RESTRICT't => .Shift_act (nis 643) rfl
  | .PACKED't => .Shift_act (nis 642) rfl
  | .LPAREN't => .Reduce_act .Prod'specifier_qualifier_list'1
  | .LONG't => .Shift_act (nis 639) rfl
  | .LBRACK't => .Reduce_act .Prod'specifier_qualifier_list'1
  | .INT't => .Shift_act (nis 638) rfl
  | .FLOAT16't => .Shift_act (nis 627) rfl
  | .FLOAT't => .Shift_act (nis 626) rfl
  | .ENUM't => .Shift_act (nis 625) rfl
  | .DOUBLE't => .Shift_act (nis 611) rfl
  | .CONST't => .Shift_act (nis 610) rfl
  | .COMMA't => .Reduce_act .Prod'specifier_qualifier_list'1
  | .COLON't => .Reduce_act .Prod'specifier_qualifier_list'1
  | .CHAR't => .Shift_act (nis 609) rfl
  | .ATTRIBUTE't => .Shift_act (nis 624) rfl
  | .ALIGNAS't => .Shift_act (nis 608) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_151`. -/
def lookahead_Ninit_Nis_151 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VOLATILE't => .Shift_act (nis 663) rfl
  | .VOID't => .Shift_act (nis 662) rfl
  | .VAR_NAME't => .Reduce_act .Prod'specifier_qualifier_list'3
  | .UNSIGNED't => .Shift_act (nis 661) rfl
  | .UNION't => .Shift_act (nis 660) rfl
  | .UNDERSCORE_BOOL't => .Shift_act (nis 659) rfl
  | .TYPEDEF_NAME't => .Shift_act (nis 658) rfl
  | .STRUCT't => .Shift_act (nis 656) rfl
  | .STAR't => .Reduce_act .Prod'specifier_qualifier_list'3
  | .SIGNED't => .Shift_act (nis 645) rfl
  | .SHORT't => .Shift_act (nis 644) rfl
  | .SEMICOLON't => .Reduce_act .Prod'specifier_qualifier_list'3
  | .RPAREN't => .Reduce_act .Prod'specifier_qualifier_list'3
  | .RESTRICT't => .Shift_act (nis 643) rfl
  | .PACKED't => .Shift_act (nis 642) rfl
  | .LPAREN't => .Reduce_act .Prod'specifier_qualifier_list'3
  | .LONG't => .Shift_act (nis 639) rfl
  | .LBRACK't => .Reduce_act .Prod'specifier_qualifier_list'3
  | .INT't => .Shift_act (nis 638) rfl
  | .FLOAT16't => .Shift_act (nis 627) rfl
  | .FLOAT't => .Shift_act (nis 626) rfl
  | .ENUM't => .Shift_act (nis 625) rfl
  | .DOUBLE't => .Shift_act (nis 611) rfl
  | .CONST't => .Shift_act (nis 610) rfl
  | .COMMA't => .Reduce_act .Prod'specifier_qualifier_list'3
  | .COLON't => .Reduce_act .Prod'specifier_qualifier_list'3
  | .CHAR't => .Shift_act (nis 609) rfl
  | .ATTRIBUTE't => .Shift_act (nis 624) rfl
  | .ALIGNAS't => .Shift_act (nis 608) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_153`. -/
def lookahead_Ninit_Nis_153 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .PACKED't => .Shift_act (nis 642) rfl
  | .OTHER_NAME't => .Reduce_act .Prod'attribute_specifier_list'0
  | .LBRACE't => .Reduce_act .Prod'attribute_specifier_list'0
  | .ATTRIBUTE't => .Shift_act (nis 624) rfl
  | .ALIGNAS't => .Shift_act (nis 608) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_154`. -/
def lookahead_Ninit_Nis_154 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .OTHER_NAME't => .Shift_act (nis 509) rfl
  | .LBRACE't => .Shift_act (nis 366) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_155`. -/
def lookahead_Ninit_Nis_155 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VOLATILE't => .Reduce_act .Prod'struct_or_union_specifier'2
  | .VOID't => .Reduce_act .Prod'struct_or_union_specifier'2
  | .VAR_NAME't => .Reduce_act .Prod'struct_or_union_specifier'2
  | .UNSIGNED't => .Reduce_act .Prod'struct_or_union_specifier'2
  | .UNION't => .Reduce_act .Prod'struct_or_union_specifier'2
  | .UNDERSCORE_BOOL't => .Reduce_act .Prod'struct_or_union_specifier'2
  | .TYPEDEF_NAME't => .Reduce_act .Prod'struct_or_union_specifier'2
  | .TYPEDEF't => .Reduce_act .Prod'struct_or_union_specifier'2
  | .STRUCT't => .Reduce_act .Prod'struct_or_union_specifier'2
  | .STATIC't => .Reduce_act .Prod'struct_or_union_specifier'2
  | .STAR't => .Reduce_act .Prod'struct_or_union_specifier'2
  | .SIGNED't => .Reduce_act .Prod'struct_or_union_specifier'2
  | .SHORT't => .Reduce_act .Prod'struct_or_union_specifier'2
  | .SEMICOLON't => .Reduce_act .Prod'struct_or_union_specifier'2
  | .RPAREN't => .Reduce_act .Prod'struct_or_union_specifier'2
  | .RESTRICT't => .Reduce_act .Prod'struct_or_union_specifier'2
  | .REGISTER't => .Reduce_act .Prod'struct_or_union_specifier'2
  | .PACKED't => .Reduce_act .Prod'struct_or_union_specifier'2
  | .NORETURN't => .Reduce_act .Prod'struct_or_union_specifier'2
  | .LPAREN't => .Reduce_act .Prod'struct_or_union_specifier'2
  | .LONG't => .Reduce_act .Prod'struct_or_union_specifier'2
  | .LBRACK't => .Reduce_act .Prod'struct_or_union_specifier'2
  | .LBRACE't => .Shift_act (nis 508) rfl
  | .INT't => .Reduce_act .Prod'struct_or_union_specifier'2
  | .INLINE't => .Reduce_act .Prod'struct_or_union_specifier'2
  | .FLOAT16't => .Reduce_act .Prod'struct_or_union_specifier'2
  | .FLOAT't => .Reduce_act .Prod'struct_or_union_specifier'2
  | .EXTERN't => .Reduce_act .Prod'struct_or_union_specifier'2
  | .ENUM't => .Reduce_act .Prod'struct_or_union_specifier'2
  | .DOUBLE't => .Reduce_act .Prod'struct_or_union_specifier'2
  | .CONST't => .Reduce_act .Prod'struct_or_union_specifier'2
  | .COMMA't => .Reduce_act .Prod'struct_or_union_specifier'2
  | .COLON't => .Reduce_act .Prod'struct_or_union_specifier'2
  | .CHAR't => .Reduce_act .Prod'struct_or_union_specifier'2
  | .AUTO't => .Reduce_act .Prod'struct_or_union_specifier'2
  | .ATTRIBUTE't => .Reduce_act .Prod'struct_or_union_specifier'2
  | .ALIGNAS't => .Reduce_act .Prod'struct_or_union_specifier'2
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_157`. -/
def lookahead_Ninit_Nis_157 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VOLATILE't => .Shift_act (nis 663) rfl
  | .VOID't => .Shift_act (nis 662) rfl
  | .UNSIGNED't => .Shift_act (nis 661) rfl
  | .UNION't => .Shift_act (nis 660) rfl
  | .UNDERSCORE_BOOL't => .Shift_act (nis 659) rfl
  | .TYPEDEF_NAME't => .Shift_act (nis 658) rfl
  | .STRUCT't => .Shift_act (nis 656) rfl
  | .STATIC_ASSERT't => .Shift_act (nis 655) rfl
  | .SIGNED't => .Shift_act (nis 645) rfl
  | .SHORT't => .Shift_act (nis 644) rfl
  | .RESTRICT't => .Shift_act (nis 643) rfl
  | .RBRACE't => .Shift_act (nis 506) rfl
  | .PACKED't => .Shift_act (nis 642) rfl
  | .LONG't => .Shift_act (nis 639) rfl
  | .INT't => .Shift_act (nis 638) rfl
  | .FLOAT16't => .Shift_act (nis 627) rfl
  | .FLOAT't => .Shift_act (nis 626) rfl
  | .ENUM't => .Shift_act (nis 625) rfl
  | .DOUBLE't => .Shift_act (nis 611) rfl
  | .CONST't => .Shift_act (nis 610) rfl
  | .CHAR't => .Shift_act (nis 609) rfl
  | .ATTRIBUTE't => .Shift_act (nis 624) rfl
  | .ALIGNAS't => .Shift_act (nis 608) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_161`. -/
def lookahead_Ninit_Nis_161 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VAR_NAME't => .Shift_act (nis 502) rfl
  | .STAR't => .Shift_act (nis 501) rfl
  | .SEMICOLON't => .Shift_act (nis 494) rfl
  | .LPAREN't => .Shift_act (nis 493) rfl
  | .COLON't => .Shift_act (nis 377) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_163`. -/
def lookahead_Ninit_Nis_163 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VOLATILE't => .Shift_act (nis 663) rfl
  | .VAR_NAME't => .Reduce_act .Prod'pointer'0
  | .STAR't => .Shift_act (nis 501) rfl
  | .RPAREN't => .Reduce_act .Prod'pointer'0
  | .RESTRICT't => .Shift_act (nis 643) rfl
  | .PACKED't => .Shift_act (nis 642) rfl
  | .LPAREN't => .Reduce_act .Prod'pointer'0
  | .LBRACK't => .Reduce_act .Prod'pointer'0
  | .CONST't => .Shift_act (nis 610) rfl
  | .COMMA't => .Reduce_act .Prod'pointer'0
  | .COLON't => .Reduce_act .Prod'pointer'0
  | .ATTRIBUTE't => .Shift_act (nis 624) rfl
  | .ALIGNAS't => .Shift_act (nis 608) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_164`. -/
def lookahead_Ninit_Nis_164 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VOLATILE't => .Shift_act (nis 663) rfl
  | .VAR_NAME't => .Reduce_act .Prod'pointer'1
  | .STAR't => .Shift_act (nis 501) rfl
  | .RPAREN't => .Reduce_act .Prod'pointer'1
  | .RESTRICT't => .Shift_act (nis 643) rfl
  | .PACKED't => .Shift_act (nis 642) rfl
  | .LPAREN't => .Reduce_act .Prod'pointer'1
  | .LBRACK't => .Reduce_act .Prod'pointer'1
  | .CONST't => .Shift_act (nis 610) rfl
  | .COMMA't => .Reduce_act .Prod'pointer'1
  | .COLON't => .Reduce_act .Prod'pointer'1
  | .ATTRIBUTE't => .Shift_act (nis 624) rfl
  | .ALIGNAS't => .Shift_act (nis 608) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_171`. -/
def lookahead_Ninit_Nis_171 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VAR_NAME't => .Shift_act (nis 502) rfl
  | .STAR't => .Shift_act (nis 501) rfl
  | .LPAREN't => .Shift_act (nis 493) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_172`. -/
def lookahead_Ninit_Nis_172 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VAR_NAME't => .Shift_act (nis 502) rfl
  | .LPAREN't => .Shift_act (nis 493) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_173`. -/
def lookahead_Ninit_Nis_173 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VOLATILE't => .Reduce_act .Prod'declarator_noattrend'1
  | .VOID't => .Reduce_act .Prod'declarator_noattrend'1
  | .UNSIGNED't => .Reduce_act .Prod'declarator_noattrend'1
  | .UNION't => .Reduce_act .Prod'declarator_noattrend'1
  | .UNDERSCORE_BOOL't => .Reduce_act .Prod'declarator_noattrend'1
  | .TYPEDEF_NAME't => .Reduce_act .Prod'declarator_noattrend'1
  | .TYPEDEF't => .Reduce_act .Prod'declarator_noattrend'1
  | .STRUCT't => .Reduce_act .Prod'declarator_noattrend'1
  | .STATIC_ASSERT't => .Reduce_act .Prod'declarator_noattrend'1
  | .STATIC't => .Reduce_act .Prod'declarator_noattrend'1
  | .SIGNED't => .Reduce_act .Prod'declarator_noattrend'1
  | .SHORT't => .Reduce_act .Prod'declarator_noattrend'1
  | .SEMICOLON't => .Reduce_act .Prod'declarator_noattrend'1
  | .RPAREN't => .Reduce_act .Prod'declarator_noattrend'1
  | .RESTRICT't => .Reduce_act .Prod'declarator_noattrend'1
  | .REGISTER't => .Reduce_act .Prod'declarator_noattrend'1
  | .PACKED't => .Reduce_act .Prod'declarator_noattrend'1
  | .NORETURN't => .Reduce_act .Prod'declarator_noattrend'1
  | .LPAREN't => .Shift_act (nis 490) rfl
  | .LONG't => .Reduce_act .Prod'declarator_noattrend'1
  | .LBRACK't => .Shift_act (nis 409) rfl
  | .LBRACE't => .Reduce_act .Prod'declarator_noattrend'1
  | .INT't => .Reduce_act .Prod'declarator_noattrend'1
  | .INLINE't => .Reduce_act .Prod'declarator_noattrend'1
  | .FLOAT16't => .Reduce_act .Prod'declarator_noattrend'1
  | .FLOAT't => .Reduce_act .Prod'declarator_noattrend'1
  | .EXTERN't => .Reduce_act .Prod'declarator_noattrend'1
  | .EQ't => .Reduce_act .Prod'declarator_noattrend'1
  | .ENUM't => .Reduce_act .Prod'declarator_noattrend'1
  | .DOUBLE't => .Reduce_act .Prod'declarator_noattrend'1
  | .CONST't => .Reduce_act .Prod'declarator_noattrend'1
  | .COMMA't => .Reduce_act .Prod'declarator_noattrend'1
  | .COLON't => .Reduce_act .Prod'declarator_noattrend'1
  | .CHAR't => .Reduce_act .Prod'declarator_noattrend'1
  | .AUTO't => .Reduce_act .Prod'declarator_noattrend'1
  | .ATTRIBUTE't => .Reduce_act .Prod'declarator_noattrend'1
  | .ALIGNAS't => .Reduce_act .Prod'declarator_noattrend'1
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_174`. -/
def lookahead_Ninit_Nis_174 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VOLATILE't => .Shift_act (nis 663) rfl
  | .VOID't => .Shift_act (nis 662) rfl
  | .VAR_NAME't => .Shift_act (nis 489) rfl
  | .UNSIGNED't => .Shift_act (nis 661) rfl
  | .UNION't => .Shift_act (nis 660) rfl
  | .UNDERSCORE_BOOL't => .Shift_act (nis 659) rfl
  | .TYPEDEF_NAME't => .Shift_act (nis 658) rfl
  | .TYPEDEF't => .Shift_act (nis 657) rfl
  | .STRUCT't => .Shift_act (nis 656) rfl
  | .STATIC't => .Shift_act (nis 488) rfl
  | .SIGNED't => .Shift_act (nis 645) rfl
  | .SHORT't => .Shift_act (nis 644) rfl
  | .RPAREN't => .Shift_act (nis 487) rfl
  | .RESTRICT't => .Shift_act (nis 643) rfl
  | .REGISTER't => .Shift_act (nis 486) rfl
  | .PACKED't => .Shift_act (nis 642) rfl
  | .NORETURN't => .Shift_act (nis 485) rfl
  | .LONG't => .Shift_act (nis 639) rfl
  | .INT't => .Shift_act (nis 638) rfl
  | .INLINE't => .Shift_act (nis 484) rfl
  | .FLOAT16't => .Shift_act (nis 627) rfl
  | .FLOAT't => .Shift_act (nis 626) rfl
  | .EXTERN't => .Shift_act (nis 483) rfl
  | .ENUM't => .Shift_act (nis 625) rfl
  | .DOUBLE't => .Shift_act (nis 611) rfl
  | .CONST't => .Shift_act (nis 610) rfl
  | .CHAR't => .Shift_act (nis 609) rfl
  | .AUTO't => .Shift_act (nis 482) rfl
  | .ATTRIBUTE't => .Shift_act (nis 624) rfl
  | .ALIGNAS't => .Shift_act (nis 608) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_183`. -/
def lookahead_Ninit_Nis_183 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VOLATILE't => .Shift_act (nis 663) rfl
  | .VOID't => .Shift_act (nis 662) rfl
  | .VAR_NAME't => .Reduce_act .Prod'declaration_specifiers_typespec_opt'4
  | .UNSIGNED't => .Shift_act (nis 661) rfl
  | .UNION't => .Shift_act (nis 660) rfl
  | .UNDERSCORE_BOOL't => .Shift_act (nis 659) rfl
  | .TYPEDEF_NAME't => .Shift_act (nis 658) rfl
  | .TYPEDEF't => .Shift_act (nis 657) rfl
  | .STRUCT't => .Shift_act (nis 656) rfl
  | .STATIC't => .Shift_act (nis 488) rfl
  | .STAR't => .Reduce_act .Prod'declaration_specifiers_typespec_opt'4
  | .SIGNED't => .Shift_act (nis 645) rfl
  | .SHORT't => .Shift_act (nis 644) rfl
  | .SEMICOLON't => .Reduce_act .Prod'declaration_specifiers_typespec_opt'4
  | .RPAREN't => .Reduce_act .Prod'declaration_specifiers_typespec_opt'4
  | .RESTRICT't => .Shift_act (nis 643) rfl
  | .REGISTER't => .Shift_act (nis 486) rfl
  | .PACKED't => .Shift_act (nis 642) rfl
  | .NORETURN't => .Shift_act (nis 485) rfl
  | .LPAREN't => .Reduce_act .Prod'declaration_specifiers_typespec_opt'4
  | .LONG't => .Shift_act (nis 639) rfl
  | .LBRACK't => .Reduce_act .Prod'declaration_specifiers_typespec_opt'4
  | .INT't => .Shift_act (nis 638) rfl
  | .INLINE't => .Shift_act (nis 484) rfl
  | .FLOAT16't => .Shift_act (nis 627) rfl
  | .FLOAT't => .Shift_act (nis 626) rfl
  | .EXTERN't => .Shift_act (nis 483) rfl
  | .ENUM't => .Shift_act (nis 625) rfl
  | .DOUBLE't => .Shift_act (nis 611) rfl
  | .CONST't => .Shift_act (nis 610) rfl
  | .COMMA't => .Reduce_act .Prod'declaration_specifiers_typespec_opt'4
  | .CHAR't => .Shift_act (nis 609) rfl
  | .AUTO't => .Shift_act (nis 482) rfl
  | .ATTRIBUTE't => .Shift_act (nis 624) rfl
  | .ALIGNAS't => .Shift_act (nis 608) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_184`. -/
def lookahead_Ninit_Nis_184 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VOLATILE't => .Shift_act (nis 663) rfl
  | .VOID't => .Shift_act (nis 662) rfl
  | .VAR_NAME't => .Reduce_act .Prod'declaration_specifiers_typespec_opt'4
  | .UNSIGNED't => .Shift_act (nis 661) rfl
  | .UNION't => .Shift_act (nis 660) rfl
  | .UNDERSCORE_BOOL't => .Shift_act (nis 659) rfl
  | .TYPEDEF_NAME't => .Shift_act (nis 658) rfl
  | .TYPEDEF't => .Shift_act (nis 657) rfl
  | .STRUCT't => .Shift_act (nis 656) rfl
  | .STATIC't => .Shift_act (nis 488) rfl
  | .STAR't => .Reduce_act .Prod'declaration_specifiers_typespec_opt'4
  | .SIGNED't => .Shift_act (nis 645) rfl
  | .SHORT't => .Shift_act (nis 644) rfl
  | .SEMICOLON't => .Reduce_act .Prod'declaration_specifiers_typespec_opt'4
  | .RPAREN't => .Reduce_act .Prod'declaration_specifiers_typespec_opt'4
  | .RESTRICT't => .Shift_act (nis 643) rfl
  | .REGISTER't => .Shift_act (nis 486) rfl
  | .PACKED't => .Shift_act (nis 642) rfl
  | .NORETURN't => .Shift_act (nis 485) rfl
  | .LPAREN't => .Reduce_act .Prod'declaration_specifiers_typespec_opt'4
  | .LONG't => .Shift_act (nis 639) rfl
  | .LBRACK't => .Reduce_act .Prod'declaration_specifiers_typespec_opt'4
  | .INT't => .Shift_act (nis 638) rfl
  | .INLINE't => .Shift_act (nis 484) rfl
  | .FLOAT16't => .Shift_act (nis 627) rfl
  | .FLOAT't => .Shift_act (nis 626) rfl
  | .EXTERN't => .Shift_act (nis 483) rfl
  | .ENUM't => .Shift_act (nis 625) rfl
  | .DOUBLE't => .Shift_act (nis 611) rfl
  | .CONST't => .Shift_act (nis 610) rfl
  | .COMMA't => .Reduce_act .Prod'declaration_specifiers_typespec_opt'4
  | .CHAR't => .Shift_act (nis 609) rfl
  | .AUTO't => .Shift_act (nis 482) rfl
  | .ATTRIBUTE't => .Shift_act (nis 624) rfl
  | .ALIGNAS't => .Shift_act (nis 608) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_185`. -/
def lookahead_Ninit_Nis_185 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VOLATILE't => .Shift_act (nis 663) rfl
  | .VOID't => .Shift_act (nis 662) rfl
  | .VAR_NAME't => .Reduce_act .Prod'declaration_specifiers_typespec_opt'4
  | .UNSIGNED't => .Shift_act (nis 661) rfl
  | .UNION't => .Shift_act (nis 660) rfl
  | .UNDERSCORE_BOOL't => .Shift_act (nis 659) rfl
  | .TYPEDEF_NAME't => .Shift_act (nis 658) rfl
  | .TYPEDEF't => .Shift_act (nis 657) rfl
  | .STRUCT't => .Shift_act (nis 656) rfl
  | .STATIC't => .Shift_act (nis 488) rfl
  | .STAR't => .Reduce_act .Prod'declaration_specifiers_typespec_opt'4
  | .SIGNED't => .Shift_act (nis 645) rfl
  | .SHORT't => .Shift_act (nis 644) rfl
  | .SEMICOLON't => .Reduce_act .Prod'declaration_specifiers_typespec_opt'4
  | .RPAREN't => .Reduce_act .Prod'declaration_specifiers_typespec_opt'4
  | .RESTRICT't => .Shift_act (nis 643) rfl
  | .REGISTER't => .Shift_act (nis 486) rfl
  | .PACKED't => .Shift_act (nis 642) rfl
  | .NORETURN't => .Shift_act (nis 485) rfl
  | .LPAREN't => .Reduce_act .Prod'declaration_specifiers_typespec_opt'4
  | .LONG't => .Shift_act (nis 639) rfl
  | .LBRACK't => .Reduce_act .Prod'declaration_specifiers_typespec_opt'4
  | .INT't => .Shift_act (nis 638) rfl
  | .INLINE't => .Shift_act (nis 484) rfl
  | .FLOAT16't => .Shift_act (nis 627) rfl
  | .FLOAT't => .Shift_act (nis 626) rfl
  | .EXTERN't => .Shift_act (nis 483) rfl
  | .ENUM't => .Shift_act (nis 625) rfl
  | .DOUBLE't => .Shift_act (nis 611) rfl
  | .CONST't => .Shift_act (nis 610) rfl
  | .COMMA't => .Reduce_act .Prod'declaration_specifiers_typespec_opt'4
  | .CHAR't => .Shift_act (nis 609) rfl
  | .AUTO't => .Shift_act (nis 482) rfl
  | .ATTRIBUTE't => .Shift_act (nis 624) rfl
  | .ALIGNAS't => .Shift_act (nis 608) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_186`. -/
def lookahead_Ninit_Nis_186 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VOLATILE't => .Shift_act (nis 663) rfl
  | .VOID't => .Shift_act (nis 662) rfl
  | .VAR_NAME't => .Reduce_act .Prod'declaration_specifiers_typespec_opt'4
  | .UNSIGNED't => .Shift_act (nis 661) rfl
  | .UNION't => .Shift_act (nis 660) rfl
  | .UNDERSCORE_BOOL't => .Shift_act (nis 659) rfl
  | .TYPEDEF_NAME't => .Shift_act (nis 658) rfl
  | .TYPEDEF't => .Shift_act (nis 657) rfl
  | .STRUCT't => .Shift_act (nis 656) rfl
  | .STATIC't => .Shift_act (nis 488) rfl
  | .STAR't => .Reduce_act .Prod'declaration_specifiers_typespec_opt'4
  | .SIGNED't => .Shift_act (nis 645) rfl
  | .SHORT't => .Shift_act (nis 644) rfl
  | .SEMICOLON't => .Reduce_act .Prod'declaration_specifiers_typespec_opt'4
  | .RPAREN't => .Reduce_act .Prod'declaration_specifiers_typespec_opt'4
  | .RESTRICT't => .Shift_act (nis 643) rfl
  | .REGISTER't => .Shift_act (nis 486) rfl
  | .PACKED't => .Shift_act (nis 642) rfl
  | .NORETURN't => .Shift_act (nis 485) rfl
  | .LPAREN't => .Reduce_act .Prod'declaration_specifiers_typespec_opt'4
  | .LONG't => .Shift_act (nis 639) rfl
  | .LBRACK't => .Reduce_act .Prod'declaration_specifiers_typespec_opt'4
  | .INT't => .Shift_act (nis 638) rfl
  | .INLINE't => .Shift_act (nis 484) rfl
  | .FLOAT16't => .Shift_act (nis 627) rfl
  | .FLOAT't => .Shift_act (nis 626) rfl
  | .EXTERN't => .Shift_act (nis 483) rfl
  | .ENUM't => .Shift_act (nis 625) rfl
  | .DOUBLE't => .Shift_act (nis 611) rfl
  | .CONST't => .Shift_act (nis 610) rfl
  | .COMMA't => .Reduce_act .Prod'declaration_specifiers_typespec_opt'4
  | .CHAR't => .Shift_act (nis 609) rfl
  | .AUTO't => .Shift_act (nis 482) rfl
  | .ATTRIBUTE't => .Shift_act (nis 624) rfl
  | .ALIGNAS't => .Shift_act (nis 608) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_187`. -/
def lookahead_Ninit_Nis_187 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VOLATILE't => .Shift_act (nis 663) rfl
  | .VOID't => .Shift_act (nis 662) rfl
  | .VAR_NAME't => .Reduce_act .Prod'declaration_specifiers_typespec_opt'4
  | .UNSIGNED't => .Shift_act (nis 661) rfl
  | .UNION't => .Shift_act (nis 660) rfl
  | .UNDERSCORE_BOOL't => .Shift_act (nis 659) rfl
  | .TYPEDEF_NAME't => .Shift_act (nis 658) rfl
  | .TYPEDEF't => .Shift_act (nis 657) rfl
  | .STRUCT't => .Shift_act (nis 656) rfl
  | .STATIC't => .Shift_act (nis 488) rfl
  | .STAR't => .Reduce_act .Prod'declaration_specifiers_typespec_opt'4
  | .SIGNED't => .Shift_act (nis 645) rfl
  | .SHORT't => .Shift_act (nis 644) rfl
  | .SEMICOLON't => .Reduce_act .Prod'declaration_specifiers_typespec_opt'4
  | .RPAREN't => .Reduce_act .Prod'declaration_specifiers_typespec_opt'4
  | .RESTRICT't => .Shift_act (nis 643) rfl
  | .REGISTER't => .Shift_act (nis 486) rfl
  | .PACKED't => .Shift_act (nis 642) rfl
  | .NORETURN't => .Shift_act (nis 485) rfl
  | .LPAREN't => .Reduce_act .Prod'declaration_specifiers_typespec_opt'4
  | .LONG't => .Shift_act (nis 639) rfl
  | .LBRACK't => .Reduce_act .Prod'declaration_specifiers_typespec_opt'4
  | .INT't => .Shift_act (nis 638) rfl
  | .INLINE't => .Shift_act (nis 484) rfl
  | .FLOAT16't => .Shift_act (nis 627) rfl
  | .FLOAT't => .Shift_act (nis 626) rfl
  | .EXTERN't => .Shift_act (nis 483) rfl
  | .ENUM't => .Shift_act (nis 625) rfl
  | .DOUBLE't => .Shift_act (nis 611) rfl
  | .CONST't => .Shift_act (nis 610) rfl
  | .COMMA't => .Reduce_act .Prod'declaration_specifiers_typespec_opt'4
  | .CHAR't => .Shift_act (nis 609) rfl
  | .AUTO't => .Shift_act (nis 482) rfl
  | .ATTRIBUTE't => .Shift_act (nis 624) rfl
  | .ALIGNAS't => .Shift_act (nis 608) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_194`. -/
def lookahead_Ninit_Nis_194 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VOLATILE't => .Shift_act (nis 663) rfl
  | .VOID't => .Shift_act (nis 662) rfl
  | .UNSIGNED't => .Shift_act (nis 661) rfl
  | .UNION't => .Shift_act (nis 660) rfl
  | .UNDERSCORE_BOOL't => .Shift_act (nis 659) rfl
  | .TYPEDEF_NAME't => .Shift_act (nis 658) rfl
  | .TYPEDEF't => .Shift_act (nis 657) rfl
  | .STRUCT't => .Shift_act (nis 656) rfl
  | .STATIC't => .Shift_act (nis 488) rfl
  | .SIGNED't => .Shift_act (nis 645) rfl
  | .SHORT't => .Shift_act (nis 644) rfl
  | .RESTRICT't => .Shift_act (nis 643) rfl
  | .REGISTER't => .Shift_act (nis 486) rfl
  | .PACKED't => .Shift_act (nis 642) rfl
  | .NORETURN't => .Shift_act (nis 485) rfl
  | .LONG't => .Shift_act (nis 639) rfl
  | .INT't => .Shift_act (nis 638) rfl
  | .INLINE't => .Shift_act (nis 484) rfl
  | .FLOAT16't => .Shift_act (nis 627) rfl
  | .FLOAT't => .Shift_act (nis 626) rfl
  | .EXTERN't => .Shift_act (nis 483) rfl
  | .ENUM't => .Shift_act (nis 625) rfl
  | .DOUBLE't => .Shift_act (nis 611) rfl
  | .CONST't => .Shift_act (nis 610) rfl
  | .CHAR't => .Shift_act (nis 609) rfl
  | .AUTO't => .Shift_act (nis 482) rfl
  | .ATTRIBUTE't => .Shift_act (nis 624) rfl
  | .ALIGNAS't => .Shift_act (nis 608) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_195`. -/
def lookahead_Ninit_Nis_195 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VOLATILE't => .Shift_act (nis 663) rfl
  | .VOID't => .Shift_act (nis 662) rfl
  | .UNSIGNED't => .Shift_act (nis 661) rfl
  | .UNION't => .Shift_act (nis 660) rfl
  | .UNDERSCORE_BOOL't => .Shift_act (nis 659) rfl
  | .TYPEDEF_NAME't => .Shift_act (nis 658) rfl
  | .TYPEDEF't => .Shift_act (nis 657) rfl
  | .STRUCT't => .Shift_act (nis 656) rfl
  | .STATIC't => .Shift_act (nis 488) rfl
  | .SIGNED't => .Shift_act (nis 645) rfl
  | .SHORT't => .Shift_act (nis 644) rfl
  | .RESTRICT't => .Shift_act (nis 643) rfl
  | .REGISTER't => .Shift_act (nis 486) rfl
  | .PACKED't => .Shift_act (nis 642) rfl
  | .NORETURN't => .Shift_act (nis 485) rfl
  | .LONG't => .Shift_act (nis 639) rfl
  | .INT't => .Shift_act (nis 638) rfl
  | .INLINE't => .Shift_act (nis 484) rfl
  | .FLOAT16't => .Shift_act (nis 627) rfl
  | .FLOAT't => .Shift_act (nis 626) rfl
  | .EXTERN't => .Shift_act (nis 483) rfl
  | .ENUM't => .Shift_act (nis 625) rfl
  | .DOUBLE't => .Shift_act (nis 611) rfl
  | .CONST't => .Shift_act (nis 610) rfl
  | .CHAR't => .Shift_act (nis 609) rfl
  | .AUTO't => .Shift_act (nis 482) rfl
  | .ATTRIBUTE't => .Shift_act (nis 624) rfl
  | .ALIGNAS't => .Shift_act (nis 608) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_196`. -/
def lookahead_Ninit_Nis_196 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VOLATILE't => .Shift_act (nis 663) rfl
  | .VOID't => .Shift_act (nis 662) rfl
  | .UNSIGNED't => .Shift_act (nis 661) rfl
  | .UNION't => .Shift_act (nis 660) rfl
  | .UNDERSCORE_BOOL't => .Shift_act (nis 659) rfl
  | .TYPEDEF_NAME't => .Shift_act (nis 658) rfl
  | .TYPEDEF't => .Shift_act (nis 657) rfl
  | .STRUCT't => .Shift_act (nis 656) rfl
  | .STATIC't => .Shift_act (nis 488) rfl
  | .SIGNED't => .Shift_act (nis 645) rfl
  | .SHORT't => .Shift_act (nis 644) rfl
  | .RESTRICT't => .Shift_act (nis 643) rfl
  | .REGISTER't => .Shift_act (nis 486) rfl
  | .PACKED't => .Shift_act (nis 642) rfl
  | .NORETURN't => .Shift_act (nis 485) rfl
  | .LONG't => .Shift_act (nis 639) rfl
  | .INT't => .Shift_act (nis 638) rfl
  | .INLINE't => .Shift_act (nis 484) rfl
  | .FLOAT16't => .Shift_act (nis 627) rfl
  | .FLOAT't => .Shift_act (nis 626) rfl
  | .EXTERN't => .Shift_act (nis 483) rfl
  | .ENUM't => .Shift_act (nis 625) rfl
  | .DOUBLE't => .Shift_act (nis 611) rfl
  | .CONST't => .Shift_act (nis 610) rfl
  | .CHAR't => .Shift_act (nis 609) rfl
  | .AUTO't => .Shift_act (nis 482) rfl
  | .ATTRIBUTE't => .Shift_act (nis 624) rfl
  | .ALIGNAS't => .Shift_act (nis 608) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_198`. -/
def lookahead_Ninit_Nis_198 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VOLATILE't => .Shift_act (nis 663) rfl
  | .VOID't => .Shift_act (nis 662) rfl
  | .UNSIGNED't => .Shift_act (nis 661) rfl
  | .UNION't => .Shift_act (nis 660) rfl
  | .UNDERSCORE_BOOL't => .Shift_act (nis 659) rfl
  | .TYPEDEF_NAME't => .Shift_act (nis 658) rfl
  | .TYPEDEF't => .Shift_act (nis 657) rfl
  | .STRUCT't => .Shift_act (nis 656) rfl
  | .STATIC't => .Shift_act (nis 488) rfl
  | .SIGNED't => .Shift_act (nis 645) rfl
  | .SHORT't => .Shift_act (nis 644) rfl
  | .RESTRICT't => .Shift_act (nis 643) rfl
  | .REGISTER't => .Shift_act (nis 486) rfl
  | .PACKED't => .Shift_act (nis 642) rfl
  | .NORETURN't => .Shift_act (nis 485) rfl
  | .LONG't => .Shift_act (nis 639) rfl
  | .INT't => .Shift_act (nis 638) rfl
  | .INLINE't => .Shift_act (nis 484) rfl
  | .FLOAT16't => .Shift_act (nis 627) rfl
  | .FLOAT't => .Shift_act (nis 626) rfl
  | .EXTERN't => .Shift_act (nis 483) rfl
  | .ENUM't => .Shift_act (nis 625) rfl
  | .DOUBLE't => .Shift_act (nis 611) rfl
  | .CONST't => .Shift_act (nis 610) rfl
  | .CHAR't => .Shift_act (nis 609) rfl
  | .AUTO't => .Shift_act (nis 482) rfl
  | .ATTRIBUTE't => .Shift_act (nis 624) rfl
  | .ALIGNAS't => .Shift_act (nis 608) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_202`. -/
def lookahead_Ninit_Nis_202 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .RPAREN't => .Shift_act (nis 461) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_204`. -/
def lookahead_Ninit_Nis_204 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .RPAREN't => .Reduce_act .Prod'parameter_type_list'0
  | .COMMA't => .Shift_act (nis 459) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_205`. -/
def lookahead_Ninit_Nis_205 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VOLATILE't => .Shift_act (nis 663) rfl
  | .VOID't => .Shift_act (nis 662) rfl
  | .UNSIGNED't => .Shift_act (nis 661) rfl
  | .UNION't => .Shift_act (nis 660) rfl
  | .UNDERSCORE_BOOL't => .Shift_act (nis 659) rfl
  | .TYPEDEF_NAME't => .Shift_act (nis 658) rfl
  | .TYPEDEF't => .Shift_act (nis 657) rfl
  | .STRUCT't => .Shift_act (nis 656) rfl
  | .STATIC't => .Shift_act (nis 488) rfl
  | .SIGNED't => .Shift_act (nis 645) rfl
  | .SHORT't => .Shift_act (nis 644) rfl
  | .RESTRICT't => .Shift_act (nis 643) rfl
  | .REGISTER't => .Shift_act (nis 486) rfl
  | .PACKED't => .Shift_act (nis 642) rfl
  | .NORETURN't => .Shift_act (nis 485) rfl
  | .LONG't => .Shift_act (nis 639) rfl
  | .INT't => .Shift_act (nis 638) rfl
  | .INLINE't => .Shift_act (nis 484) rfl
  | .FLOAT16't => .Shift_act (nis 627) rfl
  | .FLOAT't => .Shift_act (nis 626) rfl
  | .EXTERN't => .Shift_act (nis 483) rfl
  | .ENUM't => .Shift_act (nis 625) rfl
  | .ELLIPSIS't => .Shift_act (nis 458) rfl
  | .DOUBLE't => .Shift_act (nis 611) rfl
  | .CONST't => .Shift_act (nis 610) rfl
  | .CHAR't => .Shift_act (nis 609) rfl
  | .AUTO't => .Shift_act (nis 482) rfl
  | .ATTRIBUTE't => .Shift_act (nis 624) rfl
  | .ALIGNAS't => .Shift_act (nis 608) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_208`. -/
def lookahead_Ninit_Nis_208 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VAR_NAME't => .Shift_act (nis 502) rfl
  | .STAR't => .Shift_act (nis 501) rfl
  | .RPAREN't => .Reduce_act .Prod'parameter_declaration'2
  | .LPAREN't => .Shift_act (nis 455) rfl
  | .LBRACK't => .Shift_act (nis 453) rfl
  | .COMMA't => .Reduce_act .Prod'parameter_declaration'2
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_209`. -/
def lookahead_Ninit_Nis_209 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VOLATILE't => .Shift_act (nis 663) rfl
  | .VOID't => .Shift_act (nis 662) rfl
  | .VAR_NAME't => .Shift_act (nis 502) rfl
  | .UNSIGNED't => .Shift_act (nis 661) rfl
  | .UNION't => .Shift_act (nis 660) rfl
  | .UNDERSCORE_BOOL't => .Shift_act (nis 659) rfl
  | .TYPEDEF_NAME't => .Shift_act (nis 658) rfl
  | .TYPEDEF't => .Shift_act (nis 657) rfl
  | .STRUCT't => .Shift_act (nis 656) rfl
  | .STATIC't => .Shift_act (nis 488) rfl
  | .STAR't => .Shift_act (nis 501) rfl
  | .SIGNED't => .Shift_act (nis 645) rfl
  | .SHORT't => .Shift_act (nis 644) rfl
  | .RPAREN't => .Shift_act (nis 454) rfl
  | .RESTRICT't => .Shift_act (nis 643) rfl
  | .REGISTER't => .Shift_act (nis 486) rfl
  | .PACKED't => .Shift_act (nis 642) rfl
  | .NORETURN't => .Shift_act (nis 485) rfl
  | .LPAREN't => .Shift_act (nis 455) rfl
  | .LONG't => .Shift_act (nis 639) rfl
  | .LBRACK't => .Shift_act (nis 453) rfl
  | .INT't => .Shift_act (nis 638) rfl
  | .INLINE't => .Shift_act (nis 484) rfl
  | .FLOAT16't => .Shift_act (nis 627) rfl
  | .FLOAT't => .Shift_act (nis 626) rfl
  | .EXTERN't => .Shift_act (nis 483) rfl
  | .ENUM't => .Shift_act (nis 625) rfl
  | .DOUBLE't => .Shift_act (nis 611) rfl
  | .CONST't => .Shift_act (nis 610) rfl
  | .CHAR't => .Shift_act (nis 609) rfl
  | .AUTO't => .Shift_act (nis 482) rfl
  | .ATTRIBUTE't => .Shift_act (nis 624) rfl
  | .ALIGNAS't => .Shift_act (nis 608) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_211`. -/
def lookahead_Ninit_Nis_211 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VOLATILE't => .Shift_act (nis 663) rfl
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STATIC't => .Shift_act (nis 452) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .RESTRICT't => .Shift_act (nis 643) rfl
  | .RBRACK't => .Shift_act (nis 446) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .PACKED't => .Shift_act (nis 642) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .CONST't => .Shift_act (nis 610) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .ATTRIBUTE't => .Shift_act (nis 624) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | .ALIGNAS't => .Shift_act (nis 608) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_212`. -/
def lookahead_Ninit_Nis_212 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VOLATILE't => .Shift_act (nis 663) rfl
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .RESTRICT't => .Shift_act (nis 643) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .PACKED't => .Shift_act (nis 642) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .CONST't => .Shift_act (nis 610) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .ATTRIBUTE't => .Shift_act (nis 624) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | .ALIGNAS't => .Shift_act (nis 608) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_213`. -/
def lookahead_Ninit_Nis_213 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VOLATILE't => .Shift_act (nis 663) rfl
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .RESTRICT't => .Shift_act (nis 643) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .PACKED't => .Shift_act (nis 642) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .CONST't => .Shift_act (nis 610) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .ATTRIBUTE't => .Shift_act (nis 624) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | .ALIGNAS't => .Shift_act (nis 608) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_214`. -/
def lookahead_Ninit_Nis_214 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .RBRACK't => .Shift_act (nis 449) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_216`. -/
def lookahead_Ninit_Nis_216 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .RBRACK't => .Shift_act (nis 447) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_219`. -/
def lookahead_Ninit_Nis_219 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VOLATILE't => .Shift_act (nis 663) rfl
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STATIC't => .Shift_act (nis 444) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .RESTRICT't => .Shift_act (nis 643) rfl
  | .RBRACK't => .Shift_act (nis 441) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .PACKED't => .Shift_act (nis 642) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .CONST't => .Shift_act (nis 610) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .ATTRIBUTE't => .Shift_act (nis 624) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | .ALIGNAS't => .Shift_act (nis 608) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_220`. -/
def lookahead_Ninit_Nis_220 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_221`. -/
def lookahead_Ninit_Nis_221 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .RBRACK't => .Shift_act (nis 442) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_224`. -/
def lookahead_Ninit_Nis_224 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .RBRACK't => .Shift_act (nis 439) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_226`. -/
def lookahead_Ninit_Nis_226 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .RBRACK't => .Shift_act (nis 437) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_228`. -/
def lookahead_Ninit_Nis_228 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VAR_NAME't => .Shift_act (nis 502) rfl
  | .RPAREN't => .Reduce_act .Prod'abstract_declarator'0
  | .LPAREN't => .Shift_act (nis 455) rfl
  | .LBRACK't => .Shift_act (nis 453) rfl
  | .COMMA't => .Reduce_act .Prod'abstract_declarator'0
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_229`. -/
def lookahead_Ninit_Nis_229 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .RPAREN't => .Reduce_act .Prod'abstract_declarator'1
  | .LPAREN't => .Shift_act (nis 434) rfl
  | .LBRACK't => .Shift_act (nis 429) rfl
  | .COMMA't => .Reduce_act .Prod'abstract_declarator'1
  | .COLON't => .Reduce_act .Prod'abstract_declarator'1
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_230`. -/
def lookahead_Ninit_Nis_230 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VOLATILE't => .Shift_act (nis 663) rfl
  | .VOID't => .Shift_act (nis 662) rfl
  | .UNSIGNED't => .Shift_act (nis 661) rfl
  | .UNION't => .Shift_act (nis 660) rfl
  | .UNDERSCORE_BOOL't => .Shift_act (nis 659) rfl
  | .TYPEDEF_NAME't => .Shift_act (nis 658) rfl
  | .TYPEDEF't => .Shift_act (nis 657) rfl
  | .STRUCT't => .Shift_act (nis 656) rfl
  | .STATIC't => .Shift_act (nis 488) rfl
  | .SIGNED't => .Shift_act (nis 645) rfl
  | .SHORT't => .Shift_act (nis 644) rfl
  | .RPAREN't => .Shift_act (nis 433) rfl
  | .RESTRICT't => .Shift_act (nis 643) rfl
  | .REGISTER't => .Shift_act (nis 486) rfl
  | .PACKED't => .Shift_act (nis 642) rfl
  | .NORETURN't => .Shift_act (nis 485) rfl
  | .LONG't => .Shift_act (nis 639) rfl
  | .INT't => .Shift_act (nis 638) rfl
  | .INLINE't => .Shift_act (nis 484) rfl
  | .FLOAT16't => .Shift_act (nis 627) rfl
  | .FLOAT't => .Shift_act (nis 626) rfl
  | .EXTERN't => .Shift_act (nis 483) rfl
  | .ENUM't => .Shift_act (nis 625) rfl
  | .DOUBLE't => .Shift_act (nis 611) rfl
  | .CONST't => .Shift_act (nis 610) rfl
  | .CHAR't => .Shift_act (nis 609) rfl
  | .AUTO't => .Shift_act (nis 482) rfl
  | .ATTRIBUTE't => .Shift_act (nis 624) rfl
  | .ALIGNAS't => .Shift_act (nis 608) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_232`. -/
def lookahead_Ninit_Nis_232 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .RPAREN't => .Shift_act (nis 431) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_235`. -/
def lookahead_Ninit_Nis_235 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VOLATILE't => .Shift_act (nis 663) rfl
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STATIC't => .Shift_act (nis 428) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .RESTRICT't => .Shift_act (nis 643) rfl
  | .RBRACK't => .Shift_act (nis 422) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .PACKED't => .Shift_act (nis 642) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .CONST't => .Shift_act (nis 610) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .ATTRIBUTE't => .Shift_act (nis 624) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | .ALIGNAS't => .Shift_act (nis 608) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_236`. -/
def lookahead_Ninit_Nis_236 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VOLATILE't => .Shift_act (nis 663) rfl
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .RESTRICT't => .Shift_act (nis 643) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .PACKED't => .Shift_act (nis 642) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .CONST't => .Shift_act (nis 610) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .ATTRIBUTE't => .Shift_act (nis 624) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | .ALIGNAS't => .Shift_act (nis 608) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_237`. -/
def lookahead_Ninit_Nis_237 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VOLATILE't => .Shift_act (nis 663) rfl
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .RESTRICT't => .Shift_act (nis 643) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .PACKED't => .Shift_act (nis 642) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .CONST't => .Shift_act (nis 610) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .ATTRIBUTE't => .Shift_act (nis 624) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | .ALIGNAS't => .Shift_act (nis 608) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_238`. -/
def lookahead_Ninit_Nis_238 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .RBRACK't => .Shift_act (nis 425) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_240`. -/
def lookahead_Ninit_Nis_240 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .RBRACK't => .Shift_act (nis 423) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_243`. -/
def lookahead_Ninit_Nis_243 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VOLATILE't => .Shift_act (nis 663) rfl
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STATIC't => .Shift_act (nis 420) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .RESTRICT't => .Shift_act (nis 643) rfl
  | .RBRACK't => .Shift_act (nis 417) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .PACKED't => .Shift_act (nis 642) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .CONST't => .Shift_act (nis 610) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .ATTRIBUTE't => .Shift_act (nis 624) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | .ALIGNAS't => .Shift_act (nis 608) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_244`. -/
def lookahead_Ninit_Nis_244 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_245`. -/
def lookahead_Ninit_Nis_245 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .RBRACK't => .Shift_act (nis 418) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_248`. -/
def lookahead_Ninit_Nis_248 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .RBRACK't => .Shift_act (nis 415) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_250`. -/
def lookahead_Ninit_Nis_250 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .RBRACK't => .Shift_act (nis 413) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_252`. -/
def lookahead_Ninit_Nis_252 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .RPAREN't => .Shift_act (nis 411) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_254`. -/
def lookahead_Ninit_Nis_254 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VOLATILE't => .Reduce_act .Prod'declarator_noattrend'0
  | .VOID't => .Reduce_act .Prod'declarator_noattrend'0
  | .UNSIGNED't => .Reduce_act .Prod'declarator_noattrend'0
  | .UNION't => .Reduce_act .Prod'declarator_noattrend'0
  | .UNDERSCORE_BOOL't => .Reduce_act .Prod'declarator_noattrend'0
  | .TYPEDEF_NAME't => .Reduce_act .Prod'declarator_noattrend'0
  | .TYPEDEF't => .Reduce_act .Prod'declarator_noattrend'0
  | .STRUCT't => .Reduce_act .Prod'declarator_noattrend'0
  | .STATIC_ASSERT't => .Reduce_act .Prod'declarator_noattrend'0
  | .STATIC't => .Reduce_act .Prod'declarator_noattrend'0
  | .SIGNED't => .Reduce_act .Prod'declarator_noattrend'0
  | .SHORT't => .Reduce_act .Prod'declarator_noattrend'0
  | .SEMICOLON't => .Reduce_act .Prod'declarator_noattrend'0
  | .RPAREN't => .Reduce_act .Prod'declarator_noattrend'0
  | .RESTRICT't => .Reduce_act .Prod'declarator_noattrend'0
  | .REGISTER't => .Reduce_act .Prod'declarator_noattrend'0
  | .PACKED't => .Reduce_act .Prod'declarator_noattrend'0
  | .NORETURN't => .Reduce_act .Prod'declarator_noattrend'0
  | .LPAREN't => .Shift_act (nis 490) rfl
  | .LONG't => .Reduce_act .Prod'declarator_noattrend'0
  | .LBRACK't => .Shift_act (nis 409) rfl
  | .LBRACE't => .Reduce_act .Prod'declarator_noattrend'0
  | .INT't => .Reduce_act .Prod'declarator_noattrend'0
  | .INLINE't => .Reduce_act .Prod'declarator_noattrend'0
  | .FLOAT16't => .Reduce_act .Prod'declarator_noattrend'0
  | .FLOAT't => .Reduce_act .Prod'declarator_noattrend'0
  | .EXTERN't => .Reduce_act .Prod'declarator_noattrend'0
  | .EQ't => .Reduce_act .Prod'declarator_noattrend'0
  | .ENUM't => .Reduce_act .Prod'declarator_noattrend'0
  | .DOUBLE't => .Reduce_act .Prod'declarator_noattrend'0
  | .CONST't => .Reduce_act .Prod'declarator_noattrend'0
  | .COMMA't => .Reduce_act .Prod'declarator_noattrend'0
  | .COLON't => .Reduce_act .Prod'declarator_noattrend'0
  | .CHAR't => .Reduce_act .Prod'declarator_noattrend'0
  | .AUTO't => .Reduce_act .Prod'declarator_noattrend'0
  | .ATTRIBUTE't => .Reduce_act .Prod'declarator_noattrend'0
  | .ALIGNAS't => .Reduce_act .Prod'declarator_noattrend'0
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_255`. -/
def lookahead_Ninit_Nis_255 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VOLATILE't => .Shift_act (nis 663) rfl
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STATIC't => .Shift_act (nis 408) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .RESTRICT't => .Shift_act (nis 643) rfl
  | .RBRACK't => .Shift_act (nis 402) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .PACKED't => .Shift_act (nis 642) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .CONST't => .Shift_act (nis 610) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .ATTRIBUTE't => .Shift_act (nis 624) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | .ALIGNAS't => .Shift_act (nis 608) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_256`. -/
def lookahead_Ninit_Nis_256 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VOLATILE't => .Shift_act (nis 663) rfl
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .RESTRICT't => .Shift_act (nis 643) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .PACKED't => .Shift_act (nis 642) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .CONST't => .Shift_act (nis 610) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .ATTRIBUTE't => .Shift_act (nis 624) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | .ALIGNAS't => .Shift_act (nis 608) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_257`. -/
def lookahead_Ninit_Nis_257 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VOLATILE't => .Shift_act (nis 663) rfl
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .RESTRICT't => .Shift_act (nis 643) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .PACKED't => .Shift_act (nis 642) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .CONST't => .Shift_act (nis 610) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .ATTRIBUTE't => .Shift_act (nis 624) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | .ALIGNAS't => .Shift_act (nis 608) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_258`. -/
def lookahead_Ninit_Nis_258 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .RBRACK't => .Shift_act (nis 405) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_260`. -/
def lookahead_Ninit_Nis_260 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .RBRACK't => .Shift_act (nis 403) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_263`. -/
def lookahead_Ninit_Nis_263 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VOLATILE't => .Shift_act (nis 663) rfl
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STATIC't => .Shift_act (nis 400) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .RESTRICT't => .Shift_act (nis 643) rfl
  | .RBRACK't => .Shift_act (nis 397) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .PACKED't => .Shift_act (nis 642) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .CONST't => .Shift_act (nis 610) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .ATTRIBUTE't => .Shift_act (nis 624) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | .ALIGNAS't => .Shift_act (nis 608) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_264`. -/
def lookahead_Ninit_Nis_264 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_265`. -/
def lookahead_Ninit_Nis_265 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .RBRACK't => .Shift_act (nis 398) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_268`. -/
def lookahead_Ninit_Nis_268 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .RBRACK't => .Shift_act (nis 395) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_270`. -/
def lookahead_Ninit_Nis_270 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .RBRACK't => .Shift_act (nis 393) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_272`. -/
def lookahead_Ninit_Nis_272 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .RPAREN't => .Reduce_act .Prod'abstract_declarator'2
  | .LPAREN't => .Shift_act (nis 434) rfl
  | .LBRACK't => .Shift_act (nis 429) rfl
  | .COMMA't => .Reduce_act .Prod'abstract_declarator'2
  | .COLON't => .Reduce_act .Prod'abstract_declarator'2
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_273`. -/
def lookahead_Ninit_Nis_273 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .SEMICOLON't => .Reduce_act .Prod'attribute_specifier_list'0
  | .RPAREN't => .Reduce_act .Prod'attribute_specifier_list'0
  | .PACKED't => .Shift_act (nis 642) rfl
  | .EQ't => .Reduce_act .Prod'attribute_specifier_list'0
  | .COMMA't => .Reduce_act .Prod'attribute_specifier_list'0
  | .COLON't => .Reduce_act .Prod'attribute_specifier_list'0
  | .ATTRIBUTE't => .Shift_act (nis 624) rfl
  | .ALIGNAS't => .Shift_act (nis 608) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_275`. -/
def lookahead_Ninit_Nis_275 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .SEMICOLON't => .Reduce_act .Prod'attribute_specifier_list'0
  | .RPAREN't => .Reduce_act .Prod'attribute_specifier_list'0
  | .PACKED't => .Shift_act (nis 642) rfl
  | .OTHER_NAME't => .Reduce_act .Prod'attribute_specifier_list'0
  | .LBRACE't => .Reduce_act .Prod'attribute_specifier_list'0
  | .EQ't => .Reduce_act .Prod'attribute_specifier_list'0
  | .COMMA't => .Reduce_act .Prod'attribute_specifier_list'0
  | .COLON't => .Reduce_act .Prod'attribute_specifier_list'0
  | .ATTRIBUTE't => .Shift_act (nis 624) rfl
  | .ALIGNAS't => .Shift_act (nis 608) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_277`. -/
def lookahead_Ninit_Nis_277 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .RPAREN't => .Shift_act (nis 386) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_279`. -/
def lookahead_Ninit_Nis_279 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .RPAREN't => .Shift_act (nis 384) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_283`. -/
def lookahead_Ninit_Nis_283 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .RPAREN't => .Shift_act (nis 380) rfl
  | .COMMA't => .Shift_act (nis 379) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_285`. -/
def lookahead_Ninit_Nis_285 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VAR_NAME't => .Shift_act (nis 378) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_287`. -/
def lookahead_Ninit_Nis_287 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_290`. -/
def lookahead_Ninit_Nis_290 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .SEMICOLON't => .Shift_act (nis 373) rfl
  | .COMMA't => .Shift_act (nis 372) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_292`. -/
def lookahead_Ninit_Nis_292 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VAR_NAME't => .Shift_act (nis 502) rfl
  | .STAR't => .Shift_act (nis 501) rfl
  | .LPAREN't => .Shift_act (nis 493) rfl
  | .COLON't => .Shift_act (nis 377) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_294`. -/
def lookahead_Ninit_Nis_294 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .SEMICOLON't => .Reduce_act .Prod'struct_declarator'0
  | .COMMA't => .Reduce_act .Prod'struct_declarator'0
  | .COLON't => .Shift_act (nis 369) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_295`. -/
def lookahead_Ninit_Nis_295 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_299`. -/
def lookahead_Ninit_Nis_299 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VOLATILE't => .Shift_act (nis 663) rfl
  | .VOID't => .Shift_act (nis 662) rfl
  | .UNSIGNED't => .Shift_act (nis 661) rfl
  | .UNION't => .Shift_act (nis 660) rfl
  | .UNDERSCORE_BOOL't => .Shift_act (nis 659) rfl
  | .TYPEDEF_NAME't => .Shift_act (nis 658) rfl
  | .STRUCT't => .Shift_act (nis 656) rfl
  | .STATIC_ASSERT't => .Shift_act (nis 655) rfl
  | .SIGNED't => .Shift_act (nis 645) rfl
  | .SHORT't => .Shift_act (nis 644) rfl
  | .RESTRICT't => .Shift_act (nis 643) rfl
  | .RBRACE't => .Shift_act (nis 364) rfl
  | .PACKED't => .Shift_act (nis 642) rfl
  | .LONG't => .Shift_act (nis 639) rfl
  | .INT't => .Shift_act (nis 638) rfl
  | .FLOAT16't => .Shift_act (nis 627) rfl
  | .FLOAT't => .Shift_act (nis 626) rfl
  | .ENUM't => .Shift_act (nis 625) rfl
  | .DOUBLE't => .Shift_act (nis 611) rfl
  | .CONST't => .Shift_act (nis 610) rfl
  | .CHAR't => .Shift_act (nis 609) rfl
  | .ATTRIBUTE't => .Shift_act (nis 624) rfl
  | .ALIGNAS't => .Shift_act (nis 608) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_303`. -/
def lookahead_Ninit_Nis_303 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .RPAREN't => .Shift_act (nis 360) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_305`. -/
def lookahead_Ninit_Nis_305 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .STAR't => .Shift_act (nis 501) rfl
  | .RPAREN't => .Reduce_act .Prod'type_name'0
  | .LPAREN't => .Shift_act (nis 358) rfl
  | .LBRACK't => .Shift_act (nis 453) rfl
  | .COMMA't => .Reduce_act .Prod'type_name'0
  | .COLON't => .Reduce_act .Prod'type_name'0
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_306`. -/
def lookahead_Ninit_Nis_306 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VOLATILE't => .Shift_act (nis 663) rfl
  | .VOID't => .Shift_act (nis 662) rfl
  | .UNSIGNED't => .Shift_act (nis 661) rfl
  | .UNION't => .Shift_act (nis 660) rfl
  | .UNDERSCORE_BOOL't => .Shift_act (nis 659) rfl
  | .TYPEDEF_NAME't => .Shift_act (nis 658) rfl
  | .TYPEDEF't => .Shift_act (nis 657) rfl
  | .STRUCT't => .Shift_act (nis 656) rfl
  | .STATIC't => .Shift_act (nis 488) rfl
  | .STAR't => .Shift_act (nis 501) rfl
  | .SIGNED't => .Shift_act (nis 645) rfl
  | .SHORT't => .Shift_act (nis 644) rfl
  | .RPAREN't => .Shift_act (nis 454) rfl
  | .RESTRICT't => .Shift_act (nis 643) rfl
  | .REGISTER't => .Shift_act (nis 486) rfl
  | .PACKED't => .Shift_act (nis 642) rfl
  | .NORETURN't => .Shift_act (nis 485) rfl
  | .LPAREN't => .Shift_act (nis 358) rfl
  | .LONG't => .Shift_act (nis 639) rfl
  | .LBRACK't => .Shift_act (nis 453) rfl
  | .INT't => .Shift_act (nis 638) rfl
  | .INLINE't => .Shift_act (nis 484) rfl
  | .FLOAT16't => .Shift_act (nis 627) rfl
  | .FLOAT't => .Shift_act (nis 626) rfl
  | .EXTERN't => .Shift_act (nis 483) rfl
  | .ENUM't => .Shift_act (nis 625) rfl
  | .DOUBLE't => .Shift_act (nis 611) rfl
  | .CONST't => .Shift_act (nis 610) rfl
  | .CHAR't => .Shift_act (nis 609) rfl
  | .AUTO't => .Shift_act (nis 482) rfl
  | .ATTRIBUTE't => .Shift_act (nis 624) rfl
  | .ALIGNAS't => .Shift_act (nis 608) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_307`. -/
def lookahead_Ninit_Nis_307 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .RPAREN't => .Reduce_act .Prod'abstract_declarator'0
  | .LPAREN't => .Shift_act (nis 358) rfl
  | .LBRACK't => .Shift_act (nis 453) rfl
  | .COMMA't => .Reduce_act .Prod'abstract_declarator'0
  | .COLON't => .Reduce_act .Prod'abstract_declarator'0
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_309`. -/
def lookahead_Ninit_Nis_309 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .RPAREN't => .Shift_act (nis 354) rfl
  | .COMMA't => .Shift_act (nis 525) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_311`. -/
def lookahead_Ninit_Nis_311 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .RPAREN't => .Shift_act (nis 352) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_313`. -/
def lookahead_Ninit_Nis_313 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .RPAREN't => .Shift_act (nis 350) rfl
  | .COMMA't => .Shift_act (nis 525) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_315`. -/
def lookahead_Ninit_Nis_315 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .RPAREN't => .Shift_act (nis 348) rfl
  | .COMMA't => .Shift_act (nis 346) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_316`. -/
def lookahead_Ninit_Nis_316 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .RPAREN't => .Shift_act (nis 347) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_318`. -/
def lookahead_Ninit_Nis_318 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .RPAREN't => .Reduce_act .Prod'gcc_attribute'0
  | .PACKED't => .Shift_act (nis 621) rfl
  | .OTHER_NAME't => .Shift_act (nis 620) rfl
  | .CONST't => .Shift_act (nis 619) rfl
  | .COMMA't => .Reduce_act .Prod'gcc_attribute'0
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_321`. -/
def lookahead_Ninit_Nis_321 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .OTHER_NAME't => .Shift_act (nis 342) rfl
  | .LBRACE't => .Shift_act (nis 330) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_322`. -/
def lookahead_Ninit_Nis_322 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VOLATILE't => .Reduce_act .Prod'enum_specifier'4
  | .VOID't => .Reduce_act .Prod'enum_specifier'4
  | .VAR_NAME't => .Reduce_act .Prod'enum_specifier'4
  | .UNSIGNED't => .Reduce_act .Prod'enum_specifier'4
  | .UNION't => .Reduce_act .Prod'enum_specifier'4
  | .UNDERSCORE_BOOL't => .Reduce_act .Prod'enum_specifier'4
  | .TYPEDEF_NAME't => .Reduce_act .Prod'enum_specifier'4
  | .TYPEDEF't => .Reduce_act .Prod'enum_specifier'4
  | .STRUCT't => .Reduce_act .Prod'enum_specifier'4
  | .STATIC't => .Reduce_act .Prod'enum_specifier'4
  | .STAR't => .Reduce_act .Prod'enum_specifier'4
  | .SIGNED't => .Reduce_act .Prod'enum_specifier'4
  | .SHORT't => .Reduce_act .Prod'enum_specifier'4
  | .SEMICOLON't => .Reduce_act .Prod'enum_specifier'4
  | .RPAREN't => .Reduce_act .Prod'enum_specifier'4
  | .RESTRICT't => .Reduce_act .Prod'enum_specifier'4
  | .REGISTER't => .Reduce_act .Prod'enum_specifier'4
  | .PACKED't => .Reduce_act .Prod'enum_specifier'4
  | .NORETURN't => .Reduce_act .Prod'enum_specifier'4
  | .LPAREN't => .Reduce_act .Prod'enum_specifier'4
  | .LONG't => .Reduce_act .Prod'enum_specifier'4
  | .LBRACK't => .Reduce_act .Prod'enum_specifier'4
  | .LBRACE't => .Shift_act (nis 341) rfl
  | .INT't => .Reduce_act .Prod'enum_specifier'4
  | .INLINE't => .Reduce_act .Prod'enum_specifier'4
  | .FLOAT16't => .Reduce_act .Prod'enum_specifier'4
  | .FLOAT't => .Reduce_act .Prod'enum_specifier'4
  | .EXTERN't => .Reduce_act .Prod'enum_specifier'4
  | .ENUM't => .Reduce_act .Prod'enum_specifier'4
  | .DOUBLE't => .Reduce_act .Prod'enum_specifier'4
  | .CONST't => .Reduce_act .Prod'enum_specifier'4
  | .COMMA't => .Reduce_act .Prod'enum_specifier'4
  | .COLON't => .Reduce_act .Prod'enum_specifier'4
  | .CHAR't => .Reduce_act .Prod'enum_specifier'4
  | .AUTO't => .Reduce_act .Prod'enum_specifier'4
  | .ATTRIBUTE't => .Reduce_act .Prod'enum_specifier'4
  | .ALIGNAS't => .Reduce_act .Prod'enum_specifier'4
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_323`. -/
def lookahead_Ninit_Nis_323 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VAR_NAME't => .Shift_act (nis 340) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_325`. -/
def lookahead_Ninit_Nis_325 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .RBRACE't => .Shift_act (nis 338) rfl
  | .COMMA't => .Shift_act (nis 337) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_327`. -/
def lookahead_Ninit_Nis_327 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VAR_NAME't => .Shift_act (nis 340) rfl
  | .RBRACE't => .Shift_act (nis 336) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_330`. -/
def lookahead_Ninit_Nis_330 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .RBRACE't => .Reduce_act .Prod'enumerator'0
  | .EQ't => .Shift_act (nis 333) rfl
  | .COMMA't => .Reduce_act .Prod'enumerator'0
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_331`. -/
def lookahead_Ninit_Nis_331 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_334`. -/
def lookahead_Ninit_Nis_334 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VAR_NAME't => .Shift_act (nis 340) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_335`. -/
def lookahead_Ninit_Nis_335 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .RBRACE't => .Shift_act (nis 328) rfl
  | .COMMA't => .Shift_act (nis 327) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_337`. -/
def lookahead_Ninit_Nis_337 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VAR_NAME't => .Shift_act (nis 340) rfl
  | .RBRACE't => .Shift_act (nis 326) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_339`. -/
def lookahead_Ninit_Nis_339 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .COMMA't => .Shift_act (nis 324) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_340`. -/
def lookahead_Ninit_Nis_340 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .OTHER_NAME't => .Shift_act (nis 323) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_341`. -/
def lookahead_Ninit_Nis_341 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .RPAREN't => .Shift_act (nis 322) rfl
  | .LBRACK't => .Shift_act (nis 321) rfl
  | .DOT't => .Shift_act (nis 318) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_343`. -/
def lookahead_Ninit_Nis_343 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_344`. -/
def lookahead_Ninit_Nis_344 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .RBRACK't => .Shift_act (nis 319) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_346`. -/
def lookahead_Ninit_Nis_346 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .OTHER_NAME't => .Shift_act (nis 317) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_348`. -/
def lookahead_Ninit_Nis_348 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .RPAREN't => .Shift_act (nis 315) rfl
  | .LBRACK't => .Shift_act (nis 321) rfl
  | .DOT't => .Shift_act (nis 318) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_352`. -/
def lookahead_Ninit_Nis_352 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .COMMA't => .Shift_act (nis 311) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_353`. -/
def lookahead_Ninit_Nis_353 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VOLATILE't => .Shift_act (nis 663) rfl
  | .VOID't => .Shift_act (nis 662) rfl
  | .UNSIGNED't => .Shift_act (nis 661) rfl
  | .UNION't => .Shift_act (nis 660) rfl
  | .UNDERSCORE_BOOL't => .Shift_act (nis 659) rfl
  | .TYPEDEF_NAME't => .Shift_act (nis 658) rfl
  | .STRUCT't => .Shift_act (nis 656) rfl
  | .SIGNED't => .Shift_act (nis 645) rfl
  | .SHORT't => .Shift_act (nis 644) rfl
  | .RESTRICT't => .Shift_act (nis 643) rfl
  | .PACKED't => .Shift_act (nis 642) rfl
  | .LONG't => .Shift_act (nis 639) rfl
  | .INT't => .Shift_act (nis 638) rfl
  | .FLOAT16't => .Shift_act (nis 627) rfl
  | .FLOAT't => .Shift_act (nis 626) rfl
  | .ENUM't => .Shift_act (nis 625) rfl
  | .DOUBLE't => .Shift_act (nis 611) rfl
  | .CONST't => .Shift_act (nis 610) rfl
  | .CHAR't => .Shift_act (nis 609) rfl
  | .ATTRIBUTE't => .Shift_act (nis 624) rfl
  | .ALIGNAS't => .Shift_act (nis 608) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_354`. -/
def lookahead_Ninit_Nis_354 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .RPAREN't => .Shift_act (nis 309) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_357`. -/
def lookahead_Ninit_Nis_357 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .COMMA't => .Shift_act (nis 306) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_358`. -/
def lookahead_Ninit_Nis_358 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VOLATILE't => .Shift_act (nis 663) rfl
  | .VOID't => .Shift_act (nis 662) rfl
  | .UNSIGNED't => .Shift_act (nis 661) rfl
  | .UNION't => .Shift_act (nis 660) rfl
  | .UNDERSCORE_BOOL't => .Shift_act (nis 659) rfl
  | .TYPEDEF_NAME't => .Shift_act (nis 658) rfl
  | .STRUCT't => .Shift_act (nis 656) rfl
  | .SIGNED't => .Shift_act (nis 645) rfl
  | .SHORT't => .Shift_act (nis 644) rfl
  | .RESTRICT't => .Shift_act (nis 643) rfl
  | .PACKED't => .Shift_act (nis 642) rfl
  | .LONG't => .Shift_act (nis 639) rfl
  | .INT't => .Shift_act (nis 638) rfl
  | .FLOAT16't => .Shift_act (nis 627) rfl
  | .FLOAT't => .Shift_act (nis 626) rfl
  | .ENUM't => .Shift_act (nis 625) rfl
  | .DOUBLE't => .Shift_act (nis 611) rfl
  | .DEFAULT't => .Shift_act (nis 305) rfl
  | .CONST't => .Shift_act (nis 610) rfl
  | .CHAR't => .Shift_act (nis 609) rfl
  | .ATTRIBUTE't => .Shift_act (nis 624) rfl
  | .ALIGNAS't => .Shift_act (nis 608) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_359`. -/
def lookahead_Ninit_Nis_359 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .COLON't => .Shift_act (nis 304) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_360`. -/
def lookahead_Ninit_Nis_360 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_362`. -/
def lookahead_Ninit_Nis_362 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .COLON't => .Shift_act (nis 301) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_363`. -/
def lookahead_Ninit_Nis_363 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_366`. -/
def lookahead_Ninit_Nis_366 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .RPAREN't => .Shift_act (nis 297) rfl
  | .COMMA't => .Shift_act (nis 296) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_368`. -/
def lookahead_Ninit_Nis_368 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VOLATILE't => .Shift_act (nis 663) rfl
  | .VOID't => .Shift_act (nis 662) rfl
  | .UNSIGNED't => .Shift_act (nis 661) rfl
  | .UNION't => .Shift_act (nis 660) rfl
  | .UNDERSCORE_BOOL't => .Shift_act (nis 659) rfl
  | .TYPEDEF_NAME't => .Shift_act (nis 658) rfl
  | .STRUCT't => .Shift_act (nis 656) rfl
  | .SIGNED't => .Shift_act (nis 645) rfl
  | .SHORT't => .Shift_act (nis 644) rfl
  | .RESTRICT't => .Shift_act (nis 643) rfl
  | .PACKED't => .Shift_act (nis 642) rfl
  | .LONG't => .Shift_act (nis 639) rfl
  | .INT't => .Shift_act (nis 638) rfl
  | .FLOAT16't => .Shift_act (nis 627) rfl
  | .FLOAT't => .Shift_act (nis 626) rfl
  | .ENUM't => .Shift_act (nis 625) rfl
  | .DOUBLE't => .Shift_act (nis 611) rfl
  | .DEFAULT't => .Shift_act (nis 305) rfl
  | .CONST't => .Shift_act (nis 610) rfl
  | .CHAR't => .Shift_act (nis 609) rfl
  | .ATTRIBUTE't => .Shift_act (nis 624) rfl
  | .ALIGNAS't => .Shift_act (nis 608) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_370`. -/
def lookahead_Ninit_Nis_370 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .RPAREN't => .Shift_act (nis 293) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_371`. -/
def lookahead_Ninit_Nis_371 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .LBRACE't => .Shift_act (nis 292) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_372`. -/
def lookahead_Ninit_Nis_372 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .LBRACK't => .Shift_act (nis 321) rfl
  | .LBRACE't => .Shift_act (nis 291) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .DOT't => .Shift_act (nis 318) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_373`. -/
def lookahead_Ninit_Nis_373 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .LBRACK't => .Shift_act (nis 321) rfl
  | .LBRACE't => .Shift_act (nis 291) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .DOT't => .Shift_act (nis 318) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_374`. -/
def lookahead_Ninit_Nis_374 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .RBRACE't => .Shift_act (nis 289) rfl
  | .COMMA't => .Shift_act (nis 288) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_376`. -/
def lookahead_Ninit_Nis_376 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .RBRACE't => .Shift_act (nis 287) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .LBRACK't => .Shift_act (nis 321) rfl
  | .LBRACE't => .Shift_act (nis 291) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .DOT't => .Shift_act (nis 318) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_378`. -/
def lookahead_Ninit_Nis_378 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .LBRACK't => .Shift_act (nis 321) rfl
  | .EQ't => .Shift_act (nis 285) rfl
  | .DOT't => .Shift_act (nis 318) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_380`. -/
def lookahead_Ninit_Nis_380 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .LBRACE't => .Shift_act (nis 291) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_384`. -/
def lookahead_Ninit_Nis_384 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .LBRACE't => .Shift_act (nis 291) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_387`. -/
def lookahead_Ninit_Nis_387 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .RBRACE't => .Shift_act (nis 276) rfl
  | .COMMA't => .Shift_act (nis 275) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_389`. -/
def lookahead_Ninit_Nis_389 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .RBRACE't => .Shift_act (nis 274) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .LBRACK't => .Shift_act (nis 321) rfl
  | .LBRACE't => .Shift_act (nis 291) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .DOT't => .Shift_act (nis 318) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_391`. -/
def lookahead_Ninit_Nis_391 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .RPAREN't => .Shift_act (nis 272) rfl
  | .COMMA't => .Shift_act (nis 537) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_394`. -/
def lookahead_Ninit_Nis_394 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .RPAREN't => .Shift_act (nis 269) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_395`. -/
def lookahead_Ninit_Nis_395 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .LBRACE't => .Shift_act (nis 292) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_397`. -/
def lookahead_Ninit_Nis_397 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .RPAREN't => .Shift_act (nis 266) rfl
  | .COMMA't => .Shift_act (nis 525) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_399`. -/
def lookahead_Ninit_Nis_399 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .RPAREN't => .Shift_act (nis 264) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_400`. -/
def lookahead_Ninit_Nis_400 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .XOR_ASSIGN't => .Reduce_act .Prod'unary_expression'5
  | .SUB_ASSIGN't => .Reduce_act .Prod'unary_expression'5
  | .STAR't => .Reduce_act .Prod'unary_expression'5
  | .SLASH't => .Reduce_act .Prod'unary_expression'5
  | .SEMICOLON't => .Reduce_act .Prod'unary_expression'5
  | .RPAREN't => .Reduce_act .Prod'unary_expression'5
  | .RIGHT_ASSIGN't => .Reduce_act .Prod'unary_expression'5
  | .RIGHT't => .Reduce_act .Prod'unary_expression'5
  | .RBRACK't => .Reduce_act .Prod'unary_expression'5
  | .RBRACE't => .Reduce_act .Prod'unary_expression'5
  | .QUESTION't => .Reduce_act .Prod'unary_expression'5
  | .PLUS't => .Reduce_act .Prod'unary_expression'5
  | .PERCENT't => .Reduce_act .Prod'unary_expression'5
  | .OR_ASSIGN't => .Reduce_act .Prod'unary_expression'5
  | .NEQ't => .Reduce_act .Prod'unary_expression'5
  | .MUL_ASSIGN't => .Reduce_act .Prod'unary_expression'5
  | .MOD_ASSIGN't => .Reduce_act .Prod'unary_expression'5
  | .MINUS't => .Reduce_act .Prod'unary_expression'5
  | .LT't => .Reduce_act .Prod'unary_expression'5
  | .LEQ't => .Reduce_act .Prod'unary_expression'5
  | .LEFT_ASSIGN't => .Reduce_act .Prod'unary_expression'5
  | .LEFT't => .Reduce_act .Prod'unary_expression'5
  | .LBRACE't => .Shift_act (nis 292) rfl
  | .HAT't => .Reduce_act .Prod'unary_expression'5
  | .GT't => .Reduce_act .Prod'unary_expression'5
  | .GEQ't => .Reduce_act .Prod'unary_expression'5
  | .EQEQ't => .Reduce_act .Prod'unary_expression'5
  | .EQ't => .Reduce_act .Prod'unary_expression'5
  | .DIV_ASSIGN't => .Reduce_act .Prod'unary_expression'5
  | .COMMA't => .Reduce_act .Prod'unary_expression'5
  | .COLON't => .Reduce_act .Prod'unary_expression'5
  | .BARBAR't => .Reduce_act .Prod'unary_expression'5
  | .BAR't => .Reduce_act .Prod'unary_expression'5
  | .AND_ASSIGN't => .Reduce_act .Prod'unary_expression'5
  | .ANDAND't => .Reduce_act .Prod'unary_expression'5
  | .AND't => .Reduce_act .Prod'unary_expression'5
  | .ADD_ASSIGN't => .Reduce_act .Prod'unary_expression'5
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_402`. -/
def lookahead_Ninit_Nis_402 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .COMMA't => .Shift_act (nis 261) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_403`. -/
def lookahead_Ninit_Nis_403 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .STRING_LITERAL't => .Shift_act (nis 260) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_404`. -/
def lookahead_Ninit_Nis_404 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .RPAREN't => .Shift_act (nis 259) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_405`. -/
def lookahead_Ninit_Nis_405 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .SEMICOLON't => .Shift_act (nis 258) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_411`. -/
def lookahead_Ninit_Nis_411 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VOLATILE't => .Shift_act (nis 663) rfl
  | .VOID't => .Shift_act (nis 662) rfl
  | .UNSIGNED't => .Shift_act (nis 661) rfl
  | .UNION't => .Shift_act (nis 660) rfl
  | .UNDERSCORE_BOOL't => .Shift_act (nis 659) rfl
  | .TYPEDEF_NAME't => .Shift_act (nis 658) rfl
  | .TYPEDEF't => .Shift_act (nis 657) rfl
  | .STRUCT't => .Shift_act (nis 656) rfl
  | .STATIC_ASSERT't => .Shift_act (nis 655) rfl
  | .STATIC't => .Shift_act (nis 488) rfl
  | .SIGNED't => .Shift_act (nis 645) rfl
  | .SHORT't => .Shift_act (nis 644) rfl
  | .SEMICOLON't => .Shift_act (nis 253) rfl
  | .RESTRICT't => .Shift_act (nis 643) rfl
  | .REGISTER't => .Shift_act (nis 486) rfl
  | .PRAGMA't => .Shift_act (nis 256) rfl
  | .PACKED't => .Shift_act (nis 642) rfl
  | .NORETURN't => .Shift_act (nis 485) rfl
  | .LONG't => .Shift_act (nis 639) rfl
  | .INT't => .Shift_act (nis 638) rfl
  | .INLINE't => .Shift_act (nis 484) rfl
  | .FLOAT16't => .Shift_act (nis 627) rfl
  | .FLOAT't => .Shift_act (nis 626) rfl
  | .EXTERN't => .Shift_act (nis 483) rfl
  | .EOF't => .Shift_act (nis 252) rfl
  | .ENUM't => .Shift_act (nis 625) rfl
  | .DOUBLE't => .Shift_act (nis 611) rfl
  | .CONST't => .Shift_act (nis 610) rfl
  | .CHAR't => .Shift_act (nis 609) rfl
  | .AUTO't => .Shift_act (nis 482) rfl
  | .ATTRIBUTE't => .Shift_act (nis 624) rfl
  | .ALIGNAS't => .Shift_act (nis 608) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_417`. -/
def lookahead_Ninit_Nis_417 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VAR_NAME't => .Shift_act (nis 502) rfl
  | .STAR't => .Shift_act (nis 501) rfl
  | .SEMICOLON't => .Shift_act (nis 247) rfl
  | .LPAREN't => .Shift_act (nis 493) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_419`. -/
def lookahead_Ninit_Nis_419 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .SEMICOLON't => .Shift_act (nis 245) rfl
  | .COMMA't => .Shift_act (nis 244) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_421`. -/
def lookahead_Ninit_Nis_421 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VAR_NAME't => .Shift_act (nis 502) rfl
  | .STAR't => .Shift_act (nis 501) rfl
  | .LPAREN't => .Shift_act (nis 493) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_423`. -/
def lookahead_Ninit_Nis_423 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .SEMICOLON't => .Reduce_act .Prod'init_declarator'0
  | .EQ't => .Shift_act (nis 241) rfl
  | .COMMA't => .Reduce_act .Prod'init_declarator'0
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_424`. -/
def lookahead_Ninit_Nis_424 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .LBRACE't => .Shift_act (nis 291) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_427`. -/
def lookahead_Ninit_Nis_427 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VOLATILE't => .Shift_act (nis 663) rfl
  | .VOID't => .Shift_act (nis 662) rfl
  | .UNSIGNED't => .Shift_act (nis 661) rfl
  | .UNION't => .Shift_act (nis 660) rfl
  | .UNDERSCORE_BOOL't => .Shift_act (nis 659) rfl
  | .TYPEDEF_NAME't => .Shift_act (nis 658) rfl
  | .TYPEDEF't => .Shift_act (nis 657) rfl
  | .STRUCT't => .Shift_act (nis 656) rfl
  | .STATIC_ASSERT't => .Shift_act (nis 655) rfl
  | .STATIC't => .Shift_act (nis 488) rfl
  | .SIGNED't => .Shift_act (nis 645) rfl
  | .SHORT't => .Shift_act (nis 644) rfl
  | .SEMICOLON't => .Reduce_act .Prod'attribute_specifier_list'0
  | .RESTRICT't => .Shift_act (nis 643) rfl
  | .REGISTER't => .Shift_act (nis 486) rfl
  | .PACKED't => .Shift_act (nis 642) rfl
  | .NORETURN't => .Shift_act (nis 485) rfl
  | .LONG't => .Shift_act (nis 639) rfl
  | .LBRACE't => .Reduce_act .Prod'attribute_specifier_list'0
  | .INT't => .Shift_act (nis 638) rfl
  | .INLINE't => .Shift_act (nis 484) rfl
  | .FLOAT16't => .Shift_act (nis 627) rfl
  | .FLOAT't => .Shift_act (nis 626) rfl
  | .EXTERN't => .Shift_act (nis 483) rfl
  | .EQ't => .Reduce_act .Prod'attribute_specifier_list'0
  | .ENUM't => .Shift_act (nis 625) rfl
  | .DOUBLE't => .Shift_act (nis 611) rfl
  | .CONST't => .Shift_act (nis 610) rfl
  | .COMMA't => .Reduce_act .Prod'attribute_specifier_list'0
  | .CHAR't => .Shift_act (nis 609) rfl
  | .AUTO't => .Shift_act (nis 482) rfl
  | .ATTRIBUTE't => .Shift_act (nis 624) rfl
  | .ALIGNAS't => .Shift_act (nis 608) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_428`. -/
def lookahead_Ninit_Nis_428 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VAR_NAME't => .Shift_act (nis 502) rfl
  | .STAR't => .Shift_act (nis 501) rfl
  | .SEMICOLON't => .Shift_act (nis 247) rfl
  | .LPAREN't => .Shift_act (nis 493) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_429`. -/
def lookahead_Ninit_Nis_429 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VOLATILE't => .Shift_act (nis 663) rfl
  | .VOID't => .Shift_act (nis 662) rfl
  | .UNSIGNED't => .Shift_act (nis 661) rfl
  | .UNION't => .Shift_act (nis 660) rfl
  | .UNDERSCORE_BOOL't => .Shift_act (nis 659) rfl
  | .TYPEDEF_NAME't => .Shift_act (nis 658) rfl
  | .TYPEDEF't => .Shift_act (nis 657) rfl
  | .STRUCT't => .Shift_act (nis 656) rfl
  | .STATIC_ASSERT't => .Shift_act (nis 655) rfl
  | .STATIC't => .Shift_act (nis 488) rfl
  | .SIGNED't => .Shift_act (nis 645) rfl
  | .SHORT't => .Shift_act (nis 644) rfl
  | .RESTRICT't => .Shift_act (nis 643) rfl
  | .REGISTER't => .Shift_act (nis 486) rfl
  | .PACKED't => .Shift_act (nis 642) rfl
  | .NORETURN't => .Shift_act (nis 485) rfl
  | .LONG't => .Shift_act (nis 639) rfl
  | .LBRACE't => .Shift_act (nis 235) rfl
  | .INT't => .Shift_act (nis 638) rfl
  | .INLINE't => .Shift_act (nis 484) rfl
  | .FLOAT16't => .Shift_act (nis 627) rfl
  | .FLOAT't => .Shift_act (nis 626) rfl
  | .EXTERN't => .Shift_act (nis 483) rfl
  | .ENUM't => .Shift_act (nis 625) rfl
  | .DOUBLE't => .Shift_act (nis 611) rfl
  | .CONST't => .Shift_act (nis 610) rfl
  | .CHAR't => .Shift_act (nis 609) rfl
  | .AUTO't => .Shift_act (nis 482) rfl
  | .ATTRIBUTE't => .Shift_act (nis 624) rfl
  | .ALIGNAS't => .Shift_act (nis 608) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_430`. -/
def lookahead_Ninit_Nis_430 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .WHILE't => .Shift_act (nis 234) rfl
  | .VOLATILE't => .Shift_act (nis 663) rfl
  | .VOID't => .Shift_act (nis 662) rfl
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .UNSIGNED't => .Shift_act (nis 661) rfl
  | .UNION't => .Shift_act (nis 660) rfl
  | .UNDERSCORE_BOOL't => .Shift_act (nis 659) rfl
  | .TYPEDEF_NAME't => .Shift_act (nis 658) rfl
  | .TYPEDEF't => .Shift_act (nis 657) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .SWITCH't => .Shift_act (nis 230) rfl
  | .STRUCT't => .Shift_act (nis 656) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STATIC_ASSERT't => .Shift_act (nis 655) rfl
  | .STATIC't => .Shift_act (nis 488) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .SIGNED't => .Shift_act (nis 645) rfl
  | .SHORT't => .Shift_act (nis 644) rfl
  | .SEMICOLON't => .Shift_act (nis 226) rfl
  | .RETURN't => .Shift_act (nis 225) rfl
  | .RESTRICT't => .Shift_act (nis 643) rfl
  | .REGISTER't => .Shift_act (nis 486) rfl
  | .RBRACE't => .Shift_act (nis 15) rfl
  | .PRAGMA't => .Shift_act (nis 14) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .PACKED't => .Shift_act (nis 642) rfl
  | .OTHER_NAME't => .Shift_act (nis 221) rfl
  | .NORETURN't => .Shift_act (nis 485) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .LONG't => .Shift_act (nis 639) rfl
  | .LBRACE't => .Shift_act (nis 235) rfl
  | .INT't => .Shift_act (nis 638) rfl
  | .INLINE't => .Shift_act (nis 484) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .IF_'t => .Shift_act (nis 219) rfl
  | .GOTO't => .Shift_act (nis 201) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .FOR't => .Shift_act (nis 192) rfl
  | .FLOAT16't => .Shift_act (nis 627) rfl
  | .FLOAT't => .Shift_act (nis 626) rfl
  | .EXTERN't => .Shift_act (nis 483) rfl
  | .ENUM't => .Shift_act (nis 625) rfl
  | .DOUBLE't => .Shift_act (nis 611) rfl
  | .DO't => .Shift_act (nis 187) rfl
  | .DEFAULT't => .Shift_act (nis 186) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONTINUE't => .Shift_act (nis 184) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .CONST't => .Shift_act (nis 610) rfl
  | .CHAR't => .Shift_act (nis 609) rfl
  | .CASE't => .Shift_act (nis 182) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BREAK't => .Shift_act (nis 179) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .AUTO't => .Shift_act (nis 482) rfl
  | .ATTRIBUTE't => .Shift_act (nis 624) rfl
  | .ASM't => .Shift_act (nis 177) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | .ALIGNAS't => .Shift_act (nis 608) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_431`. -/
def lookahead_Ninit_Nis_431 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .LPAREN't => .Shift_act (nis 233) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_432`. -/
def lookahead_Ninit_Nis_432 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_433`. -/
def lookahead_Ninit_Nis_433 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .RPAREN't => .Shift_act (nis 231) rfl
  | .COMMA't => .Shift_act (nis 537) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_434`. -/
def lookahead_Ninit_Nis_434 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .WHILE't => .Shift_act (nis 234) rfl
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .SWITCH't => .Shift_act (nis 230) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .SEMICOLON't => .Shift_act (nis 226) rfl
  | .RETURN't => .Shift_act (nis 225) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .OTHER_NAME't => .Shift_act (nis 221) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .LBRACE't => .Shift_act (nis 235) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .IF_'t => .Shift_act (nis 219) rfl
  | .GOTO't => .Shift_act (nis 201) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .FOR't => .Shift_act (nis 192) rfl
  | .DO't => .Shift_act (nis 187) rfl
  | .DEFAULT't => .Shift_act (nis 186) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONTINUE't => .Shift_act (nis 184) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .CASE't => .Shift_act (nis 182) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BREAK't => .Shift_act (nis 179) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .ASM't => .Shift_act (nis 177) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_435`. -/
def lookahead_Ninit_Nis_435 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .LPAREN't => .Shift_act (nis 229) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_436`. -/
def lookahead_Ninit_Nis_436 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_437`. -/
def lookahead_Ninit_Nis_437 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .RPAREN't => .Shift_act (nis 227) rfl
  | .COMMA't => .Shift_act (nis 537) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_438`. -/
def lookahead_Ninit_Nis_438 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .WHILE't => .Shift_act (nis 234) rfl
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .SWITCH't => .Shift_act (nis 230) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .SEMICOLON't => .Shift_act (nis 226) rfl
  | .RETURN't => .Shift_act (nis 225) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .OTHER_NAME't => .Shift_act (nis 221) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .LBRACE't => .Shift_act (nis 235) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .IF_'t => .Shift_act (nis 219) rfl
  | .GOTO't => .Shift_act (nis 201) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .FOR't => .Shift_act (nis 192) rfl
  | .DO't => .Shift_act (nis 187) rfl
  | .DEFAULT't => .Shift_act (nis 186) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONTINUE't => .Shift_act (nis 184) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .CASE't => .Shift_act (nis 182) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BREAK't => .Shift_act (nis 179) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .ASM't => .Shift_act (nis 177) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_440`. -/
def lookahead_Ninit_Nis_440 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .SEMICOLON't => .Shift_act (nis 224) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_442`. -/
def lookahead_Ninit_Nis_442 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .SEMICOLON't => .Shift_act (nis 222) rfl
  | .COMMA't => .Shift_act (nis 537) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_444`. -/
def lookahead_Ninit_Nis_444 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .COLON't => .Shift_act (nis 220) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_445`. -/
def lookahead_Ninit_Nis_445 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .WHILE't => .Shift_act (nis 234) rfl
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .SWITCH't => .Shift_act (nis 230) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .SEMICOLON't => .Shift_act (nis 226) rfl
  | .RETURN't => .Shift_act (nis 225) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .OTHER_NAME't => .Shift_act (nis 221) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .LBRACE't => .Shift_act (nis 235) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .IF_'t => .Shift_act (nis 219) rfl
  | .GOTO't => .Shift_act (nis 201) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .FOR't => .Shift_act (nis 192) rfl
  | .DO't => .Shift_act (nis 187) rfl
  | .DEFAULT't => .Shift_act (nis 186) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONTINUE't => .Shift_act (nis 184) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .CASE't => .Shift_act (nis 182) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BREAK't => .Shift_act (nis 179) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .ASM't => .Shift_act (nis 177) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_446`. -/
def lookahead_Ninit_Nis_446 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .LPAREN't => .Shift_act (nis 218) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_447`. -/
def lookahead_Ninit_Nis_447 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_448`. -/
def lookahead_Ninit_Nis_448 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .RPAREN't => .Shift_act (nis 216) rfl
  | .COMMA't => .Shift_act (nis 537) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_449`. -/
def lookahead_Ninit_Nis_449 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .WHILE't => .Shift_act (nis 215) rfl
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .SWITCH't => .Shift_act (nis 211) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .SEMICOLON't => .Shift_act (nis 226) rfl
  | .RETURN't => .Shift_act (nis 225) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .OTHER_NAME't => .Shift_act (nis 207) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .LBRACE't => .Shift_act (nis 235) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .IF_'t => .Shift_act (nis 205) rfl
  | .GOTO't => .Shift_act (nis 201) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .FOR't => .Shift_act (nis 198) rfl
  | .DO't => .Shift_act (nis 193) rfl
  | .DEFAULT't => .Shift_act (nis 82) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONTINUE't => .Shift_act (nis 184) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .CASE't => .Shift_act (nis 80) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BREAK't => .Shift_act (nis 179) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .ASM't => .Shift_act (nis 177) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_450`. -/
def lookahead_Ninit_Nis_450 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .LPAREN't => .Shift_act (nis 214) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_451`. -/
def lookahead_Ninit_Nis_451 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_452`. -/
def lookahead_Ninit_Nis_452 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .RPAREN't => .Shift_act (nis 212) rfl
  | .COMMA't => .Shift_act (nis 537) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_453`. -/
def lookahead_Ninit_Nis_453 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .WHILE't => .Shift_act (nis 215) rfl
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .SWITCH't => .Shift_act (nis 211) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .SEMICOLON't => .Shift_act (nis 226) rfl
  | .RETURN't => .Shift_act (nis 225) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .OTHER_NAME't => .Shift_act (nis 207) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .LBRACE't => .Shift_act (nis 235) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .IF_'t => .Shift_act (nis 205) rfl
  | .GOTO't => .Shift_act (nis 201) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .FOR't => .Shift_act (nis 198) rfl
  | .DO't => .Shift_act (nis 193) rfl
  | .DEFAULT't => .Shift_act (nis 82) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONTINUE't => .Shift_act (nis 184) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .CASE't => .Shift_act (nis 80) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BREAK't => .Shift_act (nis 179) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .ASM't => .Shift_act (nis 177) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_454`. -/
def lookahead_Ninit_Nis_454 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .LPAREN't => .Shift_act (nis 210) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_455`. -/
def lookahead_Ninit_Nis_455 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_456`. -/
def lookahead_Ninit_Nis_456 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .RPAREN't => .Shift_act (nis 208) rfl
  | .COMMA't => .Shift_act (nis 537) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_457`. -/
def lookahead_Ninit_Nis_457 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .WHILE't => .Shift_act (nis 215) rfl
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .SWITCH't => .Shift_act (nis 211) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .SEMICOLON't => .Shift_act (nis 226) rfl
  | .RETURN't => .Shift_act (nis 225) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .OTHER_NAME't => .Shift_act (nis 207) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .LBRACE't => .Shift_act (nis 235) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .IF_'t => .Shift_act (nis 205) rfl
  | .GOTO't => .Shift_act (nis 201) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .FOR't => .Shift_act (nis 198) rfl
  | .DO't => .Shift_act (nis 193) rfl
  | .DEFAULT't => .Shift_act (nis 82) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONTINUE't => .Shift_act (nis 184) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .CASE't => .Shift_act (nis 80) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BREAK't => .Shift_act (nis 179) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .ASM't => .Shift_act (nis 177) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_458`. -/
def lookahead_Ninit_Nis_458 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .COLON't => .Shift_act (nis 206) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_459`. -/
def lookahead_Ninit_Nis_459 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .WHILE't => .Shift_act (nis 215) rfl
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .SWITCH't => .Shift_act (nis 211) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .SEMICOLON't => .Shift_act (nis 226) rfl
  | .RETURN't => .Shift_act (nis 225) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .OTHER_NAME't => .Shift_act (nis 207) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .LBRACE't => .Shift_act (nis 235) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .IF_'t => .Shift_act (nis 205) rfl
  | .GOTO't => .Shift_act (nis 201) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .FOR't => .Shift_act (nis 198) rfl
  | .DO't => .Shift_act (nis 193) rfl
  | .DEFAULT't => .Shift_act (nis 82) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONTINUE't => .Shift_act (nis 184) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .CASE't => .Shift_act (nis 80) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BREAK't => .Shift_act (nis 179) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .ASM't => .Shift_act (nis 177) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_460`. -/
def lookahead_Ninit_Nis_460 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .LPAREN't => .Shift_act (nis 204) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_461`. -/
def lookahead_Ninit_Nis_461 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_462`. -/
def lookahead_Ninit_Nis_462 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .RPAREN't => .Shift_act (nis 202) rfl
  | .COMMA't => .Shift_act (nis 537) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_463`. -/
def lookahead_Ninit_Nis_463 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .WHILE't => .Shift_act (nis 215) rfl
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .SWITCH't => .Shift_act (nis 211) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .SEMICOLON't => .Shift_act (nis 226) rfl
  | .RETURN't => .Shift_act (nis 225) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .OTHER_NAME't => .Shift_act (nis 207) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .LBRACE't => .Shift_act (nis 235) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .IF_'t => .Shift_act (nis 205) rfl
  | .GOTO't => .Shift_act (nis 201) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .FOR't => .Shift_act (nis 198) rfl
  | .DO't => .Shift_act (nis 193) rfl
  | .DEFAULT't => .Shift_act (nis 82) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONTINUE't => .Shift_act (nis 184) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .CASE't => .Shift_act (nis 80) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BREAK't => .Shift_act (nis 179) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .ASM't => .Shift_act (nis 177) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_464`. -/
def lookahead_Ninit_Nis_464 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .OTHER_NAME't => .Shift_act (nis 200) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_465`. -/
def lookahead_Ninit_Nis_465 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .SEMICOLON't => .Shift_act (nis 199) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_467`. -/
def lookahead_Ninit_Nis_467 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .LPAREN't => .Shift_act (nis 197) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_468`. -/
def lookahead_Ninit_Nis_468 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VOLATILE't => .Shift_act (nis 663) rfl
  | .VOID't => .Shift_act (nis 662) rfl
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .UNSIGNED't => .Shift_act (nis 661) rfl
  | .UNION't => .Shift_act (nis 660) rfl
  | .UNDERSCORE_BOOL't => .Shift_act (nis 659) rfl
  | .TYPEDEF_NAME't => .Shift_act (nis 658) rfl
  | .TYPEDEF't => .Shift_act (nis 657) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .STRUCT't => .Shift_act (nis 656) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STATIC_ASSERT't => .Shift_act (nis 655) rfl
  | .STATIC't => .Shift_act (nis 488) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .SIGNED't => .Shift_act (nis 645) rfl
  | .SHORT't => .Shift_act (nis 644) rfl
  | .SEMICOLON't => .Shift_act (nis 196) rfl
  | .RESTRICT't => .Shift_act (nis 643) rfl
  | .REGISTER't => .Shift_act (nis 486) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .PACKED't => .Shift_act (nis 642) rfl
  | .NORETURN't => .Shift_act (nis 485) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .LONG't => .Shift_act (nis 639) rfl
  | .INT't => .Shift_act (nis 638) rfl
  | .INLINE't => .Shift_act (nis 484) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .FLOAT16't => .Shift_act (nis 627) rfl
  | .FLOAT't => .Shift_act (nis 626) rfl
  | .EXTERN't => .Shift_act (nis 483) rfl
  | .ENUM't => .Shift_act (nis 625) rfl
  | .DOUBLE't => .Shift_act (nis 611) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .CONST't => .Shift_act (nis 610) rfl
  | .CHAR't => .Shift_act (nis 609) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .AUTO't => .Shift_act (nis 482) rfl
  | .ATTRIBUTE't => .Shift_act (nis 624) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | .ALIGNAS't => .Shift_act (nis 608) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_469`. -/
def lookahead_Ninit_Nis_469 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .SEMICOLON't => .Shift_act (nis 195) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_470`. -/
def lookahead_Ninit_Nis_470 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .RPAREN't => .Shift_act (nis 194) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_471`. -/
def lookahead_Ninit_Nis_471 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .WHILE't => .Shift_act (nis 215) rfl
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .SWITCH't => .Shift_act (nis 211) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .SEMICOLON't => .Shift_act (nis 226) rfl
  | .RETURN't => .Shift_act (nis 225) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .OTHER_NAME't => .Shift_act (nis 207) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .LBRACE't => .Shift_act (nis 235) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .IF_'t => .Shift_act (nis 205) rfl
  | .GOTO't => .Shift_act (nis 201) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .FOR't => .Shift_act (nis 198) rfl
  | .DO't => .Shift_act (nis 193) rfl
  | .DEFAULT't => .Shift_act (nis 82) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONTINUE't => .Shift_act (nis 184) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .CASE't => .Shift_act (nis 80) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BREAK't => .Shift_act (nis 179) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .ASM't => .Shift_act (nis 177) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_472`. -/
def lookahead_Ninit_Nis_472 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .WHILE't => .Shift_act (nis 234) rfl
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .SWITCH't => .Shift_act (nis 230) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .SEMICOLON't => .Shift_act (nis 226) rfl
  | .RETURN't => .Shift_act (nis 225) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .OTHER_NAME't => .Shift_act (nis 221) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .LBRACE't => .Shift_act (nis 235) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .IF_'t => .Shift_act (nis 219) rfl
  | .GOTO't => .Shift_act (nis 201) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .FOR't => .Shift_act (nis 192) rfl
  | .DO't => .Shift_act (nis 187) rfl
  | .DEFAULT't => .Shift_act (nis 186) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONTINUE't => .Shift_act (nis 184) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .CASE't => .Shift_act (nis 182) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BREAK't => .Shift_act (nis 179) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .ASM't => .Shift_act (nis 177) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_473`. -/
def lookahead_Ninit_Nis_473 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .LPAREN't => .Shift_act (nis 191) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_474`. -/
def lookahead_Ninit_Nis_474 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VOLATILE't => .Shift_act (nis 663) rfl
  | .VOID't => .Shift_act (nis 662) rfl
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .UNSIGNED't => .Shift_act (nis 661) rfl
  | .UNION't => .Shift_act (nis 660) rfl
  | .UNDERSCORE_BOOL't => .Shift_act (nis 659) rfl
  | .TYPEDEF_NAME't => .Shift_act (nis 658) rfl
  | .TYPEDEF't => .Shift_act (nis 657) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .STRUCT't => .Shift_act (nis 656) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STATIC_ASSERT't => .Shift_act (nis 655) rfl
  | .STATIC't => .Shift_act (nis 488) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .SIGNED't => .Shift_act (nis 645) rfl
  | .SHORT't => .Shift_act (nis 644) rfl
  | .SEMICOLON't => .Shift_act (nis 190) rfl
  | .RESTRICT't => .Shift_act (nis 643) rfl
  | .REGISTER't => .Shift_act (nis 486) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .PACKED't => .Shift_act (nis 642) rfl
  | .NORETURN't => .Shift_act (nis 485) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .LONG't => .Shift_act (nis 639) rfl
  | .INT't => .Shift_act (nis 638) rfl
  | .INLINE't => .Shift_act (nis 484) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .FLOAT16't => .Shift_act (nis 627) rfl
  | .FLOAT't => .Shift_act (nis 626) rfl
  | .EXTERN't => .Shift_act (nis 483) rfl
  | .ENUM't => .Shift_act (nis 625) rfl
  | .DOUBLE't => .Shift_act (nis 611) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .CONST't => .Shift_act (nis 610) rfl
  | .CHAR't => .Shift_act (nis 609) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .AUTO't => .Shift_act (nis 482) rfl
  | .ATTRIBUTE't => .Shift_act (nis 624) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | .ALIGNAS't => .Shift_act (nis 608) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_475`. -/
def lookahead_Ninit_Nis_475 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .SEMICOLON't => .Shift_act (nis 189) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_476`. -/
def lookahead_Ninit_Nis_476 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .RPAREN't => .Shift_act (nis 188) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_477`. -/
def lookahead_Ninit_Nis_477 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .WHILE't => .Shift_act (nis 234) rfl
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .SWITCH't => .Shift_act (nis 230) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .SEMICOLON't => .Shift_act (nis 226) rfl
  | .RETURN't => .Shift_act (nis 225) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .OTHER_NAME't => .Shift_act (nis 221) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .LBRACE't => .Shift_act (nis 235) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .IF_'t => .Shift_act (nis 219) rfl
  | .GOTO't => .Shift_act (nis 201) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .FOR't => .Shift_act (nis 192) rfl
  | .DO't => .Shift_act (nis 187) rfl
  | .DEFAULT't => .Shift_act (nis 186) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONTINUE't => .Shift_act (nis 184) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .CASE't => .Shift_act (nis 182) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BREAK't => .Shift_act (nis 179) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .ASM't => .Shift_act (nis 177) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_478`. -/
def lookahead_Ninit_Nis_478 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .WHILE't => .Shift_act (nis 234) rfl
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .SWITCH't => .Shift_act (nis 230) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .SEMICOLON't => .Shift_act (nis 226) rfl
  | .RETURN't => .Shift_act (nis 225) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .OTHER_NAME't => .Shift_act (nis 221) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .LBRACE't => .Shift_act (nis 235) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .IF_'t => .Shift_act (nis 219) rfl
  | .GOTO't => .Shift_act (nis 201) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .FOR't => .Shift_act (nis 192) rfl
  | .DO't => .Shift_act (nis 187) rfl
  | .DEFAULT't => .Shift_act (nis 186) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONTINUE't => .Shift_act (nis 184) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .CASE't => .Shift_act (nis 182) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BREAK't => .Shift_act (nis 179) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .ASM't => .Shift_act (nis 177) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_479`. -/
def lookahead_Ninit_Nis_479 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .COLON't => .Shift_act (nis 185) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_480`. -/
def lookahead_Ninit_Nis_480 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .WHILE't => .Shift_act (nis 234) rfl
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .SWITCH't => .Shift_act (nis 230) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .SEMICOLON't => .Shift_act (nis 226) rfl
  | .RETURN't => .Shift_act (nis 225) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .OTHER_NAME't => .Shift_act (nis 221) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .LBRACE't => .Shift_act (nis 235) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .IF_'t => .Shift_act (nis 219) rfl
  | .GOTO't => .Shift_act (nis 201) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .FOR't => .Shift_act (nis 192) rfl
  | .DO't => .Shift_act (nis 187) rfl
  | .DEFAULT't => .Shift_act (nis 186) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONTINUE't => .Shift_act (nis 184) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .CASE't => .Shift_act (nis 182) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BREAK't => .Shift_act (nis 179) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .ASM't => .Shift_act (nis 177) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_481`. -/
def lookahead_Ninit_Nis_481 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .SEMICOLON't => .Shift_act (nis 183) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_483`. -/
def lookahead_Ninit_Nis_483 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_484`. -/
def lookahead_Ninit_Nis_484 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .COLON't => .Shift_act (nis 180) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_485`. -/
def lookahead_Ninit_Nis_485 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .WHILE't => .Shift_act (nis 234) rfl
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .SWITCH't => .Shift_act (nis 230) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .SEMICOLON't => .Shift_act (nis 226) rfl
  | .RETURN't => .Shift_act (nis 225) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .OTHER_NAME't => .Shift_act (nis 221) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .LBRACE't => .Shift_act (nis 235) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .IF_'t => .Shift_act (nis 219) rfl
  | .GOTO't => .Shift_act (nis 201) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .FOR't => .Shift_act (nis 192) rfl
  | .DO't => .Shift_act (nis 187) rfl
  | .DEFAULT't => .Shift_act (nis 186) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONTINUE't => .Shift_act (nis 184) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .CASE't => .Shift_act (nis 182) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BREAK't => .Shift_act (nis 179) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .ASM't => .Shift_act (nis 177) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_486`. -/
def lookahead_Ninit_Nis_486 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .SEMICOLON't => .Shift_act (nis 178) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_488`. -/
def lookahead_Ninit_Nis_488 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VOLATILE't => .Shift_act (nis 176) rfl
  | .LPAREN't => .Reduce_act .Prod'asm_attributes'0
  | .CONST't => .Shift_act (nis 175) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_489`. -/
def lookahead_Ninit_Nis_489 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VOLATILE't => .Shift_act (nis 176) rfl
  | .LPAREN't => .Reduce_act .Prod'asm_attributes'0
  | .CONST't => .Shift_act (nis 175) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_490`. -/
def lookahead_Ninit_Nis_490 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VOLATILE't => .Shift_act (nis 176) rfl
  | .LPAREN't => .Reduce_act .Prod'asm_attributes'0
  | .CONST't => .Shift_act (nis 175) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_493`. -/
def lookahead_Ninit_Nis_493 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .LPAREN't => .Shift_act (nis 171) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_494`. -/
def lookahead_Ninit_Nis_494 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .STRING_LITERAL't => .Shift_act (nis 170) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_495`. -/
def lookahead_Ninit_Nis_495 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .RPAREN't => .Reduce_act .Prod'asm_arguments'0
  | .COLON't => .Shift_act (nis 169) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_496`. -/
def lookahead_Ninit_Nis_496 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .STRING_LITERAL't => .Reduce_act .Prod'asm_op_name'0
  | .RPAREN't => .Reduce_act .Prod'asm_operands'0
  | .LBRACK't => .Shift_act (nis 168) rfl
  | .COLON't => .Reduce_act .Prod'asm_operands'0
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_497`. -/
def lookahead_Ninit_Nis_497 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .OTHER_NAME't => .Shift_act (nis 167) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_498`. -/
def lookahead_Ninit_Nis_498 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .RBRACK't => .Shift_act (nis 166) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_500`. -/
def lookahead_Ninit_Nis_500 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .RPAREN't => .Reduce_act .Prod'asm_operands'1
  | .COMMA't => .Shift_act (nis 164) rfl
  | .COLON't => .Reduce_act .Prod'asm_operands'1
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_501`. -/
def lookahead_Ninit_Nis_501 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .STRING_LITERAL't => .Reduce_act .Prod'asm_op_name'0
  | .LBRACK't => .Shift_act (nis 168) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_503`. -/
def lookahead_Ninit_Nis_503 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .STRING_LITERAL't => .Shift_act (nis 161) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_504`. -/
def lookahead_Ninit_Nis_504 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .LPAREN't => .Shift_act (nis 160) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_505`. -/
def lookahead_Ninit_Nis_505 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_506`. -/
def lookahead_Ninit_Nis_506 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .RPAREN't => .Shift_act (nis 158) rfl
  | .COMMA't => .Shift_act (nis 537) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_508`. -/
def lookahead_Ninit_Nis_508 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .RPAREN't => .Reduce_act .Prod'asm_arguments'1
  | .COLON't => .Shift_act (nis 156) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_509`. -/
def lookahead_Ninit_Nis_509 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .STRING_LITERAL't => .Reduce_act .Prod'asm_op_name'0
  | .RPAREN't => .Reduce_act .Prod'asm_operands'0
  | .LBRACK't => .Shift_act (nis 168) rfl
  | .COLON't => .Reduce_act .Prod'asm_operands'0
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_510`. -/
def lookahead_Ninit_Nis_510 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .RPAREN't => .Reduce_act .Prod'asm_arguments'2
  | .COLON't => .Shift_act (nis 154) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_511`. -/
def lookahead_Ninit_Nis_511 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .STRING_LITERAL't => .Shift_act (nis 153) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_512`. -/
def lookahead_Ninit_Nis_512 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .RPAREN't => .Reduce_act .Prod'asm_flags'0
  | .COMMA't => .Shift_act (nis 152) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_513`. -/
def lookahead_Ninit_Nis_513 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .STRING_LITERAL't => .Shift_act (nis 153) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_517`. -/
def lookahead_Ninit_Nis_517 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .RPAREN't => .Shift_act (nis 147) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_518`. -/
def lookahead_Ninit_Nis_518 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .SEMICOLON't => .Shift_act (nis 146) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_526`. -/
def lookahead_Ninit_Nis_526 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .SEMICOLON't => .Shift_act (nis 138) rfl
  | .COMMA't => .Shift_act (nis 537) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_531`. -/
def lookahead_Ninit_Nis_531 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .WHILE't => .Shift_act (nis 133) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_532`. -/
def lookahead_Ninit_Nis_532 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .LPAREN't => .Shift_act (nis 132) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_533`. -/
def lookahead_Ninit_Nis_533 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_534`. -/
def lookahead_Ninit_Nis_534 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .RPAREN't => .Shift_act (nis 130) rfl
  | .COMMA't => .Shift_act (nis 537) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_535`. -/
def lookahead_Ninit_Nis_535 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .SEMICOLON't => .Shift_act (nis 129) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_538`. -/
def lookahead_Ninit_Nis_538 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .RPAREN't => .Shift_act (nis 126) rfl
  | .COMMA't => .Shift_act (nis 537) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_539`. -/
def lookahead_Ninit_Nis_539 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .WHILE't => .Shift_act (nis 234) rfl
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .SWITCH't => .Shift_act (nis 230) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .SEMICOLON't => .Shift_act (nis 226) rfl
  | .RETURN't => .Shift_act (nis 225) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .OTHER_NAME't => .Shift_act (nis 221) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .LBRACE't => .Shift_act (nis 235) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .IF_'t => .Shift_act (nis 219) rfl
  | .GOTO't => .Shift_act (nis 201) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .FOR't => .Shift_act (nis 192) rfl
  | .DO't => .Shift_act (nis 187) rfl
  | .DEFAULT't => .Shift_act (nis 186) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONTINUE't => .Shift_act (nis 184) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .CASE't => .Shift_act (nis 182) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BREAK't => .Shift_act (nis 179) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .ASM't => .Shift_act (nis 177) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_541`. -/
def lookahead_Ninit_Nis_541 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .SEMICOLON't => .Shift_act (nis 123) rfl
  | .COMMA't => .Shift_act (nis 537) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_542`. -/
def lookahead_Ninit_Nis_542 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .RPAREN't => .Shift_act (nis 122) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_543`. -/
def lookahead_Ninit_Nis_543 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .WHILE't => .Shift_act (nis 234) rfl
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .SWITCH't => .Shift_act (nis 230) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .SEMICOLON't => .Shift_act (nis 226) rfl
  | .RETURN't => .Shift_act (nis 225) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .OTHER_NAME't => .Shift_act (nis 221) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .LBRACE't => .Shift_act (nis 235) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .IF_'t => .Shift_act (nis 219) rfl
  | .GOTO't => .Shift_act (nis 201) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .FOR't => .Shift_act (nis 192) rfl
  | .DO't => .Shift_act (nis 187) rfl
  | .DEFAULT't => .Shift_act (nis 186) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONTINUE't => .Shift_act (nis 184) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .CASE't => .Shift_act (nis 182) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BREAK't => .Shift_act (nis 179) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .ASM't => .Shift_act (nis 177) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_545`. -/
def lookahead_Ninit_Nis_545 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .RPAREN't => .Shift_act (nis 119) rfl
  | .COMMA't => .Shift_act (nis 537) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_546`. -/
def lookahead_Ninit_Nis_546 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .WHILE't => .Shift_act (nis 234) rfl
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .SWITCH't => .Shift_act (nis 230) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .SEMICOLON't => .Shift_act (nis 226) rfl
  | .RETURN't => .Shift_act (nis 225) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .OTHER_NAME't => .Shift_act (nis 221) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .LBRACE't => .Shift_act (nis 235) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .IF_'t => .Shift_act (nis 219) rfl
  | .GOTO't => .Shift_act (nis 201) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .FOR't => .Shift_act (nis 192) rfl
  | .DO't => .Shift_act (nis 187) rfl
  | .DEFAULT't => .Shift_act (nis 186) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONTINUE't => .Shift_act (nis 184) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .CASE't => .Shift_act (nis 182) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BREAK't => .Shift_act (nis 179) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .ASM't => .Shift_act (nis 177) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_548`. -/
def lookahead_Ninit_Nis_548 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .SEMICOLON't => .Shift_act (nis 116) rfl
  | .COMMA't => .Shift_act (nis 537) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_549`. -/
def lookahead_Ninit_Nis_549 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .SEMICOLON't => .Shift_act (nis 115) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_550`. -/
def lookahead_Ninit_Nis_550 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .RPAREN't => .Shift_act (nis 114) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_551`. -/
def lookahead_Ninit_Nis_551 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .WHILE't => .Shift_act (nis 234) rfl
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .SWITCH't => .Shift_act (nis 230) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .SEMICOLON't => .Shift_act (nis 226) rfl
  | .RETURN't => .Shift_act (nis 225) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .OTHER_NAME't => .Shift_act (nis 221) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .LBRACE't => .Shift_act (nis 235) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .IF_'t => .Shift_act (nis 219) rfl
  | .GOTO't => .Shift_act (nis 201) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .FOR't => .Shift_act (nis 192) rfl
  | .DO't => .Shift_act (nis 187) rfl
  | .DEFAULT't => .Shift_act (nis 186) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONTINUE't => .Shift_act (nis 184) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .CASE't => .Shift_act (nis 182) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BREAK't => .Shift_act (nis 179) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .ASM't => .Shift_act (nis 177) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_553`. -/
def lookahead_Ninit_Nis_553 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .RPAREN't => .Shift_act (nis 111) rfl
  | .COMMA't => .Shift_act (nis 537) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_554`. -/
def lookahead_Ninit_Nis_554 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .WHILE't => .Shift_act (nis 234) rfl
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .SWITCH't => .Shift_act (nis 230) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .SEMICOLON't => .Shift_act (nis 226) rfl
  | .RETURN't => .Shift_act (nis 225) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .OTHER_NAME't => .Shift_act (nis 221) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .LBRACE't => .Shift_act (nis 235) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .IF_'t => .Shift_act (nis 219) rfl
  | .GOTO't => .Shift_act (nis 201) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .FOR't => .Shift_act (nis 192) rfl
  | .DO't => .Shift_act (nis 187) rfl
  | .DEFAULT't => .Shift_act (nis 186) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONTINUE't => .Shift_act (nis 184) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .CASE't => .Shift_act (nis 182) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BREAK't => .Shift_act (nis 179) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .ASM't => .Shift_act (nis 177) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_556`. -/
def lookahead_Ninit_Nis_556 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .SEMICOLON't => .Shift_act (nis 108) rfl
  | .COMMA't => .Shift_act (nis 537) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_557`. -/
def lookahead_Ninit_Nis_557 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .RPAREN't => .Shift_act (nis 107) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_558`. -/
def lookahead_Ninit_Nis_558 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .WHILE't => .Shift_act (nis 234) rfl
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .SWITCH't => .Shift_act (nis 230) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .SEMICOLON't => .Shift_act (nis 226) rfl
  | .RETURN't => .Shift_act (nis 225) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .OTHER_NAME't => .Shift_act (nis 221) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .LBRACE't => .Shift_act (nis 235) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .IF_'t => .Shift_act (nis 219) rfl
  | .GOTO't => .Shift_act (nis 201) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .FOR't => .Shift_act (nis 192) rfl
  | .DO't => .Shift_act (nis 187) rfl
  | .DEFAULT't => .Shift_act (nis 186) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONTINUE't => .Shift_act (nis 184) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .CASE't => .Shift_act (nis 182) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BREAK't => .Shift_act (nis 179) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .ASM't => .Shift_act (nis 177) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_560`. -/
def lookahead_Ninit_Nis_560 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .RPAREN't => .Shift_act (nis 104) rfl
  | .COMMA't => .Shift_act (nis 537) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_561`. -/
def lookahead_Ninit_Nis_561 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .WHILE't => .Shift_act (nis 234) rfl
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .SWITCH't => .Shift_act (nis 230) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .SEMICOLON't => .Shift_act (nis 226) rfl
  | .RETURN't => .Shift_act (nis 225) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .OTHER_NAME't => .Shift_act (nis 221) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .LBRACE't => .Shift_act (nis 235) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .IF_'t => .Shift_act (nis 219) rfl
  | .GOTO't => .Shift_act (nis 201) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .FOR't => .Shift_act (nis 192) rfl
  | .DO't => .Shift_act (nis 187) rfl
  | .DEFAULT't => .Shift_act (nis 186) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONTINUE't => .Shift_act (nis 184) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .CASE't => .Shift_act (nis 182) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BREAK't => .Shift_act (nis 179) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .ASM't => .Shift_act (nis 177) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_563`. -/
def lookahead_Ninit_Nis_563 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .SEMICOLON't => .Shift_act (nis 101) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_564`. -/
def lookahead_Ninit_Nis_564 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .RPAREN't => .Shift_act (nis 100) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_565`. -/
def lookahead_Ninit_Nis_565 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .WHILE't => .Shift_act (nis 234) rfl
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .SWITCH't => .Shift_act (nis 230) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .SEMICOLON't => .Shift_act (nis 226) rfl
  | .RETURN't => .Shift_act (nis 225) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .OTHER_NAME't => .Shift_act (nis 221) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .LBRACE't => .Shift_act (nis 235) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .IF_'t => .Shift_act (nis 219) rfl
  | .GOTO't => .Shift_act (nis 201) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .FOR't => .Shift_act (nis 192) rfl
  | .DO't => .Shift_act (nis 187) rfl
  | .DEFAULT't => .Shift_act (nis 186) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONTINUE't => .Shift_act (nis 184) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .CASE't => .Shift_act (nis 182) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BREAK't => .Shift_act (nis 179) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .ASM't => .Shift_act (nis 177) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_567`. -/
def lookahead_Ninit_Nis_567 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .RPAREN't => .Shift_act (nis 97) rfl
  | .COMMA't => .Shift_act (nis 537) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_568`. -/
def lookahead_Ninit_Nis_568 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .WHILE't => .Shift_act (nis 234) rfl
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .SWITCH't => .Shift_act (nis 230) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .SEMICOLON't => .Shift_act (nis 226) rfl
  | .RETURN't => .Shift_act (nis 225) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .OTHER_NAME't => .Shift_act (nis 221) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .LBRACE't => .Shift_act (nis 235) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .IF_'t => .Shift_act (nis 219) rfl
  | .GOTO't => .Shift_act (nis 201) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .FOR't => .Shift_act (nis 192) rfl
  | .DO't => .Shift_act (nis 187) rfl
  | .DEFAULT't => .Shift_act (nis 186) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONTINUE't => .Shift_act (nis 184) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .CASE't => .Shift_act (nis 182) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BREAK't => .Shift_act (nis 179) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .ASM't => .Shift_act (nis 177) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_570`. -/
def lookahead_Ninit_Nis_570 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .SEMICOLON't => .Shift_act (nis 94) rfl
  | .COMMA't => .Shift_act (nis 537) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_571`. -/
def lookahead_Ninit_Nis_571 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .RPAREN't => .Shift_act (nis 93) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_572`. -/
def lookahead_Ninit_Nis_572 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .WHILE't => .Shift_act (nis 234) rfl
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .SWITCH't => .Shift_act (nis 230) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .SEMICOLON't => .Shift_act (nis 226) rfl
  | .RETURN't => .Shift_act (nis 225) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .OTHER_NAME't => .Shift_act (nis 221) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .LBRACE't => .Shift_act (nis 235) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .IF_'t => .Shift_act (nis 219) rfl
  | .GOTO't => .Shift_act (nis 201) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .FOR't => .Shift_act (nis 192) rfl
  | .DO't => .Shift_act (nis 187) rfl
  | .DEFAULT't => .Shift_act (nis 186) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONTINUE't => .Shift_act (nis 184) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .CASE't => .Shift_act (nis 182) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BREAK't => .Shift_act (nis 179) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .ASM't => .Shift_act (nis 177) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_574`. -/
def lookahead_Ninit_Nis_574 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .RPAREN't => .Shift_act (nis 90) rfl
  | .COMMA't => .Shift_act (nis 537) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_575`. -/
def lookahead_Ninit_Nis_575 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .WHILE't => .Shift_act (nis 234) rfl
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .SWITCH't => .Shift_act (nis 230) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .SEMICOLON't => .Shift_act (nis 226) rfl
  | .RETURN't => .Shift_act (nis 225) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .OTHER_NAME't => .Shift_act (nis 221) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .LBRACE't => .Shift_act (nis 235) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .IF_'t => .Shift_act (nis 219) rfl
  | .GOTO't => .Shift_act (nis 201) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .FOR't => .Shift_act (nis 192) rfl
  | .DO't => .Shift_act (nis 187) rfl
  | .DEFAULT't => .Shift_act (nis 186) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONTINUE't => .Shift_act (nis 184) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .CASE't => .Shift_act (nis 182) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BREAK't => .Shift_act (nis 179) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .ASM't => .Shift_act (nis 177) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_577`. -/
def lookahead_Ninit_Nis_577 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .WHILE't => .Shift_act (nis 87) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_578`. -/
def lookahead_Ninit_Nis_578 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .LPAREN't => .Shift_act (nis 86) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_579`. -/
def lookahead_Ninit_Nis_579 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_580`. -/
def lookahead_Ninit_Nis_580 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .RPAREN't => .Shift_act (nis 84) rfl
  | .COMMA't => .Shift_act (nis 537) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_581`. -/
def lookahead_Ninit_Nis_581 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .SEMICOLON't => .Shift_act (nis 83) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_582`. -/
def lookahead_Ninit_Nis_582 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .WHILE't => .Reduce_act .Prod'iteration_statement_statement_dangerous_'1
  | .VOLATILE't => .Reduce_act .Prod'iteration_statement_statement_dangerous_'1
  | .VOID't => .Reduce_act .Prod'iteration_statement_statement_dangerous_'1
  | .VAR_NAME't => .Reduce_act .Prod'iteration_statement_statement_dangerous_'1
  | .UNSIGNED't => .Reduce_act .Prod'iteration_statement_statement_dangerous_'1
  | .UNION't => .Reduce_act .Prod'iteration_statement_statement_dangerous_'1
  | .UNDERSCORE_BOOL't => .Reduce_act .Prod'iteration_statement_statement_dangerous_'1
  | .TYPEDEF_NAME't => .Reduce_act .Prod'iteration_statement_statement_dangerous_'1
  | .TYPEDEF't => .Reduce_act .Prod'iteration_statement_statement_dangerous_'1
  | .TILDE't => .Reduce_act .Prod'iteration_statement_statement_dangerous_'1
  | .SWITCH't => .Reduce_act .Prod'iteration_statement_statement_dangerous_'1
  | .STRUCT't => .Reduce_act .Prod'iteration_statement_statement_dangerous_'1
  | .STRING_LITERAL't => .Reduce_act .Prod'iteration_statement_statement_dangerous_'1
  | .STATIC_ASSERT't => .Reduce_act .Prod'iteration_statement_statement_dangerous_'1
  | .STATIC't => .Reduce_act .Prod'iteration_statement_statement_dangerous_'1
  | .STAR't => .Reduce_act .Prod'iteration_statement_statement_dangerous_'1
  | .SIZEOF't => .Reduce_act .Prod'iteration_statement_statement_dangerous_'1
  | .SIGNED't => .Reduce_act .Prod'iteration_statement_statement_dangerous_'1
  | .SHORT't => .Reduce_act .Prod'iteration_statement_statement_dangerous_'1
  | .SEMICOLON't => .Reduce_act .Prod'iteration_statement_statement_dangerous_'1
  | .RETURN't => .Reduce_act .Prod'iteration_statement_statement_dangerous_'1
  | .RESTRICT't => .Reduce_act .Prod'iteration_statement_statement_dangerous_'1
  | .REGISTER't => .Reduce_act .Prod'iteration_statement_statement_dangerous_'1
  | .RBRACE't => .Reduce_act .Prod'iteration_statement_statement_dangerous_'1
  | .PRAGMA't => .Reduce_act .Prod'iteration_statement_statement_dangerous_'1
  | .PLUS't => .Reduce_act .Prod'iteration_statement_statement_dangerous_'1
  | .PACKED't => .Reduce_act .Prod'iteration_statement_statement_dangerous_'1
  | .OTHER_NAME't => .Reduce_act .Prod'iteration_statement_statement_dangerous_'1
  | .NORETURN't => .Reduce_act .Prod'iteration_statement_statement_dangerous_'1
  | .MINUS't => .Reduce_act .Prod'iteration_statement_statement_dangerous_'1
  | .LPAREN't => .Reduce_act .Prod'iteration_statement_statement_dangerous_'1
  | .LONG't => .Reduce_act .Prod'iteration_statement_statement_dangerous_'1
  | .LBRACE't => .Reduce_act .Prod'iteration_statement_statement_dangerous_'1
  | .INT't => .Reduce_act .Prod'iteration_statement_statement_dangerous_'1
  | .INLINE't => .Reduce_act .Prod'iteration_statement_statement_dangerous_'1
  | .INC't => .Reduce_act .Prod'iteration_statement_statement_dangerous_'1
  | .IF_'t => .Reduce_act .Prod'iteration_statement_statement_dangerous_'1
  | .GOTO't => .Reduce_act .Prod'iteration_statement_statement_dangerous_'1
  | .GENERIC't => .Reduce_act .Prod'iteration_statement_statement_dangerous_'1
  | .FOR't => .Reduce_act .Prod'iteration_statement_statement_dangerous_'1
  | .FLOAT16't => .Reduce_act .Prod'iteration_statement_statement_dangerous_'1
  | .FLOAT't => .Reduce_act .Prod'iteration_statement_statement_dangerous_'1
  | .EXTERN't => .Reduce_act .Prod'iteration_statement_statement_dangerous_'1
  | .ENUM't => .Reduce_act .Prod'iteration_statement_statement_dangerous_'1
  | .ELSE't => .Reduce_act .Prod'iteration_statement_statement_safe_'1
  | .DOUBLE't => .Reduce_act .Prod'iteration_statement_statement_dangerous_'1
  | .DO't => .Reduce_act .Prod'iteration_statement_statement_dangerous_'1
  | .DEFAULT't => .Reduce_act .Prod'iteration_statement_statement_dangerous_'1
  | .DEC't => .Reduce_act .Prod'iteration_statement_statement_dangerous_'1
  | .CONTINUE't => .Reduce_act .Prod'iteration_statement_statement_dangerous_'1
  | .CONSTANT't => .Reduce_act .Prod'iteration_statement_statement_dangerous_'1
  | .CONST't => .Reduce_act .Prod'iteration_statement_statement_dangerous_'1
  | .CHAR't => .Reduce_act .Prod'iteration_statement_statement_dangerous_'1
  | .CASE't => .Reduce_act .Prod'iteration_statement_statement_dangerous_'1
  | .BUILTIN_VA_ARG't => .Reduce_act .Prod'iteration_statement_statement_dangerous_'1
  | .BUILTIN_OFFSETOF't => .Reduce_act .Prod'iteration_statement_statement_dangerous_'1
  | .BREAK't => .Reduce_act .Prod'iteration_statement_statement_dangerous_'1
  | .BANG't => .Reduce_act .Prod'iteration_statement_statement_dangerous_'1
  | .AUTO't => .Reduce_act .Prod'iteration_statement_statement_dangerous_'1
  | .ATTRIBUTE't => .Reduce_act .Prod'iteration_statement_statement_dangerous_'1
  | .ASM't => .Reduce_act .Prod'iteration_statement_statement_dangerous_'1
  | .AND't => .Reduce_act .Prod'iteration_statement_statement_dangerous_'1
  | .ALIGNOF't => .Reduce_act .Prod'iteration_statement_statement_dangerous_'1
  | .ALIGNAS't => .Reduce_act .Prod'iteration_statement_statement_dangerous_'1
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_583`. -/
def lookahead_Ninit_Nis_583 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .COLON't => .Shift_act (nis 81) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_584`. -/
def lookahead_Ninit_Nis_584 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .WHILE't => .Shift_act (nis 215) rfl
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .SWITCH't => .Shift_act (nis 211) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .SEMICOLON't => .Shift_act (nis 226) rfl
  | .RETURN't => .Shift_act (nis 225) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .OTHER_NAME't => .Shift_act (nis 207) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .LBRACE't => .Shift_act (nis 235) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .IF_'t => .Shift_act (nis 205) rfl
  | .GOTO't => .Shift_act (nis 201) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .FOR't => .Shift_act (nis 198) rfl
  | .DO't => .Shift_act (nis 193) rfl
  | .DEFAULT't => .Shift_act (nis 82) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONTINUE't => .Shift_act (nis 184) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .CASE't => .Shift_act (nis 80) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BREAK't => .Shift_act (nis 179) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .ASM't => .Shift_act (nis 177) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_585`. -/
def lookahead_Ninit_Nis_585 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_586`. -/
def lookahead_Ninit_Nis_586 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .COLON't => .Shift_act (nis 78) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_587`. -/
def lookahead_Ninit_Nis_587 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .WHILE't => .Shift_act (nis 215) rfl
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .SWITCH't => .Shift_act (nis 211) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .SEMICOLON't => .Shift_act (nis 226) rfl
  | .RETURN't => .Shift_act (nis 225) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .OTHER_NAME't => .Shift_act (nis 207) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .LBRACE't => .Shift_act (nis 235) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .IF_'t => .Shift_act (nis 205) rfl
  | .GOTO't => .Shift_act (nis 201) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .FOR't => .Shift_act (nis 198) rfl
  | .DO't => .Shift_act (nis 193) rfl
  | .DEFAULT't => .Shift_act (nis 82) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONTINUE't => .Shift_act (nis 184) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .CASE't => .Shift_act (nis 80) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BREAK't => .Shift_act (nis 179) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .ASM't => .Shift_act (nis 177) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_591`. -/
def lookahead_Ninit_Nis_591 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .WHILE't => .Reduce_act .Prod'statement_dangerous'5
  | .VOLATILE't => .Reduce_act .Prod'statement_dangerous'5
  | .VOID't => .Reduce_act .Prod'statement_dangerous'5
  | .VAR_NAME't => .Reduce_act .Prod'statement_dangerous'5
  | .UNSIGNED't => .Reduce_act .Prod'statement_dangerous'5
  | .UNION't => .Reduce_act .Prod'statement_dangerous'5
  | .UNDERSCORE_BOOL't => .Reduce_act .Prod'statement_dangerous'5
  | .TYPEDEF_NAME't => .Reduce_act .Prod'statement_dangerous'5
  | .TYPEDEF't => .Reduce_act .Prod'statement_dangerous'5
  | .TILDE't => .Reduce_act .Prod'statement_dangerous'5
  | .SWITCH't => .Reduce_act .Prod'statement_dangerous'5
  | .STRUCT't => .Reduce_act .Prod'statement_dangerous'5
  | .STRING_LITERAL't => .Reduce_act .Prod'statement_dangerous'5
  | .STATIC_ASSERT't => .Reduce_act .Prod'statement_dangerous'5
  | .STATIC't => .Reduce_act .Prod'statement_dangerous'5
  | .STAR't => .Reduce_act .Prod'statement_dangerous'5
  | .SIZEOF't => .Reduce_act .Prod'statement_dangerous'5
  | .SIGNED't => .Reduce_act .Prod'statement_dangerous'5
  | .SHORT't => .Reduce_act .Prod'statement_dangerous'5
  | .SEMICOLON't => .Reduce_act .Prod'statement_dangerous'5
  | .RETURN't => .Reduce_act .Prod'statement_dangerous'5
  | .RESTRICT't => .Reduce_act .Prod'statement_dangerous'5
  | .REGISTER't => .Reduce_act .Prod'statement_dangerous'5
  | .RBRACE't => .Reduce_act .Prod'statement_dangerous'5
  | .PRAGMA't => .Reduce_act .Prod'statement_dangerous'5
  | .PLUS't => .Reduce_act .Prod'statement_dangerous'5
  | .PACKED't => .Reduce_act .Prod'statement_dangerous'5
  | .OTHER_NAME't => .Reduce_act .Prod'statement_dangerous'5
  | .NORETURN't => .Reduce_act .Prod'statement_dangerous'5
  | .MINUS't => .Reduce_act .Prod'statement_dangerous'5
  | .LPAREN't => .Reduce_act .Prod'statement_dangerous'5
  | .LONG't => .Reduce_act .Prod'statement_dangerous'5
  | .LBRACE't => .Reduce_act .Prod'statement_dangerous'5
  | .INT't => .Reduce_act .Prod'statement_dangerous'5
  | .INLINE't => .Reduce_act .Prod'statement_dangerous'5
  | .INC't => .Reduce_act .Prod'statement_dangerous'5
  | .IF_'t => .Reduce_act .Prod'statement_dangerous'5
  | .GOTO't => .Reduce_act .Prod'statement_dangerous'5
  | .GENERIC't => .Reduce_act .Prod'statement_dangerous'5
  | .FOR't => .Reduce_act .Prod'statement_dangerous'5
  | .FLOAT16't => .Reduce_act .Prod'statement_dangerous'5
  | .FLOAT't => .Reduce_act .Prod'statement_dangerous'5
  | .EXTERN't => .Reduce_act .Prod'statement_dangerous'5
  | .ENUM't => .Reduce_act .Prod'statement_dangerous'5
  | .ELSE't => .Reduce_act .Prod'statement_safe'5
  | .DOUBLE't => .Reduce_act .Prod'statement_dangerous'5
  | .DO't => .Reduce_act .Prod'statement_dangerous'5
  | .DEFAULT't => .Reduce_act .Prod'statement_dangerous'5
  | .DEC't => .Reduce_act .Prod'statement_dangerous'5
  | .CONTINUE't => .Reduce_act .Prod'statement_dangerous'5
  | .CONSTANT't => .Reduce_act .Prod'statement_dangerous'5
  | .CONST't => .Reduce_act .Prod'statement_dangerous'5
  | .CHAR't => .Reduce_act .Prod'statement_dangerous'5
  | .CASE't => .Reduce_act .Prod'statement_dangerous'5
  | .BUILTIN_VA_ARG't => .Reduce_act .Prod'statement_dangerous'5
  | .BUILTIN_OFFSETOF't => .Reduce_act .Prod'statement_dangerous'5
  | .BREAK't => .Reduce_act .Prod'statement_dangerous'5
  | .BANG't => .Reduce_act .Prod'statement_dangerous'5
  | .AUTO't => .Reduce_act .Prod'statement_dangerous'5
  | .ATTRIBUTE't => .Reduce_act .Prod'statement_dangerous'5
  | .ASM't => .Reduce_act .Prod'statement_dangerous'5
  | .AND't => .Reduce_act .Prod'statement_dangerous'5
  | .ALIGNOF't => .Reduce_act .Prod'statement_dangerous'5
  | .ALIGNAS't => .Reduce_act .Prod'statement_dangerous'5
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_593`. -/
def lookahead_Ninit_Nis_593 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .WHILE't => .Reduce_act .Prod'statement_dangerous'2
  | .VOLATILE't => .Reduce_act .Prod'statement_dangerous'2
  | .VOID't => .Reduce_act .Prod'statement_dangerous'2
  | .VAR_NAME't => .Reduce_act .Prod'statement_dangerous'2
  | .UNSIGNED't => .Reduce_act .Prod'statement_dangerous'2
  | .UNION't => .Reduce_act .Prod'statement_dangerous'2
  | .UNDERSCORE_BOOL't => .Reduce_act .Prod'statement_dangerous'2
  | .TYPEDEF_NAME't => .Reduce_act .Prod'statement_dangerous'2
  | .TYPEDEF't => .Reduce_act .Prod'statement_dangerous'2
  | .TILDE't => .Reduce_act .Prod'statement_dangerous'2
  | .SWITCH't => .Reduce_act .Prod'statement_dangerous'2
  | .STRUCT't => .Reduce_act .Prod'statement_dangerous'2
  | .STRING_LITERAL't => .Reduce_act .Prod'statement_dangerous'2
  | .STATIC_ASSERT't => .Reduce_act .Prod'statement_dangerous'2
  | .STATIC't => .Reduce_act .Prod'statement_dangerous'2
  | .STAR't => .Reduce_act .Prod'statement_dangerous'2
  | .SIZEOF't => .Reduce_act .Prod'statement_dangerous'2
  | .SIGNED't => .Reduce_act .Prod'statement_dangerous'2
  | .SHORT't => .Reduce_act .Prod'statement_dangerous'2
  | .SEMICOLON't => .Reduce_act .Prod'statement_dangerous'2
  | .RETURN't => .Reduce_act .Prod'statement_dangerous'2
  | .RESTRICT't => .Reduce_act .Prod'statement_dangerous'2
  | .REGISTER't => .Reduce_act .Prod'statement_dangerous'2
  | .RBRACE't => .Reduce_act .Prod'statement_dangerous'2
  | .PRAGMA't => .Reduce_act .Prod'statement_dangerous'2
  | .PLUS't => .Reduce_act .Prod'statement_dangerous'2
  | .PACKED't => .Reduce_act .Prod'statement_dangerous'2
  | .OTHER_NAME't => .Reduce_act .Prod'statement_dangerous'2
  | .NORETURN't => .Reduce_act .Prod'statement_dangerous'2
  | .MINUS't => .Reduce_act .Prod'statement_dangerous'2
  | .LPAREN't => .Reduce_act .Prod'statement_dangerous'2
  | .LONG't => .Reduce_act .Prod'statement_dangerous'2
  | .LBRACE't => .Reduce_act .Prod'statement_dangerous'2
  | .INT't => .Reduce_act .Prod'statement_dangerous'2
  | .INLINE't => .Reduce_act .Prod'statement_dangerous'2
  | .INC't => .Reduce_act .Prod'statement_dangerous'2
  | .IF_'t => .Reduce_act .Prod'statement_dangerous'2
  | .GOTO't => .Reduce_act .Prod'statement_dangerous'2
  | .GENERIC't => .Reduce_act .Prod'statement_dangerous'2
  | .FOR't => .Reduce_act .Prod'statement_dangerous'2
  | .FLOAT16't => .Reduce_act .Prod'statement_dangerous'2
  | .FLOAT't => .Reduce_act .Prod'statement_dangerous'2
  | .EXTERN't => .Reduce_act .Prod'statement_dangerous'2
  | .ENUM't => .Reduce_act .Prod'statement_dangerous'2
  | .ELSE't => .Reduce_act .Prod'statement_safe'2
  | .DOUBLE't => .Reduce_act .Prod'statement_dangerous'2
  | .DO't => .Reduce_act .Prod'statement_dangerous'2
  | .DEFAULT't => .Reduce_act .Prod'statement_dangerous'2
  | .DEC't => .Reduce_act .Prod'statement_dangerous'2
  | .CONTINUE't => .Reduce_act .Prod'statement_dangerous'2
  | .CONSTANT't => .Reduce_act .Prod'statement_dangerous'2
  | .CONST't => .Reduce_act .Prod'statement_dangerous'2
  | .CHAR't => .Reduce_act .Prod'statement_dangerous'2
  | .CASE't => .Reduce_act .Prod'statement_dangerous'2
  | .BUILTIN_VA_ARG't => .Reduce_act .Prod'statement_dangerous'2
  | .BUILTIN_OFFSETOF't => .Reduce_act .Prod'statement_dangerous'2
  | .BREAK't => .Reduce_act .Prod'statement_dangerous'2
  | .BANG't => .Reduce_act .Prod'statement_dangerous'2
  | .AUTO't => .Reduce_act .Prod'statement_dangerous'2
  | .ATTRIBUTE't => .Reduce_act .Prod'statement_dangerous'2
  | .ASM't => .Reduce_act .Prod'statement_dangerous'2
  | .AND't => .Reduce_act .Prod'statement_dangerous'2
  | .ALIGNOF't => .Reduce_act .Prod'statement_dangerous'2
  | .ALIGNAS't => .Reduce_act .Prod'statement_dangerous'2
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_594`. -/
def lookahead_Ninit_Nis_594 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .WHILE't => .Reduce_act .Prod'statement_dangerous'1
  | .VOLATILE't => .Reduce_act .Prod'statement_dangerous'1
  | .VOID't => .Reduce_act .Prod'statement_dangerous'1
  | .VAR_NAME't => .Reduce_act .Prod'statement_dangerous'1
  | .UNSIGNED't => .Reduce_act .Prod'statement_dangerous'1
  | .UNION't => .Reduce_act .Prod'statement_dangerous'1
  | .UNDERSCORE_BOOL't => .Reduce_act .Prod'statement_dangerous'1
  | .TYPEDEF_NAME't => .Reduce_act .Prod'statement_dangerous'1
  | .TYPEDEF't => .Reduce_act .Prod'statement_dangerous'1
  | .TILDE't => .Reduce_act .Prod'statement_dangerous'1
  | .SWITCH't => .Reduce_act .Prod'statement_dangerous'1
  | .STRUCT't => .Reduce_act .Prod'statement_dangerous'1
  | .STRING_LITERAL't => .Reduce_act .Prod'statement_dangerous'1
  | .STATIC_ASSERT't => .Reduce_act .Prod'statement_dangerous'1
  | .STATIC't => .Reduce_act .Prod'statement_dangerous'1
  | .STAR't => .Reduce_act .Prod'statement_dangerous'1
  | .SIZEOF't => .Reduce_act .Prod'statement_dangerous'1
  | .SIGNED't => .Reduce_act .Prod'statement_dangerous'1
  | .SHORT't => .Reduce_act .Prod'statement_dangerous'1
  | .SEMICOLON't => .Reduce_act .Prod'statement_dangerous'1
  | .RETURN't => .Reduce_act .Prod'statement_dangerous'1
  | .RESTRICT't => .Reduce_act .Prod'statement_dangerous'1
  | .REGISTER't => .Reduce_act .Prod'statement_dangerous'1
  | .RBRACE't => .Reduce_act .Prod'statement_dangerous'1
  | .PRAGMA't => .Reduce_act .Prod'statement_dangerous'1
  | .PLUS't => .Reduce_act .Prod'statement_dangerous'1
  | .PACKED't => .Reduce_act .Prod'statement_dangerous'1
  | .OTHER_NAME't => .Reduce_act .Prod'statement_dangerous'1
  | .NORETURN't => .Reduce_act .Prod'statement_dangerous'1
  | .MINUS't => .Reduce_act .Prod'statement_dangerous'1
  | .LPAREN't => .Reduce_act .Prod'statement_dangerous'1
  | .LONG't => .Reduce_act .Prod'statement_dangerous'1
  | .LBRACE't => .Reduce_act .Prod'statement_dangerous'1
  | .INT't => .Reduce_act .Prod'statement_dangerous'1
  | .INLINE't => .Reduce_act .Prod'statement_dangerous'1
  | .INC't => .Reduce_act .Prod'statement_dangerous'1
  | .IF_'t => .Reduce_act .Prod'statement_dangerous'1
  | .GOTO't => .Reduce_act .Prod'statement_dangerous'1
  | .GENERIC't => .Reduce_act .Prod'statement_dangerous'1
  | .FOR't => .Reduce_act .Prod'statement_dangerous'1
  | .FLOAT16't => .Reduce_act .Prod'statement_dangerous'1
  | .FLOAT't => .Reduce_act .Prod'statement_dangerous'1
  | .EXTERN't => .Reduce_act .Prod'statement_dangerous'1
  | .ENUM't => .Reduce_act .Prod'statement_dangerous'1
  | .ELSE't => .Reduce_act .Prod'statement_safe'1
  | .DOUBLE't => .Reduce_act .Prod'statement_dangerous'1
  | .DO't => .Reduce_act .Prod'statement_dangerous'1
  | .DEFAULT't => .Reduce_act .Prod'statement_dangerous'1
  | .DEC't => .Reduce_act .Prod'statement_dangerous'1
  | .CONTINUE't => .Reduce_act .Prod'statement_dangerous'1
  | .CONSTANT't => .Reduce_act .Prod'statement_dangerous'1
  | .CONST't => .Reduce_act .Prod'statement_dangerous'1
  | .CHAR't => .Reduce_act .Prod'statement_dangerous'1
  | .CASE't => .Reduce_act .Prod'statement_dangerous'1
  | .BUILTIN_VA_ARG't => .Reduce_act .Prod'statement_dangerous'1
  | .BUILTIN_OFFSETOF't => .Reduce_act .Prod'statement_dangerous'1
  | .BREAK't => .Reduce_act .Prod'statement_dangerous'1
  | .BANG't => .Reduce_act .Prod'statement_dangerous'1
  | .AUTO't => .Reduce_act .Prod'statement_dangerous'1
  | .ATTRIBUTE't => .Reduce_act .Prod'statement_dangerous'1
  | .ASM't => .Reduce_act .Prod'statement_dangerous'1
  | .AND't => .Reduce_act .Prod'statement_dangerous'1
  | .ALIGNOF't => .Reduce_act .Prod'statement_dangerous'1
  | .ALIGNAS't => .Reduce_act .Prod'statement_dangerous'1
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_595`. -/
def lookahead_Ninit_Nis_595 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .WHILE't => .Reduce_act .Prod'statement_dangerous'6
  | .VOLATILE't => .Reduce_act .Prod'statement_dangerous'6
  | .VOID't => .Reduce_act .Prod'statement_dangerous'6
  | .VAR_NAME't => .Reduce_act .Prod'statement_dangerous'6
  | .UNSIGNED't => .Reduce_act .Prod'statement_dangerous'6
  | .UNION't => .Reduce_act .Prod'statement_dangerous'6
  | .UNDERSCORE_BOOL't => .Reduce_act .Prod'statement_dangerous'6
  | .TYPEDEF_NAME't => .Reduce_act .Prod'statement_dangerous'6
  | .TYPEDEF't => .Reduce_act .Prod'statement_dangerous'6
  | .TILDE't => .Reduce_act .Prod'statement_dangerous'6
  | .SWITCH't => .Reduce_act .Prod'statement_dangerous'6
  | .STRUCT't => .Reduce_act .Prod'statement_dangerous'6
  | .STRING_LITERAL't => .Reduce_act .Prod'statement_dangerous'6
  | .STATIC_ASSERT't => .Reduce_act .Prod'statement_dangerous'6
  | .STATIC't => .Reduce_act .Prod'statement_dangerous'6
  | .STAR't => .Reduce_act .Prod'statement_dangerous'6
  | .SIZEOF't => .Reduce_act .Prod'statement_dangerous'6
  | .SIGNED't => .Reduce_act .Prod'statement_dangerous'6
  | .SHORT't => .Reduce_act .Prod'statement_dangerous'6
  | .SEMICOLON't => .Reduce_act .Prod'statement_dangerous'6
  | .RETURN't => .Reduce_act .Prod'statement_dangerous'6
  | .RESTRICT't => .Reduce_act .Prod'statement_dangerous'6
  | .REGISTER't => .Reduce_act .Prod'statement_dangerous'6
  | .RBRACE't => .Reduce_act .Prod'statement_dangerous'6
  | .PRAGMA't => .Reduce_act .Prod'statement_dangerous'6
  | .PLUS't => .Reduce_act .Prod'statement_dangerous'6
  | .PACKED't => .Reduce_act .Prod'statement_dangerous'6
  | .OTHER_NAME't => .Reduce_act .Prod'statement_dangerous'6
  | .NORETURN't => .Reduce_act .Prod'statement_dangerous'6
  | .MINUS't => .Reduce_act .Prod'statement_dangerous'6
  | .LPAREN't => .Reduce_act .Prod'statement_dangerous'6
  | .LONG't => .Reduce_act .Prod'statement_dangerous'6
  | .LBRACE't => .Reduce_act .Prod'statement_dangerous'6
  | .INT't => .Reduce_act .Prod'statement_dangerous'6
  | .INLINE't => .Reduce_act .Prod'statement_dangerous'6
  | .INC't => .Reduce_act .Prod'statement_dangerous'6
  | .IF_'t => .Reduce_act .Prod'statement_dangerous'6
  | .GOTO't => .Reduce_act .Prod'statement_dangerous'6
  | .GENERIC't => .Reduce_act .Prod'statement_dangerous'6
  | .FOR't => .Reduce_act .Prod'statement_dangerous'6
  | .FLOAT16't => .Reduce_act .Prod'statement_dangerous'6
  | .FLOAT't => .Reduce_act .Prod'statement_dangerous'6
  | .EXTERN't => .Reduce_act .Prod'statement_dangerous'6
  | .ENUM't => .Reduce_act .Prod'statement_dangerous'6
  | .ELSE't => .Reduce_act .Prod'statement_safe'6
  | .DOUBLE't => .Reduce_act .Prod'statement_dangerous'6
  | .DO't => .Reduce_act .Prod'statement_dangerous'6
  | .DEFAULT't => .Reduce_act .Prod'statement_dangerous'6
  | .DEC't => .Reduce_act .Prod'statement_dangerous'6
  | .CONTINUE't => .Reduce_act .Prod'statement_dangerous'6
  | .CONSTANT't => .Reduce_act .Prod'statement_dangerous'6
  | .CONST't => .Reduce_act .Prod'statement_dangerous'6
  | .CHAR't => .Reduce_act .Prod'statement_dangerous'6
  | .CASE't => .Reduce_act .Prod'statement_dangerous'6
  | .BUILTIN_VA_ARG't => .Reduce_act .Prod'statement_dangerous'6
  | .BUILTIN_OFFSETOF't => .Reduce_act .Prod'statement_dangerous'6
  | .BREAK't => .Reduce_act .Prod'statement_dangerous'6
  | .BANG't => .Reduce_act .Prod'statement_dangerous'6
  | .AUTO't => .Reduce_act .Prod'statement_dangerous'6
  | .ATTRIBUTE't => .Reduce_act .Prod'statement_dangerous'6
  | .ASM't => .Reduce_act .Prod'statement_dangerous'6
  | .AND't => .Reduce_act .Prod'statement_dangerous'6
  | .ALIGNOF't => .Reduce_act .Prod'statement_dangerous'6
  | .ALIGNAS't => .Reduce_act .Prod'statement_dangerous'6
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_598`. -/
def lookahead_Ninit_Nis_598 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .RPAREN't => .Shift_act (nis 66) rfl
  | .COMMA't => .Shift_act (nis 537) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_599`. -/
def lookahead_Ninit_Nis_599 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .WHILE't => .Shift_act (nis 215) rfl
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .SWITCH't => .Shift_act (nis 211) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .SEMICOLON't => .Shift_act (nis 226) rfl
  | .RETURN't => .Shift_act (nis 225) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .OTHER_NAME't => .Shift_act (nis 207) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .LBRACE't => .Shift_act (nis 235) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .IF_'t => .Shift_act (nis 205) rfl
  | .GOTO't => .Shift_act (nis 201) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .FOR't => .Shift_act (nis 198) rfl
  | .DO't => .Shift_act (nis 193) rfl
  | .DEFAULT't => .Shift_act (nis 82) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONTINUE't => .Shift_act (nis 184) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .CASE't => .Shift_act (nis 80) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BREAK't => .Shift_act (nis 179) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .ASM't => .Shift_act (nis 177) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_601`. -/
def lookahead_Ninit_Nis_601 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .SEMICOLON't => .Shift_act (nis 63) rfl
  | .COMMA't => .Shift_act (nis 537) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_602`. -/
def lookahead_Ninit_Nis_602 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .RPAREN't => .Shift_act (nis 62) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_603`. -/
def lookahead_Ninit_Nis_603 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .WHILE't => .Shift_act (nis 215) rfl
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .SWITCH't => .Shift_act (nis 211) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .SEMICOLON't => .Shift_act (nis 226) rfl
  | .RETURN't => .Shift_act (nis 225) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .OTHER_NAME't => .Shift_act (nis 207) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .LBRACE't => .Shift_act (nis 235) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .IF_'t => .Shift_act (nis 205) rfl
  | .GOTO't => .Shift_act (nis 201) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .FOR't => .Shift_act (nis 198) rfl
  | .DO't => .Shift_act (nis 193) rfl
  | .DEFAULT't => .Shift_act (nis 82) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONTINUE't => .Shift_act (nis 184) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .CASE't => .Shift_act (nis 80) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BREAK't => .Shift_act (nis 179) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .ASM't => .Shift_act (nis 177) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_605`. -/
def lookahead_Ninit_Nis_605 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .RPAREN't => .Shift_act (nis 59) rfl
  | .COMMA't => .Shift_act (nis 537) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_606`. -/
def lookahead_Ninit_Nis_606 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .WHILE't => .Shift_act (nis 215) rfl
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .SWITCH't => .Shift_act (nis 211) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .SEMICOLON't => .Shift_act (nis 226) rfl
  | .RETURN't => .Shift_act (nis 225) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .OTHER_NAME't => .Shift_act (nis 207) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .LBRACE't => .Shift_act (nis 235) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .IF_'t => .Shift_act (nis 205) rfl
  | .GOTO't => .Shift_act (nis 201) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .FOR't => .Shift_act (nis 198) rfl
  | .DO't => .Shift_act (nis 193) rfl
  | .DEFAULT't => .Shift_act (nis 82) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONTINUE't => .Shift_act (nis 184) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .CASE't => .Shift_act (nis 80) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BREAK't => .Shift_act (nis 179) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .ASM't => .Shift_act (nis 177) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_608`. -/
def lookahead_Ninit_Nis_608 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .SEMICOLON't => .Shift_act (nis 56) rfl
  | .COMMA't => .Shift_act (nis 537) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_609`. -/
def lookahead_Ninit_Nis_609 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .SEMICOLON't => .Shift_act (nis 55) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_610`. -/
def lookahead_Ninit_Nis_610 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .RPAREN't => .Shift_act (nis 54) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_611`. -/
def lookahead_Ninit_Nis_611 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .WHILE't => .Shift_act (nis 215) rfl
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .SWITCH't => .Shift_act (nis 211) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .SEMICOLON't => .Shift_act (nis 226) rfl
  | .RETURN't => .Shift_act (nis 225) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .OTHER_NAME't => .Shift_act (nis 207) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .LBRACE't => .Shift_act (nis 235) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .IF_'t => .Shift_act (nis 205) rfl
  | .GOTO't => .Shift_act (nis 201) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .FOR't => .Shift_act (nis 198) rfl
  | .DO't => .Shift_act (nis 193) rfl
  | .DEFAULT't => .Shift_act (nis 82) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONTINUE't => .Shift_act (nis 184) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .CASE't => .Shift_act (nis 80) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BREAK't => .Shift_act (nis 179) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .ASM't => .Shift_act (nis 177) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_613`. -/
def lookahead_Ninit_Nis_613 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .RPAREN't => .Shift_act (nis 51) rfl
  | .COMMA't => .Shift_act (nis 537) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_614`. -/
def lookahead_Ninit_Nis_614 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .WHILE't => .Shift_act (nis 215) rfl
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .SWITCH't => .Shift_act (nis 211) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .SEMICOLON't => .Shift_act (nis 226) rfl
  | .RETURN't => .Shift_act (nis 225) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .OTHER_NAME't => .Shift_act (nis 207) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .LBRACE't => .Shift_act (nis 235) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .IF_'t => .Shift_act (nis 205) rfl
  | .GOTO't => .Shift_act (nis 201) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .FOR't => .Shift_act (nis 198) rfl
  | .DO't => .Shift_act (nis 193) rfl
  | .DEFAULT't => .Shift_act (nis 82) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONTINUE't => .Shift_act (nis 184) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .CASE't => .Shift_act (nis 80) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BREAK't => .Shift_act (nis 179) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .ASM't => .Shift_act (nis 177) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_616`. -/
def lookahead_Ninit_Nis_616 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .SEMICOLON't => .Shift_act (nis 48) rfl
  | .COMMA't => .Shift_act (nis 537) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_617`. -/
def lookahead_Ninit_Nis_617 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .RPAREN't => .Shift_act (nis 47) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_618`. -/
def lookahead_Ninit_Nis_618 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .WHILE't => .Shift_act (nis 215) rfl
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .SWITCH't => .Shift_act (nis 211) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .SEMICOLON't => .Shift_act (nis 226) rfl
  | .RETURN't => .Shift_act (nis 225) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .OTHER_NAME't => .Shift_act (nis 207) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .LBRACE't => .Shift_act (nis 235) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .IF_'t => .Shift_act (nis 205) rfl
  | .GOTO't => .Shift_act (nis 201) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .FOR't => .Shift_act (nis 198) rfl
  | .DO't => .Shift_act (nis 193) rfl
  | .DEFAULT't => .Shift_act (nis 82) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONTINUE't => .Shift_act (nis 184) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .CASE't => .Shift_act (nis 80) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BREAK't => .Shift_act (nis 179) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .ASM't => .Shift_act (nis 177) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_620`. -/
def lookahead_Ninit_Nis_620 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .RPAREN't => .Shift_act (nis 44) rfl
  | .COMMA't => .Shift_act (nis 537) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_621`. -/
def lookahead_Ninit_Nis_621 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .WHILE't => .Shift_act (nis 215) rfl
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .SWITCH't => .Shift_act (nis 211) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .SEMICOLON't => .Shift_act (nis 226) rfl
  | .RETURN't => .Shift_act (nis 225) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .OTHER_NAME't => .Shift_act (nis 207) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .LBRACE't => .Shift_act (nis 235) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .IF_'t => .Shift_act (nis 205) rfl
  | .GOTO't => .Shift_act (nis 201) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .FOR't => .Shift_act (nis 198) rfl
  | .DO't => .Shift_act (nis 193) rfl
  | .DEFAULT't => .Shift_act (nis 82) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONTINUE't => .Shift_act (nis 184) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .CASE't => .Shift_act (nis 80) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BREAK't => .Shift_act (nis 179) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .ASM't => .Shift_act (nis 177) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_623`. -/
def lookahead_Ninit_Nis_623 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .SEMICOLON't => .Shift_act (nis 41) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_624`. -/
def lookahead_Ninit_Nis_624 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .RPAREN't => .Shift_act (nis 40) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_625`. -/
def lookahead_Ninit_Nis_625 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .WHILE't => .Shift_act (nis 215) rfl
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .SWITCH't => .Shift_act (nis 211) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .SEMICOLON't => .Shift_act (nis 226) rfl
  | .RETURN't => .Shift_act (nis 225) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .OTHER_NAME't => .Shift_act (nis 207) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .LBRACE't => .Shift_act (nis 235) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .IF_'t => .Shift_act (nis 205) rfl
  | .GOTO't => .Shift_act (nis 201) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .FOR't => .Shift_act (nis 198) rfl
  | .DO't => .Shift_act (nis 193) rfl
  | .DEFAULT't => .Shift_act (nis 82) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONTINUE't => .Shift_act (nis 184) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .CASE't => .Shift_act (nis 80) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BREAK't => .Shift_act (nis 179) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .ASM't => .Shift_act (nis 177) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_627`. -/
def lookahead_Ninit_Nis_627 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .RPAREN't => .Shift_act (nis 37) rfl
  | .COMMA't => .Shift_act (nis 537) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_628`. -/
def lookahead_Ninit_Nis_628 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .WHILE't => .Shift_act (nis 215) rfl
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .SWITCH't => .Shift_act (nis 211) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .SEMICOLON't => .Shift_act (nis 226) rfl
  | .RETURN't => .Shift_act (nis 225) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .OTHER_NAME't => .Shift_act (nis 207) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .LBRACE't => .Shift_act (nis 235) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .IF_'t => .Shift_act (nis 205) rfl
  | .GOTO't => .Shift_act (nis 201) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .FOR't => .Shift_act (nis 198) rfl
  | .DO't => .Shift_act (nis 193) rfl
  | .DEFAULT't => .Shift_act (nis 82) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONTINUE't => .Shift_act (nis 184) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .CASE't => .Shift_act (nis 80) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BREAK't => .Shift_act (nis 179) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .ASM't => .Shift_act (nis 177) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_630`. -/
def lookahead_Ninit_Nis_630 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .SEMICOLON't => .Shift_act (nis 34) rfl
  | .COMMA't => .Shift_act (nis 537) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_631`. -/
def lookahead_Ninit_Nis_631 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .RPAREN't => .Shift_act (nis 33) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_632`. -/
def lookahead_Ninit_Nis_632 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .WHILE't => .Shift_act (nis 215) rfl
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .SWITCH't => .Shift_act (nis 211) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .SEMICOLON't => .Shift_act (nis 226) rfl
  | .RETURN't => .Shift_act (nis 225) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .OTHER_NAME't => .Shift_act (nis 207) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .LBRACE't => .Shift_act (nis 235) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .IF_'t => .Shift_act (nis 205) rfl
  | .GOTO't => .Shift_act (nis 201) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .FOR't => .Shift_act (nis 198) rfl
  | .DO't => .Shift_act (nis 193) rfl
  | .DEFAULT't => .Shift_act (nis 82) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONTINUE't => .Shift_act (nis 184) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .CASE't => .Shift_act (nis 80) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BREAK't => .Shift_act (nis 179) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .ASM't => .Shift_act (nis 177) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_634`. -/
def lookahead_Ninit_Nis_634 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .RPAREN't => .Shift_act (nis 30) rfl
  | .COMMA't => .Shift_act (nis 537) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_635`. -/
def lookahead_Ninit_Nis_635 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .WHILE't => .Shift_act (nis 215) rfl
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .SWITCH't => .Shift_act (nis 211) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .SEMICOLON't => .Shift_act (nis 226) rfl
  | .RETURN't => .Shift_act (nis 225) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .OTHER_NAME't => .Shift_act (nis 207) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .LBRACE't => .Shift_act (nis 235) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .IF_'t => .Shift_act (nis 205) rfl
  | .GOTO't => .Shift_act (nis 201) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .FOR't => .Shift_act (nis 198) rfl
  | .DO't => .Shift_act (nis 193) rfl
  | .DEFAULT't => .Shift_act (nis 82) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONTINUE't => .Shift_act (nis 184) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .CASE't => .Shift_act (nis 80) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BREAK't => .Shift_act (nis 179) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .ASM't => .Shift_act (nis 177) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_637`. -/
def lookahead_Ninit_Nis_637 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .ELSE't => .Shift_act (nis 27) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_638`. -/
def lookahead_Ninit_Nis_638 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .WHILE't => .Shift_act (nis 215) rfl
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .SWITCH't => .Shift_act (nis 211) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .SEMICOLON't => .Shift_act (nis 226) rfl
  | .RETURN't => .Shift_act (nis 225) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .OTHER_NAME't => .Shift_act (nis 207) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .LBRACE't => .Shift_act (nis 235) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .IF_'t => .Shift_act (nis 205) rfl
  | .GOTO't => .Shift_act (nis 201) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .FOR't => .Shift_act (nis 198) rfl
  | .DO't => .Shift_act (nis 193) rfl
  | .DEFAULT't => .Shift_act (nis 82) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONTINUE't => .Shift_act (nis 184) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .CASE't => .Shift_act (nis 80) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BREAK't => .Shift_act (nis 179) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .ASM't => .Shift_act (nis 177) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_648`. -/
def lookahead_Ninit_Nis_648 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .ELSE't => .Shift_act (nis 16) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_649`. -/
def lookahead_Ninit_Nis_649 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .WHILE't => .Shift_act (nis 234) rfl
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .SWITCH't => .Shift_act (nis 230) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .SEMICOLON't => .Shift_act (nis 226) rfl
  | .RETURN't => .Shift_act (nis 225) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .OTHER_NAME't => .Shift_act (nis 221) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .LBRACE't => .Shift_act (nis 235) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .IF_'t => .Shift_act (nis 219) rfl
  | .GOTO't => .Shift_act (nis 201) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .FOR't => .Shift_act (nis 192) rfl
  | .DO't => .Shift_act (nis 187) rfl
  | .DEFAULT't => .Shift_act (nis 186) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONTINUE't => .Shift_act (nis 184) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .CASE't => .Shift_act (nis 182) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BREAK't => .Shift_act (nis 179) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .ASM't => .Shift_act (nis 177) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_654`. -/
def lookahead_Ninit_Nis_654 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .WHILE't => .Shift_act (nis 234) rfl
  | .VOLATILE't => .Shift_act (nis 663) rfl
  | .VOID't => .Shift_act (nis 662) rfl
  | .VAR_NAME't => .Shift_act (nis 653) rfl
  | .UNSIGNED't => .Shift_act (nis 661) rfl
  | .UNION't => .Shift_act (nis 660) rfl
  | .UNDERSCORE_BOOL't => .Shift_act (nis 659) rfl
  | .TYPEDEF_NAME't => .Shift_act (nis 658) rfl
  | .TYPEDEF't => .Shift_act (nis 657) rfl
  | .TILDE't => .Shift_act (nis 652) rfl
  | .SWITCH't => .Shift_act (nis 230) rfl
  | .STRUCT't => .Shift_act (nis 656) rfl
  | .STRING_LITERAL't => .Shift_act (nis 651) rfl
  | .STATIC_ASSERT't => .Shift_act (nis 655) rfl
  | .STATIC't => .Shift_act (nis 488) rfl
  | .STAR't => .Shift_act (nis 650) rfl
  | .SIZEOF't => .Shift_act (nis 649) rfl
  | .SIGNED't => .Shift_act (nis 645) rfl
  | .SHORT't => .Shift_act (nis 644) rfl
  | .SEMICOLON't => .Shift_act (nis 226) rfl
  | .RETURN't => .Shift_act (nis 225) rfl
  | .RESTRICT't => .Shift_act (nis 643) rfl
  | .REGISTER't => .Shift_act (nis 486) rfl
  | .RBRACE't => .Shift_act (nis 10) rfl
  | .PRAGMA't => .Shift_act (nis 14) rfl
  | .PLUS't => .Shift_act (nis 648) rfl
  | .PACKED't => .Shift_act (nis 642) rfl
  | .OTHER_NAME't => .Shift_act (nis 221) rfl
  | .NORETURN't => .Shift_act (nis 485) rfl
  | .MINUS't => .Shift_act (nis 647) rfl
  | .LPAREN't => .Shift_act (nis 640) rfl
  | .LONG't => .Shift_act (nis 639) rfl
  | .LBRACE't => .Shift_act (nis 235) rfl
  | .INT't => .Shift_act (nis 638) rfl
  | .INLINE't => .Shift_act (nis 484) rfl
  | .INC't => .Shift_act (nis 637) rfl
  | .IF_'t => .Shift_act (nis 219) rfl
  | .GOTO't => .Shift_act (nis 201) rfl
  | .GENERIC't => .Shift_act (nis 635) rfl
  | .FOR't => .Shift_act (nis 192) rfl
  | .FLOAT16't => .Shift_act (nis 627) rfl
  | .FLOAT't => .Shift_act (nis 626) rfl
  | .EXTERN't => .Shift_act (nis 483) rfl
  | .ENUM't => .Shift_act (nis 625) rfl
  | .DOUBLE't => .Shift_act (nis 611) rfl
  | .DO't => .Shift_act (nis 187) rfl
  | .DEFAULT't => .Shift_act (nis 186) rfl
  | .DEC't => .Shift_act (nis 633) rfl
  | .CONTINUE't => .Shift_act (nis 184) rfl
  | .CONSTANT't => .Shift_act (nis 632) rfl
  | .CONST't => .Shift_act (nis 610) rfl
  | .CHAR't => .Shift_act (nis 609) rfl
  | .CASE't => .Shift_act (nis 182) rfl
  | .BUILTIN_VA_ARG't => .Shift_act (nis 631) rfl
  | .BUILTIN_OFFSETOF't => .Shift_act (nis 629) rfl
  | .BREAK't => .Shift_act (nis 179) rfl
  | .BANG't => .Shift_act (nis 615) rfl
  | .AUTO't => .Shift_act (nis 482) rfl
  | .ATTRIBUTE't => .Shift_act (nis 624) rfl
  | .ASM't => .Shift_act (nis 177) rfl
  | .AND't => .Shift_act (nis 614) rfl
  | .ALIGNOF't => .Shift_act (nis 613) rfl
  | .ALIGNAS't => .Shift_act (nis 608) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_661`. -/
def lookahead_Ninit_Nis_661 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .VOLATILE't => .Shift_act (nis 663) rfl
  | .VOID't => .Shift_act (nis 662) rfl
  | .UNSIGNED't => .Shift_act (nis 661) rfl
  | .UNION't => .Shift_act (nis 660) rfl
  | .UNDERSCORE_BOOL't => .Shift_act (nis 659) rfl
  | .TYPEDEF_NAME't => .Shift_act (nis 658) rfl
  | .TYPEDEF't => .Shift_act (nis 657) rfl
  | .STRUCT't => .Shift_act (nis 656) rfl
  | .STATIC't => .Shift_act (nis 488) rfl
  | .SIGNED't => .Shift_act (nis 645) rfl
  | .SHORT't => .Shift_act (nis 644) rfl
  | .SEMICOLON't => .Reduce_act .Prod'attribute_specifier_list'0
  | .RESTRICT't => .Shift_act (nis 643) rfl
  | .REGISTER't => .Shift_act (nis 486) rfl
  | .PACKED't => .Shift_act (nis 642) rfl
  | .NORETURN't => .Shift_act (nis 485) rfl
  | .LONG't => .Shift_act (nis 639) rfl
  | .LBRACE't => .Reduce_act .Prod'attribute_specifier_list'0
  | .INT't => .Shift_act (nis 638) rfl
  | .INLINE't => .Shift_act (nis 484) rfl
  | .FLOAT16't => .Shift_act (nis 627) rfl
  | .FLOAT't => .Shift_act (nis 626) rfl
  | .EXTERN't => .Shift_act (nis 483) rfl
  | .EQ't => .Reduce_act .Prod'attribute_specifier_list'0
  | .ENUM't => .Shift_act (nis 625) rfl
  | .DOUBLE't => .Shift_act (nis 611) rfl
  | .CONST't => .Shift_act (nis 610) rfl
  | .COMMA't => .Reduce_act .Prod'attribute_specifier_list'0
  | .CHAR't => .Shift_act (nis 609) rfl
  | .AUTO't => .Shift_act (nis 482) rfl
  | .ATTRIBUTE't => .Shift_act (nis 624) rfl
  | .ALIGNAS't => .Shift_act (nis 608) rfl
  | _ => .Fail_act

/-- Lookahead row of Coq `action_table` for state `Ninit_Nis_662`. -/
def lookahead_Ninit_Nis_662 (t : terminal) :
    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=
  match t with
  | .SEMICOLON't => .Reduce_act .Prod'init_declarator'0
  | .LBRACE't => .Shift_act (nis 235) rfl
  | .EQ't => .Shift_act (nis 241) rfl
  | .COMMA't => .Reduce_act .Prod'init_declarator'0
  | _ => .Fail_act

/-- Coq `action_table` on non-initial states, keyed by state index. -/
def action_table_aux (n : Nat) :
    Action grammar noninitstate last_symb_of_non_init_state :=
  if n < 332 then
    if n < 166 then
      if n < 83 then
        if n < 41 then
          if n < 20 then
            if n < 10 then
              if n < 5 then
                if n < 2 then
                  if n < 1 then
                    .Default_reduce_act .Prod'translation_unit'0
                  else
                    .Default_reduce_act .Prod'external_declaration'1
                else
                  if n < 3 then
                    .Default_reduce_act .Prod'function_definition'1
                  else
                    if n < 4 then
                      .Lookahead_act lookahead_Ninit_Nis_662
                    else
                      .Lookahead_act lookahead_Ninit_Nis_661
              else
                if n < 7 then
                  if n < 6 then
                    .Default_reduce_act .Prod'declaration_list'0
                  else
                    .Default_reduce_act .Prod'function_definition'0
                else
                  if n < 8 then
                    .Default_reduce_act .Prod'declaration_list'1
                  else
                    if n < 9 then
                      .Default_reduce_act .Prod'block_item_list'0
                    else
                      .Default_reduce_act .Prod'block_item_list'1
            else
              if n < 15 then
                if n < 12 then
                  if n < 11 then
                    .Default_reduce_act .Prod'compound_statement'0
                  else
                    .Lookahead_act lookahead_Ninit_Nis_654
                else
                  if n < 13 then
                    .Default_reduce_act .Prod'block_item'0
                  else
                    if n < 14 then
                      .Default_reduce_act .Prod'block_item'1
                    else
                      .Default_reduce_act .Prod'block_item'2
              else
                if n < 17 then
                  if n < 16 then
                    .Default_reduce_act .Prod'compound_statement'1
                  else
                    .Lookahead_act lookahead_Ninit_Nis_649
                else
                  if n < 18 then
                    .Lookahead_act lookahead_Ninit_Nis_648
                  else
                    if n < 19 then
                      .Default_reduce_act .Prod'iteration_statement_statement_dangerous_'0
                    else
                      .Default_reduce_act .Prod'iteration_statement_statement_safe_'0
          else
            if n < 30 then
              if n < 25 then
                if n < 22 then
                  if n < 21 then
                    .Default_reduce_act .Prod'selection_statement_dangerous'2
                  else
                    .Default_reduce_act .Prod'selection_statement_safe'1
                else
                  if n < 23 then
                    .Default_reduce_act .Prod'labeled_statement_statement_dangerous_'0
                  else
                    if n < 24 then
                      .Default_reduce_act .Prod'labeled_statement_statement_safe_'0
                    else
                      .Default_reduce_act .Prod'selection_statement_dangerous'0
              else
                if n < 27 then
                  if n < 26 then
                    .Default_reduce_act .Prod'selection_statement_dangerous'1
                  else
                    .Default_reduce_act .Prod'selection_statement_safe'0
                else
                  if n < 28 then
                    .Lookahead_act lookahead_Ninit_Nis_638
                  else
                    if n < 29 then
                      .Lookahead_act lookahead_Ninit_Nis_637
                    else
                      .Default_reduce_act .Prod'iteration_statement_statement_safe_'3
            else
              if n < 35 then
                if n < 32 then
                  if n < 31 then
                    .Lookahead_act lookahead_Ninit_Nis_635
                  else
                    .Lookahead_act lookahead_Ninit_Nis_634
                else
                  if n < 33 then
                    .Default_reduce_act .Prod'iteration_statement_statement_safe_'9
                  else
                    if n < 34 then
                      .Lookahead_act lookahead_Ninit_Nis_632
                    else
                      .Lookahead_act lookahead_Ninit_Nis_631
              else
                if n < 38 then
                  if n < 36 then
                    .Lookahead_act lookahead_Ninit_Nis_630
                  else
                    if n < 37 then
                      .Default_reduce_act .Prod'iteration_statement_statement_safe_'6
                    else
                      .Lookahead_act lookahead_Ninit_Nis_628
                else
                  if n < 39 then
                    .Lookahead_act lookahead_Ninit_Nis_627
                  else
                    if n < 40 then
                      .Default_reduce_act .Prod'iteration_statement_statement_safe_'12
                    else
                      .Lookahead_act lookahead_Ninit_Nis_625
        else
          if n < 62 then
            if n < 51 then
              if n < 46 then
                if n < 43 then
                  if n < 42 then
                    .Lookahead_act lookahead_Ninit_Nis_624
                  else
                    .Lookahead_act lookahead_Ninit_Nis_623
                else
                  if n < 44 then
                    .Default_reduce_act .Prod'iteration_statement_statement_safe_'2
                  else
                    if n < 45 then
                      .Lookahead_act lookahead_Ninit_Nis_621
                    else
                      .Lookahead_act lookahead_Ninit_Nis_620
              else
                if n < 48 then
                  if n < 47 then
                    .Default_reduce_act .Prod'iteration_statement_statement_safe_'8
                  else
                    .Lookahead_act lookahead_Ninit_Nis_618
                else
                  if n < 49 then
                    .Lookahead_act lookahead_Ninit_Nis_617
                  else
                    if n < 50 then
                      .Lookahead_act lookahead_Ninit_Nis_616
                    else
                      .Default_reduce_act .Prod'iteration_statement_statement_safe_'5
            else
              if n < 56 then
                if n < 53 then
                  if n < 52 then
                    .Lookahead_act lookahead_Ninit_Nis_614
                  else
                    .Lookahead_act lookahead_Ninit_Nis_613
                else
                  if n < 54 then
                    .Default_reduce_act .Prod'iteration_statement_statement_safe_'11
                  else
                    if n < 55 then
                      .Lookahead_act lookahead_Ninit_Nis_611
                    else
                      .Lookahead_act lookahead_Ninit_Nis_610
              else
                if n < 59 then
                  if n < 57 then
                    .Lookahead_act lookahead_Ninit_Nis_609
                  else
                    if n < 58 then
                      .Lookahead_act lookahead_Ninit_Nis_608
                    else
                      .Default_reduce_act .Prod'iteration_statement_statement_safe_'4
                else
                  if n < 60 then
                    .Lookahead_act lookahead_Ninit_Nis_606
                  else
                    if n < 61 then
                      .Lookahead_act lookahead_Ninit_Nis_605
                    else
                      .Default_reduce_act .Prod'iteration_statement_statement_safe_'10
          else
            if n < 72 then
              if n < 67 then
                if n < 64 then
                  if n < 63 then
                    .Lookahead_act lookahead_Ninit_Nis_603
                  else
                    .Lookahead_act lookahead_Ninit_Nis_602
                else
                  if n < 65 then
                    .Lookahead_act lookahead_Ninit_Nis_601
                  else
                    if n < 66 then
                      .Default_reduce_act .Prod'iteration_statement_statement_safe_'7
                    else
                      .Lookahead_act lookahead_Ninit_Nis_599
              else
                if n < 69 then
                  if n < 68 then
                    .Lookahead_act lookahead_Ninit_Nis_598
                  else
                    .Default_reduce_act .Prod'iteration_statement_statement_safe_'13
                else
                  if n < 70 then
                    .Default_reduce_act .Prod'labeled_statement_statement_safe_'2
                  else
                    if n < 71 then
                      .Lookahead_act lookahead_Ninit_Nis_595
                    else
                      .Lookahead_act lookahead_Ninit_Nis_594
            else
              if n < 77 then
                if n < 74 then
                  if n < 73 then
                    .Lookahead_act lookahead_Ninit_Nis_593
                  else
                    .Default_reduce_act .Prod'statement_safe'4
                else
                  if n < 75 then
                    .Lookahead_act lookahead_Ninit_Nis_591
                  else
                    if n < 76 then
                      .Default_reduce_act .Prod'statement_safe'0
                    else
                      .Default_reduce_act .Prod'statement_safe'3
              else
                if n < 80 then
                  if n < 78 then
                    .Default_reduce_act .Prod'labeled_statement_statement_safe_'1
                  else
                    if n < 79 then
                      .Lookahead_act lookahead_Ninit_Nis_587
                    else
                      .Lookahead_act lookahead_Ninit_Nis_586
                else
                  if n < 81 then
                    .Lookahead_act lookahead_Ninit_Nis_585
                  else
                    if n < 82 then
                      .Lookahead_act lookahead_Ninit_Nis_584
                    else
                      .Lookahead_act lookahead_Ninit_Nis_583
      else
        if n < 124 then
          if n < 103 then
            if n < 93 then
              if n < 88 then
                if n < 85 then
                  if n < 84 then
                    .Lookahead_act lookahead_Ninit_Nis_582
                  else
                    .Lookahead_act lookahead_Ninit_Nis_581
                else
                  if n < 86 then
                    .Lookahead_act lookahead_Ninit_Nis_580
                  else
                    if n < 87 then
                      .Lookahead_act lookahead_Ninit_Nis_579
                    else
                      .Lookahead_act lookahead_Ninit_Nis_578
              else
                if n < 90 then
                  if n < 89 then
                    .Lookahead_act lookahead_Ninit_Nis_577
                  else
                    .Default_reduce_act .Prod'iteration_statement_statement_dangerous_'3
                else
                  if n < 91 then
                    .Lookahead_act lookahead_Ninit_Nis_575
                  else
                    if n < 92 then
                      .Lookahead_act lookahead_Ninit_Nis_574
                    else
                      .Default_reduce_act .Prod'iteration_statement_statement_dangerous_'9
            else
              if n < 98 then
                if n < 95 then
                  if n < 94 then
                    .Lookahead_act lookahead_Ninit_Nis_572
                  else
                    .Lookahead_act lookahead_Ninit_Nis_571
                else
                  if n < 96 then
                    .Lookahead_act lookahead_Ninit_Nis_570
                  else
                    if n < 97 then
                      .Default_reduce_act .Prod'iteration_statement_statement_dangerous_'6
                    else
                      .Lookahead_act lookahead_Ninit_Nis_568
              else
                if n < 100 then
                  if n < 99 then
                    .Lookahead_act lookahead_Ninit_Nis_567
                  else
                    .Default_reduce_act .Prod'iteration_statement_statement_dangerous_'12
                else
                  if n < 101 then
                    .Lookahead_act lookahead_Ninit_Nis_565
                  else
                    if n < 102 then
                      .Lookahead_act lookahead_Ninit_Nis_564
                    else
                      .Lookahead_act lookahead_Ninit_Nis_563
          else
            if n < 113 then
              if n < 108 then
                if n < 105 then
                  if n < 104 then
                    .Default_reduce_act .Prod'iteration_statement_statement_dangerous_'2
                  else
                    .Lookahead_act lookahead_Ninit_Nis_561
                else
                  if n < 106 then
                    .Lookahead_act lookahead_Ninit_Nis_560
                  else
                    if n < 107 then
                      .Default_reduce_act .Prod'iteration_statement_statement_dangerous_'8
                    else
                      .Lookahead_act lookahead_Ninit_Nis_558
              else
                if n < 110 then
                  if n < 109 then
                    .Lookahead_act lookahead_Ninit_Nis_557
                  else
                    .Lookahead_act lookahead_Ninit_Nis_556
                else
                  if n < 111 then
                    .Default_reduce_act .Prod'iteration_statement_statement_dangerous_'5
                  else
                    if n < 112 then
                      .Lookahead_act lookahead_Ninit_Nis_554
                    else
                      .Lookahead_act lookahead_Ninit_Nis_553
            else
              if n < 118 then
                if n < 115 then
                  if n < 114 then
                    .Default_reduce_act .Prod'iteration_statement_statement_dangerous_'11
                  else
                    .Lookahead_act lookahead_Ninit_Nis_551
                else
                  if n < 116 then
                    .Lookahead_act lookahead_Ninit_Nis_550
                  else
                    if n < 117 then
                      .Lookahead_act lookahead_Ninit_Nis_549
                    else
                      .Lookahead_act lookahead_Ninit_Nis_548
              else
                if n < 121 then
                  if n < 119 then
                    .Default_reduce_act .Prod'iteration_statement_statement_dangerous_'4
                  else
                    if n < 120 then
                      .Lookahead_act lookahead_Ninit_Nis_546
                    else
                      .Lookahead_act lookahead_Ninit_Nis_545
                else
                  if n < 122 then
                    .Default_reduce_act .Prod'iteration_statement_statement_dangerous_'10
                  else
                    if n < 123 then
                      .Lookahead_act lookahead_Ninit_Nis_543
                    else
                      .Lookahead_act lookahead_Ninit_Nis_542
        else
          if n < 145 then
            if n < 134 then
              if n < 129 then
                if n < 126 then
                  if n < 125 then
                    .Lookahead_act lookahead_Ninit_Nis_541
                  else
                    .Default_reduce_act .Prod'iteration_statement_statement_dangerous_'7
                else
                  if n < 127 then
                    .Lookahead_act lookahead_Ninit_Nis_539
                  else
                    if n < 128 then
                      .Lookahead_act lookahead_Ninit_Nis_538
                    else
                      .Default_reduce_act .Prod'iteration_statement_statement_dangerous_'13
              else
                if n < 131 then
                  if n < 130 then
                    .Default_reduce_act .Prod'iteration_statement_statement_dangerous_'1
                  else
                    .Lookahead_act lookahead_Ninit_Nis_535
                else
                  if n < 132 then
                    .Lookahead_act lookahead_Ninit_Nis_534
                  else
                    if n < 133 then
                      .Lookahead_act lookahead_Ninit_Nis_533
                    else
                      .Lookahead_act lookahead_Ninit_Nis_532
            else
              if n < 139 then
                if n < 136 then
                  if n < 135 then
                    .Lookahead_act lookahead_Ninit_Nis_531
                  else
                    .Default_reduce_act .Prod'labeled_statement_statement_dangerous_'2
                else
                  if n < 137 then
                    .Default_reduce_act .Prod'statement_dangerous'6
                  else
                    if n < 138 then
                      .Default_reduce_act .Prod'statement_dangerous'1
                    else
                      .Default_reduce_act .Prod'expression_statement'0
              else
                if n < 142 then
                  if n < 140 then
                    .Lookahead_act lookahead_Ninit_Nis_526
                  else
                    if n < 141 then
                      .Default_reduce_act .Prod'statement_dangerous'2
                    else
                      .Default_reduce_act .Prod'statement_dangerous'4
                else
                  if n < 143 then
                    .Default_reduce_act .Prod'statement_dangerous'5
                  else
                    if n < 144 then
                      .Default_reduce_act .Prod'statement_dangerous'0
                    else
                      .Default_reduce_act .Prod'statement_dangerous'3
          else
            if n < 155 then
              if n < 150 then
                if n < 147 then
                  if n < 146 then
                    .Default_reduce_act .Prod'labeled_statement_statement_dangerous_'1
                  else
                    .Default_reduce_act .Prod'asm_statement'0
                else
                  if n < 148 then
                    .Lookahead_act lookahead_Ninit_Nis_518
                  else
                    if n < 149 then
                      .Lookahead_act lookahead_Ninit_Nis_517
                    else
                      .Default_reduce_act .Prod'asm_operands_ne'1
              else
                if n < 152 then
                  if n < 151 then
                    .Default_reduce_act .Prod'asm_arguments'3
                  else
                    .Default_reduce_act .Prod'asm_flags'1
                else
                  if n < 153 then
                    .Lookahead_act lookahead_Ninit_Nis_513
                  else
                    if n < 154 then
                      .Lookahead_act lookahead_Ninit_Nis_512
                    else
                      .Lookahead_act lookahead_Ninit_Nis_511
            else
              if n < 160 then
                if n < 157 then
                  if n < 156 then
                    .Lookahead_act lookahead_Ninit_Nis_510
                  else
                    .Lookahead_act lookahead_Ninit_Nis_509
                else
                  if n < 158 then
                    .Lookahead_act lookahead_Ninit_Nis_508
                  else
                    if n < 159 then
                      .Default_reduce_act .Prod'asm_operand'0
                    else
                      .Lookahead_act lookahead_Ninit_Nis_506
              else
                if n < 163 then
                  if n < 161 then
                    .Lookahead_act lookahead_Ninit_Nis_505
                  else
                    if n < 162 then
                      .Lookahead_act lookahead_Ninit_Nis_504
                    else
                      .Lookahead_act lookahead_Ninit_Nis_503
                else
                  if n < 164 then
                    .Default_reduce_act .Prod'asm_operands_ne'0
                  else
                    if n < 165 then
                      .Lookahead_act lookahead_Ninit_Nis_501
                    else
                      .Lookahead_act lookahead_Ninit_Nis_500
    else
      if n < 249 then
        if n < 207 then
          if n < 186 then
            if n < 176 then
              if n < 171 then
                if n < 168 then
                  if n < 167 then
                    .Default_reduce_act .Prod'asm_op_name'1
                  else
                    .Lookahead_act lookahead_Ninit_Nis_498
                else
                  if n < 169 then
                    .Lookahead_act lookahead_Ninit_Nis_497
                  else
                    if n < 170 then
                      .Lookahead_act lookahead_Ninit_Nis_496
                    else
                      .Lookahead_act lookahead_Ninit_Nis_495
              else
                if n < 173 then
                  if n < 172 then
                    .Lookahead_act lookahead_Ninit_Nis_494
                  else
                    .Lookahead_act lookahead_Ninit_Nis_493
                else
                  if n < 174 then
                    .Default_reduce_act .Prod'asm_attributes'2
                  else
                    if n < 175 then
                      .Default_reduce_act .Prod'asm_attributes'1
                    else
                      .Lookahead_act lookahead_Ninit_Nis_490
            else
              if n < 181 then
                if n < 178 then
                  if n < 177 then
                    .Lookahead_act lookahead_Ninit_Nis_489
                  else
                    .Lookahead_act lookahead_Ninit_Nis_488
                else
                  if n < 179 then
                    .Default_reduce_act .Prod'jump_statement'2
                  else
                    if n < 180 then
                      .Lookahead_act lookahead_Ninit_Nis_486
                    else
                      .Lookahead_act lookahead_Ninit_Nis_485
              else
                if n < 183 then
                  if n < 182 then
                    .Lookahead_act lookahead_Ninit_Nis_484
                  else
                    .Lookahead_act lookahead_Ninit_Nis_483
                else
                  if n < 184 then
                    .Default_reduce_act .Prod'jump_statement'1
                  else
                    if n < 185 then
                      .Lookahead_act lookahead_Ninit_Nis_481
                    else
                      .Lookahead_act lookahead_Ninit_Nis_480
          else
            if n < 196 then
              if n < 191 then
                if n < 188 then
                  if n < 187 then
                    .Lookahead_act lookahead_Ninit_Nis_479
                  else
                    .Lookahead_act lookahead_Ninit_Nis_478
                else
                  if n < 189 then
                    .Lookahead_act lookahead_Ninit_Nis_477
                  else
                    if n < 190 then
                      .Lookahead_act lookahead_Ninit_Nis_476
                    else
                      .Lookahead_act lookahead_Ninit_Nis_475
              else
                if n < 193 then
                  if n < 192 then
                    .Lookahead_act lookahead_Ninit_Nis_474
                  else
                    .Lookahead_act lookahead_Ninit_Nis_473
                else
                  if n < 194 then
                    .Lookahead_act lookahead_Ninit_Nis_472
                  else
                    if n < 195 then
                      .Lookahead_act lookahead_Ninit_Nis_471
                    else
                      .Lookahead_act lookahead_Ninit_Nis_470
            else
              if n < 201 then
                if n < 198 then
                  if n < 197 then
                    .Lookahead_act lookahead_Ninit_Nis_469
                  else
                    .Lookahead_act lookahead_Ninit_Nis_468
                else
                  if n < 199 then
                    .Lookahead_act lookahead_Ninit_Nis_467
                  else
                    if n < 200 then
                      .Default_reduce_act .Prod'jump_statement'0
                    else
                      .Lookahead_act lookahead_Ninit_Nis_465
              else
                if n < 204 then
                  if n < 202 then
                    .Lookahead_act lookahead_Ninit_Nis_464
                  else
                    if n < 203 then
                      .Lookahead_act lookahead_Ninit_Nis_463
                    else
                      .Lookahead_act lookahead_Ninit_Nis_462
                else
                  if n < 205 then
                    .Lookahead_act lookahead_Ninit_Nis_461
                  else
                    if n < 206 then
                      .Lookahead_act lookahead_Ninit_Nis_460
                    else
                      .Lookahead_act lookahead_Ninit_Nis_459
        else
          if n < 228 then
            if n < 217 then
              if n < 212 then
                if n < 209 then
                  if n < 208 then
                    .Lookahead_act lookahead_Ninit_Nis_458
                  else
                    .Lookahead_act lookahead_Ninit_Nis_457
                else
                  if n < 210 then
                    .Lookahead_act lookahead_Ninit_Nis_456
                  else
                    if n < 211 then
                      .Lookahead_act lookahead_Ninit_Nis_455
                    else
                      .Lookahead_act lookahead_Ninit_Nis_454
              else
                if n < 214 then
                  if n < 213 then
                    .Lookahead_act lookahead_Ninit_Nis_453
                  else
                    .Lookahead_act lookahead_Ninit_Nis_452
                else
                  if n < 215 then
                    .Lookahead_act lookahead_Ninit_Nis_451
                  else
                    if n < 216 then
                      .Lookahead_act lookahead_Ninit_Nis_450
                    else
                      .Lookahead_act lookahead_Ninit_Nis_449
            else
              if n < 222 then
                if n < 219 then
                  if n < 218 then
                    .Lookahead_act lookahead_Ninit_Nis_448
                  else
                    .Lookahead_act lookahead_Ninit_Nis_447
                else
                  if n < 220 then
                    .Lookahead_act lookahead_Ninit_Nis_446
                  else
                    if n < 221 then
                      .Lookahead_act lookahead_Ninit_Nis_445
                    else
                      .Lookahead_act lookahead_Ninit_Nis_444
              else
                if n < 225 then
                  if n < 223 then
                    .Default_reduce_act .Prod'jump_statement'3
                  else
                    if n < 224 then
                      .Lookahead_act lookahead_Ninit_Nis_442
                    else
                      .Default_reduce_act .Prod'jump_statement'4
                else
                  if n < 226 then
                    .Lookahead_act lookahead_Ninit_Nis_440
                  else
                    if n < 227 then
                      .Default_reduce_act .Prod'expression_statement'1
                    else
                      .Lookahead_act lookahead_Ninit_Nis_438
          else
            if n < 238 then
              if n < 233 then
                if n < 230 then
                  if n < 229 then
                    .Lookahead_act lookahead_Ninit_Nis_437
                  else
                    .Lookahead_act lookahead_Ninit_Nis_436
                else
                  if n < 231 then
                    .Lookahead_act lookahead_Ninit_Nis_435
                  else
                    if n < 232 then
                      .Lookahead_act lookahead_Ninit_Nis_434
                    else
                      .Lookahead_act lookahead_Ninit_Nis_433
              else
                if n < 235 then
                  if n < 234 then
                    .Lookahead_act lookahead_Ninit_Nis_432
                  else
                    .Lookahead_act lookahead_Ninit_Nis_431
                else
                  if n < 236 then
                    .Lookahead_act lookahead_Ninit_Nis_430
                  else
                    if n < 237 then
                      .Lookahead_act lookahead_Ninit_Nis_429
                    else
                      .Lookahead_act lookahead_Ninit_Nis_428
            else
              if n < 243 then
                if n < 240 then
                  if n < 239 then
                    .Lookahead_act lookahead_Ninit_Nis_427
                  else
                    .Default_reduce_act .Prod'init_declarator_list'0
                else
                  if n < 241 then
                    .Default_reduce_act .Prod'init_declarator'1
                  else
                    if n < 242 then
                      .Lookahead_act lookahead_Ninit_Nis_424
                    else
                      .Lookahead_act lookahead_Ninit_Nis_423
              else
                if n < 246 then
                  if n < 244 then
                    .Default_reduce_act .Prod'init_declarator_list'1
                  else
                    if n < 245 then
                      .Lookahead_act lookahead_Ninit_Nis_421
                    else
                      .Default_reduce_act .Prod'declaration'0
                else
                  if n < 247 then
                    .Lookahead_act lookahead_Ninit_Nis_419
                  else
                    if n < 248 then
                      .Default_reduce_act .Prod'declaration'1
                    else
                      .Lookahead_act lookahead_Ninit_Nis_417
      else
        if n < 290 then
          if n < 269 then
            if n < 259 then
              if n < 254 then
                if n < 251 then
                  if n < 250 then
                    .Default_reduce_act .Prod'translation_unit'1
                  else
                    .Default_reduce_act .Prod'external_declaration'0
                else
                  if n < 252 then
                    .Default_reduce_act .Prod'declaration'2
                  else
                    if n < 253 then
                      .Default_reduce_act .Prod'translation_unit_file'0
                    else
                      .Default_reduce_act .Prod'translation_unit'2
              else
                if n < 256 then
                  if n < 255 then
                    .Lookahead_act lookahead_Ninit_Nis_411
                  else
                    .Default_reduce_act .Prod'translation_unit_file'1
                else
                  if n < 257 then
                    .Default_reduce_act .Prod'external_declaration'2
                  else
                    if n < 258 then
                      .Default_reduce_act .Prod'translation_unit'3
                    else
                      .Default_reduce_act .Prod'static_assert_declaration'0
            else
              if n < 264 then
                if n < 261 then
                  if n < 260 then
                    .Lookahead_act lookahead_Ninit_Nis_405
                  else
                    .Lookahead_act lookahead_Ninit_Nis_404
                else
                  if n < 262 then
                    .Lookahead_act lookahead_Ninit_Nis_403
                  else
                    if n < 263 then
                      .Lookahead_act lookahead_Ninit_Nis_402
                    else
                      .Default_reduce_act .Prod'unary_expression'4
              else
                if n < 266 then
                  if n < 265 then
                    .Lookahead_act lookahead_Ninit_Nis_400
                  else
                    .Lookahead_act lookahead_Ninit_Nis_399
                else
                  if n < 267 then
                    .Default_reduce_act .Prod'attribute_specifier'1
                  else
                    if n < 268 then
                      .Lookahead_act lookahead_Ninit_Nis_397
                    else
                      .Default_reduce_act .Prod'cast_expression'1
          else
            if n < 279 then
              if n < 274 then
                if n < 271 then
                  if n < 270 then
                    .Lookahead_act lookahead_Ninit_Nis_395
                  else
                    .Lookahead_act lookahead_Ninit_Nis_394
                else
                  if n < 272 then
                    .Default_reduce_act .Prod'unary_expression'1
                  else
                    if n < 273 then
                      .Default_reduce_act .Prod'primary_expression'3
                    else
                      .Lookahead_act lookahead_Ninit_Nis_391
              else
                if n < 276 then
                  if n < 275 then
                    .Default_reduce_act .Prod'postfix_expression'10
                  else
                    .Lookahead_act lookahead_Ninit_Nis_389
                else
                  if n < 277 then
                    .Default_reduce_act .Prod'postfix_expression'9
                  else
                    if n < 278 then
                      .Lookahead_act lookahead_Ninit_Nis_387
                    else
                      .Default_reduce_act .Prod'initializer_list'1
            else
              if n < 284 then
                if n < 281 then
                  if n < 280 then
                    .Default_reduce_act .Prod'initializer_list'0
                  else
                    .Lookahead_act lookahead_Ninit_Nis_384
                else
                  if n < 282 then
                    .Default_reduce_act .Prod'initializer_list'3
                  else
                    if n < 283 then
                      .Default_reduce_act .Prod'c_initializer'0
                    else
                      .Default_reduce_act .Prod'initializer_list'2
              else
                if n < 287 then
                  if n < 285 then
                    .Lookahead_act lookahead_Ninit_Nis_380
                  else
                    if n < 286 then
                      .Default_reduce_act .Prod'designation'0
                    else
                      .Lookahead_act lookahead_Ninit_Nis_378
                else
                  if n < 288 then
                    .Default_reduce_act .Prod'c_initializer'2
                  else
                    if n < 289 then
                      .Lookahead_act lookahead_Ninit_Nis_376
                    else
                      .Default_reduce_act .Prod'c_initializer'1
        else
          if n < 311 then
            if n < 300 then
              if n < 295 then
                if n < 292 then
                  if n < 291 then
                    .Lookahead_act lookahead_Ninit_Nis_374
                  else
                    .Lookahead_act lookahead_Ninit_Nis_373
                else
                  if n < 293 then
                    .Lookahead_act lookahead_Ninit_Nis_372
                  else
                    if n < 294 then
                      .Lookahead_act lookahead_Ninit_Nis_371
                    else
                      .Lookahead_act lookahead_Ninit_Nis_370
              else
                if n < 297 then
                  if n < 296 then
                    .Default_reduce_act .Prod'generic_assoc_list'1
                  else
                    .Lookahead_act lookahead_Ninit_Nis_368
                else
                  if n < 298 then
                    .Default_reduce_act .Prod'generic_selection'0
                  else
                    if n < 299 then
                      .Lookahead_act lookahead_Ninit_Nis_366
                    else
                      .Default_reduce_act .Prod'generic_assoc_list'0
            else
              if n < 305 then
                if n < 302 then
                  if n < 301 then
                    .Default_reduce_act .Prod'generic_association'0
                  else
                    .Lookahead_act lookahead_Ninit_Nis_363
                else
                  if n < 303 then
                    .Lookahead_act lookahead_Ninit_Nis_362
                  else
                    if n < 304 then
                      .Default_reduce_act .Prod'generic_association'1
                    else
                      .Lookahead_act lookahead_Ninit_Nis_360
              else
                if n < 308 then
                  if n < 306 then
                    .Lookahead_act lookahead_Ninit_Nis_359
                  else
                    if n < 307 then
                      .Lookahead_act lookahead_Ninit_Nis_358
                    else
                      .Lookahead_act lookahead_Ninit_Nis_357
                else
                  if n < 309 then
                    .Default_reduce_act .Prod'unary_expression'2
                  else
                    if n < 310 then
                      .Default_reduce_act .Prod'postfix_expression'4
                    else
                      .Lookahead_act lookahead_Ninit_Nis_354
          else
            if n < 321 then
              if n < 316 then
                if n < 313 then
                  if n < 312 then
                    .Lookahead_act lookahead_Ninit_Nis_353
                  else
                    .Lookahead_act lookahead_Ninit_Nis_352
                else
                  if n < 314 then
                    .Default_reduce_act .Prod'designator_list'0
                  else
                    if n < 315 then
                      .Default_reduce_act .Prod'designator_list'1
                    else
                      .Default_reduce_act .Prod'postfix_expression'11
              else
                if n < 318 then
                  if n < 317 then
                    .Lookahead_act lookahead_Ninit_Nis_348
                  else
                    .Default_reduce_act .Prod'designator'1
                else
                  if n < 319 then
                    .Lookahead_act lookahead_Ninit_Nis_346
                  else
                    if n < 320 then
                      .Default_reduce_act .Prod'designator'0
                    else
                      .Lookahead_act lookahead_Ninit_Nis_344
            else
              if n < 326 then
                if n < 323 then
                  if n < 322 then
                    .Lookahead_act lookahead_Ninit_Nis_343
                  else
                    .Default_reduce_act .Prod'postfix_expression'12
                else
                  if n < 324 then
                    .Lookahead_act lookahead_Ninit_Nis_341
                  else
                    if n < 325 then
                      .Lookahead_act lookahead_Ninit_Nis_340
                    else
                      .Lookahead_act lookahead_Ninit_Nis_339
              else
                if n < 329 then
                  if n < 327 then
                    .Default_reduce_act .Prod'enum_specifier'3
                  else
                    if n < 328 then
                      .Lookahead_act lookahead_Ninit_Nis_337
                    else
                      .Default_reduce_act .Prod'enum_specifier'1
                else
                  if n < 330 then
                    .Lookahead_act lookahead_Ninit_Nis_335
                  else
                    if n < 331 then
                      .Lookahead_act lookahead_Ninit_Nis_334
                    else
                      .Default_reduce_act .Prod'enumerator_list'0
  else
    if n < 498 then
      if n < 415 then
        if n < 373 then
          if n < 352 then
            if n < 342 then
              if n < 337 then
                if n < 334 then
                  if n < 333 then
                    .Default_reduce_act .Prod'enumerator'1
                  else
                    .Lookahead_act lookahead_Ninit_Nis_331
                else
                  if n < 335 then
                    .Lookahead_act lookahead_Ninit_Nis_330
                  else
                    if n < 336 then
                      .Default_reduce_act .Prod'enumerator_list'1
                    else
                      .Default_reduce_act .Prod'enum_specifier'2
              else
                if n < 339 then
                  if n < 338 then
                    .Lookahead_act lookahead_Ninit_Nis_327
                  else
                    .Default_reduce_act .Prod'enum_specifier'0
                else
                  if n < 340 then
                    .Lookahead_act lookahead_Ninit_Nis_325
                  else
                    if n < 341 then
                      .Default_reduce_act .Prod'enumeration_constant'0
                    else
                      .Lookahead_act lookahead_Ninit_Nis_323
            else
              if n < 347 then
                if n < 344 then
                  if n < 343 then
                    .Lookahead_act lookahead_Ninit_Nis_322
                  else
                    .Lookahead_act lookahead_Ninit_Nis_321
                else
                  if n < 345 then
                    .Default_reduce_act .Prod'gcc_attribute_list'0
                  else
                    if n < 346 then
                      .Default_reduce_act .Prod'gcc_attribute_list'1
                    else
                      .Lookahead_act lookahead_Ninit_Nis_318
              else
                if n < 349 then
                  if n < 348 then
                    .Default_reduce_act .Prod'attribute_specifier'0
                  else
                    .Lookahead_act lookahead_Ninit_Nis_316
                else
                  if n < 350 then
                    .Lookahead_act lookahead_Ninit_Nis_315
                  else
                    if n < 351 then
                      .Default_reduce_act .Prod'gcc_attribute'3
                    else
                      .Lookahead_act lookahead_Ninit_Nis_313
          else
            if n < 362 then
              if n < 357 then
                if n < 354 then
                  if n < 353 then
                    .Default_reduce_act .Prod'unary_expression'6
                  else
                    .Lookahead_act lookahead_Ninit_Nis_311
                else
                  if n < 355 then
                    .Default_reduce_act .Prod'attribute_specifier'2
                  else
                    if n < 356 then
                      .Lookahead_act lookahead_Ninit_Nis_309
                    else
                      .Default_reduce_act .Prod'type_name'1
              else
                if n < 359 then
                  if n < 358 then
                    .Lookahead_act lookahead_Ninit_Nis_307
                  else
                    .Lookahead_act lookahead_Ninit_Nis_306
                else
                  if n < 360 then
                    .Lookahead_act lookahead_Ninit_Nis_305
                  else
                    if n < 361 then
                      .Default_reduce_act .Prod'attribute_specifier'3
                    else
                      .Lookahead_act lookahead_Ninit_Nis_303
            else
              if n < 367 then
                if n < 364 then
                  if n < 363 then
                    .Default_reduce_act .Prod'specifier_qualifier_list'0
                  else
                    .Default_reduce_act .Prod'specifier_qualifier_list'2
                else
                  if n < 365 then
                    .Default_reduce_act .Prod'struct_or_union_specifier'1
                  else
                    if n < 366 then
                      .Lookahead_act lookahead_Ninit_Nis_299
                    else
                      .Default_reduce_act .Prod'struct_declaration_list'0
              else
                if n < 370 then
                  if n < 368 then
                    .Default_reduce_act .Prod'struct_declarator_list'0
                  else
                    if n < 369 then
                      .Default_reduce_act .Prod'struct_declarator'1
                    else
                      .Lookahead_act lookahead_Ninit_Nis_295
                else
                  if n < 371 then
                    .Lookahead_act lookahead_Ninit_Nis_294
                  else
                    if n < 372 then
                      .Default_reduce_act .Prod'struct_declarator_list'1
                    else
                      .Lookahead_act lookahead_Ninit_Nis_292
        else
          if n < 394 then
            if n < 383 then
              if n < 378 then
                if n < 375 then
                  if n < 374 then
                    .Default_reduce_act .Prod'struct_declaration'0
                  else
                    .Lookahead_act lookahead_Ninit_Nis_290
                else
                  if n < 376 then
                    .Default_reduce_act .Prod'constant_expression'0
                  else
                    if n < 377 then
                      .Default_reduce_act .Prod'struct_declarator'2
                    else
                      .Lookahead_act lookahead_Ninit_Nis_287
              else
                if n < 380 then
                  if n < 379 then
                    .Default_reduce_act .Prod'identifier_list'1
                  else
                    .Lookahead_act lookahead_Ninit_Nis_285
                else
                  if n < 381 then
                    .Default_reduce_act .Prod'direct_declarator'11
                  else
                    if n < 382 then
                      .Lookahead_act lookahead_Ninit_Nis_283
                    else
                      .Default_reduce_act .Prod'parameter_declaration'1
            else
              if n < 388 then
                if n < 385 then
                  if n < 384 then
                    .Default_reduce_act .Prod'parameter_declaration'0
                  else
                    .Default_reduce_act .Prod'direct_abstract_declarator'0
                else
                  if n < 386 then
                    .Lookahead_act lookahead_Ninit_Nis_279
                  else
                    if n < 387 then
                      .Default_reduce_act .Prod'direct_declarator'1
                    else
                      .Lookahead_act lookahead_Ninit_Nis_277
              else
                if n < 391 then
                  if n < 389 then
                    .Default_reduce_act .Prod'attribute_specifier_list'1
                  else
                    if n < 390 then
                      .Lookahead_act lookahead_Ninit_Nis_275
                    else
                      .Default_reduce_act .Prod'declarator'0
                else
                  if n < 392 then
                    .Lookahead_act lookahead_Ninit_Nis_273
                  else
                    if n < 393 then
                      .Lookahead_act lookahead_Ninit_Nis_272
                    else
                      .Default_reduce_act .Prod'direct_declarator'3
          else
            if n < 404 then
              if n < 399 then
                if n < 396 then
                  if n < 395 then
                    .Lookahead_act lookahead_Ninit_Nis_270
                  else
                    .Default_reduce_act .Prod'direct_declarator'2
                else
                  if n < 397 then
                    .Lookahead_act lookahead_Ninit_Nis_268
                  else
                    if n < 398 then
                      .Default_reduce_act .Prod'direct_declarator'4
                    else
                      .Default_reduce_act .Prod'direct_declarator'8
              else
                if n < 401 then
                  if n < 400 then
                    .Lookahead_act lookahead_Ninit_Nis_265
                  else
                    .Lookahead_act lookahead_Ninit_Nis_264
                else
                  if n < 402 then
                    .Lookahead_act lookahead_Ninit_Nis_263
                  else
                    if n < 403 then
                      .Default_reduce_act .Prod'direct_declarator'5
                    else
                      .Default_reduce_act .Prod'direct_declarator'7
            else
              if n < 409 then
                if n < 406 then
                  if n < 405 then
                    .Lookahead_act lookahead_Ninit_Nis_260
                  else
                    .Default_reduce_act .Prod'direct_declarator'6
                else
                  if n < 407 then
                    .Lookahead_act lookahead_Ninit_Nis_258
                  else
                    if n < 408 then
                      .Lookahead_act lookahead_Ninit_Nis_257
                    else
                      .Lookahead_act lookahead_Ninit_Nis_256
              else
                if n < 412 then
                  if n < 410 then
                    .Lookahead_act lookahead_Ninit_Nis_255
                  else
                    if n < 411 then
                      .Lookahead_act lookahead_Ninit_Nis_254
                    else
                      .Default_reduce_act .Prod'direct_abstract_declarator'16
                else
                  if n < 413 then
                    .Lookahead_act lookahead_Ninit_Nis_252
                  else
                    if n < 414 then
                      .Default_reduce_act .Prod'direct_abstract_declarator'3
                    else
                      .Lookahead_act lookahead_Ninit_Nis_250
      else
        if n < 456 then
          if n < 435 then
            if n < 425 then
              if n < 420 then
                if n < 417 then
                  if n < 416 then
                    .Default_reduce_act .Prod'direct_abstract_declarator'1
                  else
                    .Lookahead_act lookahead_Ninit_Nis_248
                else
                  if n < 418 then
                    .Default_reduce_act .Prod'direct_abstract_declarator'5
                  else
                    if n < 419 then
                      .Default_reduce_act .Prod'direct_abstract_declarator'13
                    else
                      .Lookahead_act lookahead_Ninit_Nis_245
              else
                if n < 422 then
                  if n < 421 then
                    .Lookahead_act lookahead_Ninit_Nis_244
                  else
                    .Lookahead_act lookahead_Ninit_Nis_243
                else
                  if n < 423 then
                    .Default_reduce_act .Prod'direct_abstract_declarator'7
                  else
                    if n < 424 then
                      .Default_reduce_act .Prod'direct_abstract_declarator'11
                    else
                      .Lookahead_act lookahead_Ninit_Nis_240
            else
              if n < 430 then
                if n < 427 then
                  if n < 426 then
                    .Default_reduce_act .Prod'direct_abstract_declarator'9
                  else
                    .Lookahead_act lookahead_Ninit_Nis_238
                else
                  if n < 428 then
                    .Lookahead_act lookahead_Ninit_Nis_237
                  else
                    if n < 429 then
                      .Lookahead_act lookahead_Ninit_Nis_236
                    else
                      .Lookahead_act lookahead_Ninit_Nis_235
              else
                if n < 432 then
                  if n < 431 then
                    .Default_reduce_act .Prod'parameter_list'0
                  else
                    .Default_reduce_act .Prod'direct_abstract_declarator'15
                else
                  if n < 433 then
                    .Lookahead_act lookahead_Ninit_Nis_232
                  else
                    if n < 434 then
                      .Default_reduce_act .Prod'direct_abstract_declarator'17
                    else
                      .Lookahead_act lookahead_Ninit_Nis_230
          else
            if n < 445 then
              if n < 440 then
                if n < 437 then
                  if n < 436 then
                    .Lookahead_act lookahead_Ninit_Nis_229
                  else
                    .Lookahead_act lookahead_Ninit_Nis_228
                else
                  if n < 438 then
                    .Default_reduce_act .Prod'direct_abstract_declarator'4
                  else
                    if n < 439 then
                      .Lookahead_act lookahead_Ninit_Nis_226
                    else
                      .Default_reduce_act .Prod'direct_abstract_declarator'2
              else
                if n < 442 then
                  if n < 441 then
                    .Lookahead_act lookahead_Ninit_Nis_224
                  else
                    .Default_reduce_act .Prod'direct_abstract_declarator'6
                else
                  if n < 443 then
                    .Default_reduce_act .Prod'direct_abstract_declarator'14
                  else
                    if n < 444 then
                      .Lookahead_act lookahead_Ninit_Nis_221
                    else
                      .Lookahead_act lookahead_Ninit_Nis_220
            else
              if n < 450 then
                if n < 447 then
                  if n < 446 then
                    .Lookahead_act lookahead_Ninit_Nis_219
                  else
                    .Default_reduce_act .Prod'direct_abstract_declarator'8
                else
                  if n < 448 then
                    .Default_reduce_act .Prod'direct_abstract_declarator'12
                  else
                    if n < 449 then
                      .Lookahead_act lookahead_Ninit_Nis_216
                    else
                      .Default_reduce_act .Prod'direct_abstract_declarator'10
              else
                if n < 453 then
                  if n < 451 then
                    .Lookahead_act lookahead_Ninit_Nis_214
                  else
                    if n < 452 then
                      .Lookahead_act lookahead_Ninit_Nis_213
                    else
                      .Lookahead_act lookahead_Ninit_Nis_212
                else
                  if n < 454 then
                    .Lookahead_act lookahead_Ninit_Nis_211
                  else
                    if n < 455 then
                      .Default_reduce_act .Prod'direct_abstract_declarator'18
                    else
                      .Lookahead_act lookahead_Ninit_Nis_209
        else
          if n < 477 then
            if n < 466 then
              if n < 461 then
                if n < 458 then
                  if n < 457 then
                    .Lookahead_act lookahead_Ninit_Nis_208
                  else
                    .Default_reduce_act .Prod'parameter_list'1
                else
                  if n < 459 then
                    .Default_reduce_act .Prod'parameter_type_list'1
                  else
                    if n < 460 then
                      .Lookahead_act lookahead_Ninit_Nis_205
                    else
                      .Lookahead_act lookahead_Ninit_Nis_204
              else
                if n < 463 then
                  if n < 462 then
                    .Default_reduce_act .Prod'direct_declarator'9
                  else
                    .Lookahead_act lookahead_Ninit_Nis_202
                else
                  if n < 464 then
                    .Default_reduce_act .Prod'declaration_specifiers'2
                  else
                    if n < 465 then
                      .Default_reduce_act .Prod'declaration_specifiers'0
                    else
                      .Default_reduce_act .Prod'declaration_specifiers'3
            else
              if n < 471 then
                if n < 468 then
                  if n < 467 then
                    .Lookahead_act lookahead_Ninit_Nis_198
                  else
                    .Default_reduce_act .Prod'declaration_specifiers'4
                else
                  if n < 469 then
                    .Lookahead_act lookahead_Ninit_Nis_196
                  else
                    if n < 470 then
                      .Lookahead_act lookahead_Ninit_Nis_195
                    else
                      .Lookahead_act lookahead_Ninit_Nis_194
              else
                if n < 474 then
                  if n < 472 then
                    .Default_reduce_act .Prod'declaration_specifiers'1
                  else
                    if n < 473 then
                      .Default_reduce_act .Prod'declaration_specifiers_typespec_opt'1
                    else
                      .Default_reduce_act .Prod'declaration_specifiers_typespec_opt'2
                else
                  if n < 475 then
                    .Default_reduce_act .Prod'declaration_specifiers_typespec_opt'0
                  else
                    if n < 476 then
                      .Default_reduce_act .Prod'declaration_specifiers_typespec_opt'3
                    else
                      .Default_reduce_act .Prod'type_specifier'12
          else
            if n < 487 then
              if n < 482 then
                if n < 479 then
                  if n < 478 then
                    .Lookahead_act lookahead_Ninit_Nis_187
                  else
                    .Lookahead_act lookahead_Ninit_Nis_186
                else
                  if n < 480 then
                    .Lookahead_act lookahead_Ninit_Nis_185
                  else
                    if n < 481 then
                      .Lookahead_act lookahead_Ninit_Nis_184
                    else
                      .Lookahead_act lookahead_Ninit_Nis_183
              else
                if n < 484 then
                  if n < 483 then
                    .Default_reduce_act .Prod'storage_class_specifier'3
                  else
                    .Default_reduce_act .Prod'storage_class_specifier'1
                else
                  if n < 485 then
                    .Default_reduce_act .Prod'function_specifier'0
                  else
                    if n < 486 then
                      .Default_reduce_act .Prod'function_specifier'1
                    else
                      .Default_reduce_act .Prod'storage_class_specifier'4
            else
              if n < 492 then
                if n < 489 then
                  if n < 488 then
                    .Default_reduce_act .Prod'direct_declarator'10
                  else
                    .Default_reduce_act .Prod'storage_class_specifier'2
                else
                  if n < 490 then
                    .Default_reduce_act .Prod'identifier_list'0
                  else
                    if n < 491 then
                      .Lookahead_act lookahead_Ninit_Nis_174
                    else
                      .Lookahead_act lookahead_Ninit_Nis_173
              else
                if n < 495 then
                  if n < 493 then
                    .Lookahead_act lookahead_Ninit_Nis_172
                  else
                    if n < 494 then
                      .Lookahead_act lookahead_Ninit_Nis_171
                    else
                      .Default_reduce_act .Prod'struct_declaration'1
                else
                  if n < 496 then
                    .Default_reduce_act .Prod'pointer'2
                  else
                    if n < 497 then
                      .Default_reduce_act .Prod'type_qualifier_list'0
                    else
                      .Default_reduce_act .Prod'type_qualifier'1
    else
      if n < 581 then
        if n < 539 then
          if n < 518 then
            if n < 508 then
              if n < 503 then
                if n < 500 then
                  if n < 499 then
                    .Default_reduce_act .Prod'pointer'3
                  else
                    .Default_reduce_act .Prod'type_qualifier_list'1
                else
                  if n < 501 then
                    .Lookahead_act lookahead_Ninit_Nis_164
                  else
                    if n < 502 then
                      .Lookahead_act lookahead_Ninit_Nis_163
                    else
                      .Default_reduce_act .Prod'direct_declarator'0
              else
                if n < 505 then
                  if n < 504 then
                    .Lookahead_act lookahead_Ninit_Nis_161
                  else
                    .Default_reduce_act .Prod'struct_declaration'2
                else
                  if n < 506 then
                    .Default_reduce_act .Prod'struct_declaration_list'1
                  else
                    if n < 507 then
                      .Default_reduce_act .Prod'struct_or_union_specifier'0
                    else
                      .Lookahead_act lookahead_Ninit_Nis_157
            else
              if n < 513 then
                if n < 510 then
                  if n < 509 then
                    .Default_reduce_act .Prod'struct_declaration_list'0
                  else
                    .Lookahead_act lookahead_Ninit_Nis_155
                else
                  if n < 511 then
                    .Lookahead_act lookahead_Ninit_Nis_154
                  else
                    if n < 512 then
                      .Lookahead_act lookahead_Ninit_Nis_153
                    else
                      .Default_reduce_act .Prod'type_specifier'11
              else
                if n < 515 then
                  if n < 514 then
                    .Lookahead_act lookahead_Ninit_Nis_151
                  else
                    .Default_reduce_act .Prod'type_qualifier'0
                else
                  if n < 516 then
                    .Lookahead_act lookahead_Ninit_Nis_149
                  else
                    if n < 517 then
                      .Default_reduce_act .Prod'unary_expression'3
                    else
                      .Default_reduce_act .Prod'postfix_expression'8
          else
            if n < 528 then
              if n < 523 then
                if n < 520 then
                  if n < 519 then
                    .Default_reduce_act .Prod'postfix_expression'5
                  else
                    .Lookahead_act lookahead_Ninit_Nis_145
                else
                  if n < 521 then
                    .Default_reduce_act .Prod'postfix_expression'7
                  else
                    if n < 522 then
                      .Default_reduce_act .Prod'postfix_expression'1
                    else
                      .Lookahead_act lookahead_Ninit_Nis_142
              else
                if n < 525 then
                  if n < 524 then
                    .Lookahead_act lookahead_Ninit_Nis_141
                  else
                    .Default_reduce_act .Prod'argument_expression_list'1
                else
                  if n < 526 then
                    .Lookahead_act lookahead_Ninit_Nis_139
                  else
                    if n < 527 then
                      .Default_reduce_act .Prod'postfix_expression'2
                    else
                      .Lookahead_act lookahead_Ninit_Nis_137
            else
              if n < 533 then
                if n < 530 then
                  if n < 529 then
                    .Default_reduce_act .Prod'argument_expression_list'0
                  else
                    .Default_reduce_act .Prod'assignment_expression'1
                else
                  if n < 531 then
                    .Lookahead_act lookahead_Ninit_Nis_134
                  else
                    if n < 532 then
                      .Lookahead_act lookahead_Ninit_Nis_133
                    else
                      .Default_reduce_act .Prod'expression'0
              else
                if n < 536 then
                  if n < 534 then
                    .Default_reduce_act .Prod'conditional_expression'1
                  else
                    if n < 535 then
                      .Lookahead_act lookahead_Ninit_Nis_130
                    else
                      .Default_reduce_act .Prod'expression'1
                else
                  if n < 537 then
                    .Default_reduce_act .Prod'assignment_expression'0
                  else
                    if n < 538 then
                      .Lookahead_act lookahead_Ninit_Nis_127
                    else
                      .Lookahead_act lookahead_Ninit_Nis_126
        else
          if n < 560 then
            if n < 549 then
              if n < 544 then
                if n < 541 then
                  if n < 540 then
                    .Lookahead_act lookahead_Ninit_Nis_125
                  else
                    .Lookahead_act lookahead_Ninit_Nis_124
                else
                  if n < 542 then
                    .Lookahead_act lookahead_Ninit_Nis_123
                  else
                    if n < 543 then
                      .Lookahead_act lookahead_Ninit_Nis_122
                    else
                      .Lookahead_act lookahead_Ninit_Nis_121
              else
                if n < 546 then
                  if n < 545 then
                    .Lookahead_act lookahead_Ninit_Nis_120
                  else
                    .Lookahead_act lookahead_Ninit_Nis_119
                else
                  if n < 547 then
                    .Lookahead_act lookahead_Ninit_Nis_118
                  else
                    if n < 548 then
                      .Lookahead_act lookahead_Ninit_Nis_117
                    else
                      .Lookahead_act lookahead_Ninit_Nis_116
            else
              if n < 554 then
                if n < 551 then
                  if n < 550 then
                    .Lookahead_act lookahead_Ninit_Nis_115
                  else
                    .Lookahead_act lookahead_Ninit_Nis_114
                else
                  if n < 552 then
                    .Lookahead_act lookahead_Ninit_Nis_113
                  else
                    if n < 553 then
                      .Lookahead_act lookahead_Ninit_Nis_112
                    else
                      .Lookahead_act lookahead_Ninit_Nis_111
              else
                if n < 557 then
                  if n < 555 then
                    .Lookahead_act lookahead_Ninit_Nis_110
                  else
                    if n < 556 then
                      .Lookahead_act lookahead_Ninit_Nis_109
                    else
                      .Lookahead_act lookahead_Ninit_Nis_108
                else
                  if n < 558 then
                    .Lookahead_act lookahead_Ninit_Nis_107
                  else
                    if n < 559 then
                      .Lookahead_act lookahead_Ninit_Nis_106
                    else
                      .Lookahead_act lookahead_Ninit_Nis_105
          else
            if n < 570 then
              if n < 565 then
                if n < 562 then
                  if n < 561 then
                    .Lookahead_act lookahead_Ninit_Nis_104
                  else
                    .Lookahead_act lookahead_Ninit_Nis_103
                else
                  if n < 563 then
                    .Lookahead_act lookahead_Ninit_Nis_102
                  else
                    if n < 564 then
                      .Lookahead_act lookahead_Ninit_Nis_101
                    else
                      .Lookahead_act lookahead_Ninit_Nis_100
              else
                if n < 567 then
                  if n < 566 then
                    .Lookahead_act lookahead_Ninit_Nis_99
                  else
                    .Lookahead_act lookahead_Ninit_Nis_98
                else
                  if n < 568 then
                    .Lookahead_act lookahead_Ninit_Nis_97
                  else
                    if n < 569 then
                      .Lookahead_act lookahead_Ninit_Nis_96
                    else
                      .Lookahead_act lookahead_Ninit_Nis_95
            else
              if n < 575 then
                if n < 572 then
                  if n < 571 then
                    .Lookahead_act lookahead_Ninit_Nis_94
                  else
                    .Lookahead_act lookahead_Ninit_Nis_93
                else
                  if n < 573 then
                    .Lookahead_act lookahead_Ninit_Nis_92
                  else
                    if n < 574 then
                      .Lookahead_act lookahead_Ninit_Nis_91
                    else
                      .Lookahead_act lookahead_Ninit_Nis_90
              else
                if n < 578 then
                  if n < 576 then
                    .Default_reduce_act .Prod'multiplicative_expression'0
                  else
                    if n < 577 then
                      .Default_reduce_act .Prod'multiplicative_expression'3
                    else
                      .Lookahead_act lookahead_Ninit_Nis_87
                else
                  if n < 579 then
                    .Default_reduce_act .Prod'multiplicative_expression'2
                  else
                    if n < 580 then
                      .Lookahead_act lookahead_Ninit_Nis_85
                    else
                      .Default_reduce_act .Prod'multiplicative_expression'1
      else
        if n < 622 then
          if n < 601 then
            if n < 591 then
              if n < 586 then
                if n < 583 then
                  if n < 582 then
                    .Default_reduce_act .Prod'primary_expression'4
                  else
                    .Lookahead_act lookahead_Ninit_Nis_82
                else
                  if n < 584 then
                    .Lookahead_act lookahead_Ninit_Nis_81
                  else
                    if n < 585 then
                      .Lookahead_act lookahead_Ninit_Nis_80
                    else
                      .Lookahead_act lookahead_Ninit_Nis_79
              else
                if n < 588 then
                  if n < 587 then
                    .Lookahead_act lookahead_Ninit_Nis_78
                  else
                    .Default_reduce_act .Prod'assignment_operator'4
                else
                  if n < 589 then
                    .Default_reduce_act .Prod'assignment_operator'10
                  else
                    if n < 590 then
                      .Default_reduce_act .Prod'assignment_operator'2
                    else
                      .Default_reduce_act .Prod'assignment_operator'0
            else
              if n < 596 then
                if n < 593 then
                  if n < 592 then
                    .Default_reduce_act .Prod'assignment_operator'6
                  else
                    .Default_reduce_act .Prod'assignment_operator'3
                else
                  if n < 594 then
                    .Default_reduce_act .Prod'assignment_operator'1
                  else
                    if n < 595 then
                      .Default_reduce_act .Prod'assignment_operator'9
                    else
                      .Default_reduce_act .Prod'assignment_operator'7
              else
                if n < 598 then
                  if n < 597 then
                    .Default_reduce_act .Prod'assignment_operator'5
                  else
                    .Default_reduce_act .Prod'assignment_operator'8
                else
                  if n < 599 then
                    .Lookahead_act lookahead_Ninit_Nis_66
                  else
                    if n < 600 then
                      .Default_reduce_act .Prod'postfix_expression'3
                    else
                      .Lookahead_act lookahead_Ninit_Nis_64
          else
            if n < 611 then
              if n < 606 then
                if n < 603 then
                  if n < 602 then
                    .Default_reduce_act .Prod'postfix_expression'6
                  else
                    .Lookahead_act lookahead_Ninit_Nis_62
                else
                  if n < 604 then
                    .Lookahead_act lookahead_Ninit_Nis_61
                  else
                    if n < 605 then
                      .Default_reduce_act .Prod'postfix_expression'0
                    else
                      .Default_reduce_act .Prod'cast_expression'0
              else
                if n < 608 then
                  if n < 607 then
                    .Lookahead_act lookahead_Ninit_Nis_58
                  else
                    .Lookahead_act lookahead_Ninit_Nis_57
                else
                  if n < 609 then
                    .Lookahead_act lookahead_Ninit_Nis_56
                  else
                    if n < 610 then
                      .Default_reduce_act .Prod'type_specifier'1
                    else
                      .Default_reduce_act .Prod'type_qualifier_noattr'0
            else
              if n < 616 then
                if n < 613 then
                  if n < 612 then
                    .Default_reduce_act .Prod'type_specifier'7
                  else
                    .Lookahead_act lookahead_Ninit_Nis_52
                else
                  if n < 614 then
                    .Lookahead_act lookahead_Ninit_Nis_51
                  else
                    if n < 615 then
                      .Default_reduce_act .Prod'unary_operator'0
                    else
                      .Default_reduce_act .Prod'unary_operator'5
              else
                if n < 619 then
                  if n < 617 then
                    .Default_reduce_act .Prod'gcc_attribute'2
                  else
                    if n < 618 then
                      .Lookahead_act lookahead_Ninit_Nis_47
                    else
                      .Lookahead_act lookahead_Ninit_Nis_46
                else
                  if n < 620 then
                    .Default_reduce_act .Prod'gcc_attribute_word'1
                  else
                    if n < 621 then
                      .Default_reduce_act .Prod'gcc_attribute_word'0
                    else
                      .Default_reduce_act .Prod'gcc_attribute_word'2
        else
          if n < 643 then
            if n < 632 then
              if n < 627 then
                if n < 624 then
                  if n < 623 then
                    .Lookahead_act lookahead_Ninit_Nis_42
                  else
                    .Lookahead_act lookahead_Ninit_Nis_41
                else
                  if n < 625 then
                    .Lookahead_act lookahead_Ninit_Nis_40
                  else
                    if n < 626 then
                      .Lookahead_act lookahead_Ninit_Nis_39
                    else
                      .Default_reduce_act .Prod'type_specifier'5
              else
                if n < 629 then
                  if n < 628 then
                    .Default_reduce_act .Prod'type_specifier'6
                  else
                    .Lookahead_act lookahead_Ninit_Nis_36
                else
                  if n < 630 then
                    .Lookahead_act lookahead_Ninit_Nis_35
                  else
                    if n < 631 then
                      .Lookahead_act lookahead_Ninit_Nis_34
                    else
                      .Lookahead_act lookahead_Ninit_Nis_33
            else
              if n < 637 then
                if n < 634 then
                  if n < 633 then
                    .Default_reduce_act .Prod'primary_expression'1
                  else
                    .Lookahead_act lookahead_Ninit_Nis_31
                else
                  if n < 635 then
                    .Lookahead_act lookahead_Ninit_Nis_30
                  else
                    if n < 636 then
                      .Lookahead_act lookahead_Ninit_Nis_29
                    else
                      .Lookahead_act lookahead_Ninit_Nis_28
              else
                if n < 640 then
                  if n < 638 then
                    .Lookahead_act lookahead_Ninit_Nis_27
                  else
                    if n < 639 then
                      .Default_reduce_act .Prod'type_specifier'3
                    else
                      .Default_reduce_act .Prod'type_specifier'4
                else
                  if n < 641 then
                    .Lookahead_act lookahead_Ninit_Nis_24
                  else
                    if n < 642 then
                      .Lookahead_act lookahead_Ninit_Nis_23
                    else
                      .Lookahead_act lookahead_Ninit_Nis_22
          else
            if n < 653 then
              if n < 648 then
                if n < 645 then
                  if n < 644 then
                    .Default_reduce_act .Prod'type_qualifier_noattr'1
                  else
                    .Default_reduce_act .Prod'type_specifier'2
                else
                  if n < 646 then
                    .Default_reduce_act .Prod'type_specifier'8
                  else
                    if n < 647 then
                      .Lookahead_act lookahead_Ninit_Nis_18
                    else
                      .Default_reduce_act .Prod'unary_operator'3
              else
                if n < 650 then
                  if n < 649 then
                    .Default_reduce_act .Prod'unary_operator'2
                  else
                    .Lookahead_act lookahead_Ninit_Nis_15
                else
                  if n < 651 then
                    .Default_reduce_act .Prod'unary_operator'1
                  else
                    if n < 652 then
                      .Default_reduce_act .Prod'primary_expression'2
                    else
                      .Default_reduce_act .Prod'unary_operator'4
            else
              if n < 658 then
                if n < 655 then
                  if n < 654 then
                    .Default_reduce_act .Prod'primary_expression'0
                  else
                    .Lookahead_act lookahead_Ninit_Nis_10
                else
                  if n < 656 then
                    .Lookahead_act lookahead_Ninit_Nis_9
                  else
                    if n < 657 then
                      .Default_reduce_act .Prod'struct_or_union'0
                    else
                      .Default_reduce_act .Prod'storage_class_specifier'0
              else
                if n < 661 then
                  if n < 659 then
                    .Default_reduce_act .Prod'type_specifier'13
                  else
                    if n < 660 then
                      .Default_reduce_act .Prod'type_specifier'10
                    else
                      .Default_reduce_act .Prod'struct_or_union'1
                else
                  if n < 662 then
                    .Default_reduce_act .Prod'type_specifier'9
                  else
                    if n < 663 then
                      .Default_reduce_act .Prod'type_specifier'0
                    else
                      .Default_reduce_act .Prod'type_qualifier_noattr'2

/-- Coq `action_table`. -/
def action_table : state →
    Action grammar noninitstate last_symb_of_non_init_state
  | .Init .Init'0 => .Lookahead_act lookahead_Init_Init_0
  | .Ninit n => action_table_aux n.val

end LCC.Cparser.Parser
