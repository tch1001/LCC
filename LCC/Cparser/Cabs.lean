/-
  LCC — Lean C Compiler
  Port of `cparser/Cabs.v` — the C abstract syntax tree produced by the
  parser ("Cabs"), before elaboration to CompCert C.

  Realization of Coq `Parameter`s (in Coq these are axiomatized and
  realized by OCaml types at extraction time; Lean needs concrete
  definitions):
  - `Parameter string : Type` (OCaml's `string`) → Lean `String`.
    The parser only stores and compares these (identifiers, textual
    representations of literals), so Lean's `String` is a faithful,
    executable stand-in.
  - `Parameter char_code : Type` (OCaml's `int64`, one character of a
    char/string literal, possibly a wide char) → Lean `Nat`.  `Nat` is
    chosen over `Char`/`UInt64` because char codes are only carried
    through (never computed with) and `Nat` is the most
    kernel-reduction-friendly carrier; over-approximating OCaml's
    `int64` range is harmless for data produced by a real lexer.
  - `Parameter loc : Type` (OCaml's `Cabshelper.loc` context info) →
    the structure `loc` below with a file name and a line number, the
    part of the OCaml record CompCert's error messages actually use.
-/

namespace LCC.Cparser

/-- Realization of Coq `Parameter string` (OCaml's string type). -/
abbrev string : Type := String

/-- Realization of Coq `Parameter char_code` (OCaml's int64, used to
    represent individual characters in literals). -/
abbrev char_code : Type := Nat

/-- Realization of Coq `Parameter loc` (context information). -/
structure loc : Type where
  /-- Source file name. -/
  filename : String
  /-- Line number (1-based). -/
  lineno : Nat
deriving Repr, DecidableEq

/-- `Cabs.floatInfo`. -/
structure floatInfo : Type where
  isHex_FI : Bool
  integer_FI : Option string
  fraction_FI : Option string
  exponent_FI : Option string
  suffix_FI : Option string

/-- `Cabs.encoding`: encoding prefix of a char/string literal. -/
inductive encoding : Type where
  | EncNone   -- no prefix
  | EncWide   -- 'L' prefix
  | EncU16    -- 'u' prefix
  | EncU32    -- 'U' prefix
  | EncUTF8   -- 'u8' prefix (strings only)

/-- `Cabs.structOrUnion`. -/
inductive structOrUnion : Type where
  | STRUCT
  | UNION

mutual

/-- `Cabs.typeSpecifier` (merges all specifiers into one type). -/
inductive typeSpecifier : Type where
  | Tvoid                               -- Type specifier ISO 6.7.2
  | Tchar
  | Tshort
  | Tint
  | Tlong
  | Tfloat
  | Tfloat16
  | Tdouble
  | Tsigned
  | Tunsigned
  | T_Bool
  | Tnamed (id : string)
  /-- `Tstruct_union`: contains a field-group list iff it is a
      definition (as opposed to a forward declaration or reference). -/
  | Tstruct_union (su : structOrUnion) (id : Option string)
      (fields : Option (List field_group)) (attrs : List attribute')
  /-- `Tenum`. -/
  | Tenum (id : Option string)
      (items : Option (List ((string × Option expression) × loc)))
      (attrs : List attribute')

/-- `Cabs.storage`. -/
inductive storage : Type where
  | AUTO | STATIC | EXTERN | REGISTER | TYPEDEF

/-- `Cabs.cvspec`. -/
inductive cvspec : Type where
  | CV_CONST
  | CV_VOLATILE
  | CV_RESTRICT
  | CV_ATTR (a : attribute')

/-- `Cabs.funspec`. -/
inductive funspec : Type where
  | INLINE | NORETURN

/-- `Cabs.spec_elem`: type specifier elements at the start of a
    declaration; the uninterpreted "word soup" is passed on to the
    compiler. -/
inductive spec_elem : Type where
  | SpecCV (cv : cvspec)                -- const/volatile
  | SpecStorage (s : storage)
  | SpecFunction (f : funspec)
  | SpecType (t : typeSpecifier)

/-- `Cabs.decl_type`: declarator types, modifying the base type given in
    the specifier (printed order: the top-level `ARRAY`/`PTR`
    constructor is the inner level of the declared type). -/
inductive decl_type : Type where
  | JUSTBASE
  /-- `ARRAY`: the `Bool` is true for 'static' array declarators. -/
  | ARRAY (t : decl_type) (cvs : List cvspec) (isStatic : Bool)
      (size : Option expression)
  | PTR (cvs : List cvspec) (t : decl_type)
  /-- `PROTO`: the `Bool` is true for variable length parameters. -/
  | PROTO (t : decl_type) (params : List parameter × Bool)
  | PROTO_OLD (t : decl_type) (names : List string)

/-- `Cabs.parameter`. -/
inductive parameter : Type where
  | PARAM (specs : List spec_elem) (id : Option string) (t : decl_type)
      (attrs : List attribute') (l : loc)

/-- `Cabs.field_group` (the optional expression is the bitfield). -/
inductive field_group : Type where
  | Field_group (specs : List spec_elem)
      (fields : List (Option name × Option expression)) (l : loc)
  | Field_group_static_assert (e : expression) (l1 : loc) (c : constant)
      (l2 : loc) (l3 : loc)

/-- `Cabs.name`: a declarator with the declared identifier pulled out
    (e.g. in `int *x`, the string is `x` and the `decl_type` is
    `PTR([], JUSTBASE)`). -/
inductive name : Type where
  | Name (id : string) (t : decl_type) (attrs : List attribute') (l : loc)

/-- `Cabs.init_name`: a declarator with an initializer. -/
inductive init_name : Type where
  | Init_name (n : name) (init : init_expression)

/-- `Cabs.binary_operator`. -/
inductive binary_operator : Type where
  | ADD | SUB | MUL | DIV | MOD
  | AND | OR
  | BAND | BOR | XOR | SHL | SHR
  | EQ | NE | LT | GT | LE | GE
  | ASSIGN
  | ADD_ASSIGN | SUB_ASSIGN | MUL_ASSIGN | DIV_ASSIGN | MOD_ASSIGN
  | BAND_ASSIGN | BOR_ASSIGN | XOR_ASSIGN | SHL_ASSIGN | SHR_ASSIGN
  | COMMA

/-- `Cabs.unary_operator`. -/
inductive unary_operator : Type where
  | MINUS | PLUS | NOT | BNOT | MEMOF | ADDROF
  | PREINCR | PREDECR | POSINCR | POSDECR

/-- `Cabs.expression`. -/
inductive expression : Type where
  | UNARY (op : unary_operator) (e : expression)
  | BINARY (op : binary_operator) (e1 e2 : expression)
  | QUESTION (c t f : expression)
  /-- `CAST`: can actually be a constructor expression. -/
  | CAST (t : List spec_elem × decl_type) (init : init_expression)
  | CALL (f : expression) (args : List expression)
  | BUILTIN_VA_ARG (e : expression) (t : List spec_elem × decl_type)
  | CONSTANT (c : constant)
  | VARIABLE (id : string)
  | EXPR_SIZEOF (e : expression)
  | TYPE_SIZEOF (t : List spec_elem × decl_type)
  | INDEX (arr idx : expression)
  | MEMBEROF (e : expression) (field : string)
  | MEMBEROFPTR (e : expression) (field : string)
  /-- C11. -/
  | ALIGNOF (t : List spec_elem × decl_type)
  | GENERIC (e : expression)
      (assocs : List (Option (List spec_elem × decl_type) × expression))
  /-- Non-standard. -/
  | BUILTIN_OFFSETOF (t : List spec_elem × decl_type) (l : List initwhat)

/-- `Cabs.constant` (the strings are the textual representations of the
    constants in the source code). -/
inductive constant : Type where
  | CONST_INT (s : string)
  | CONST_FLOAT (fi : floatInfo)
  | CONST_CHAR (enc : encoding) (chars : List char_code)
  | CONST_STRING (enc : encoding) (chars : List char_code)

/-- `Cabs.init_expression`. -/
inductive init_expression : Type where
  | NO_INIT
  | SINGLE_INIT (e : expression)
  | COMPOUND_INIT (inits : List (List initwhat × init_expression))

/-- `Cabs.initwhat`. -/
inductive initwhat : Type where
  | INFIELD_INIT (field : string)
  | ATINDEX_INIT (idx : expression)

/-- `Cabs.attribute` (primed: `attribute` is a Lean keyword). -/
inductive attribute' : Type where
  | GCC_ATTR (attrs : List gcc_attribute) (l : loc)
  | PACKED_ATTR (args : List expression) (l : loc)
  | ALIGNAS_ATTR (args : List expression) (l : loc)

/-- `Cabs.gcc_attribute`. -/
inductive gcc_attribute : Type where
  | GCC_ATTR_EMPTY
  | GCC_ATTR_NOARGS (w : gcc_attribute_word)
  | GCC_ATTR_ARGS (w : gcc_attribute_word) (args : List expression)

/-- `Cabs.gcc_attribute_word`. -/
inductive gcc_attribute_word : Type where
  | GCC_ATTR_IDENT (id : string)
  | GCC_ATTR_CONST
  | GCC_ATTR_PACKED

end

/-- `Cabs.init_name_group`: like a name group, but the declared
    variables are allowed to have initializers (e.g. `int x=1, y=2;`). -/
def init_name_group : Type := List spec_elem × List init_name

/-- `Cabs.name_group`: base type and storage common to several names
    (e.g. `int x, y;`). -/
def name_group : Type := List spec_elem × List name

/-- `Cabs.type_name`. -/
def type_name : Type := List spec_elem × decl_type

/-- `Cabs.generic_assoc`. -/
def generic_assoc : Type := Option type_name × expression

/-- `Cabs.asm_operand` (GCC extended asm). -/
inductive asm_operand : Type where
  | ASMOPERAND (constraintName : Option string) (enc : encoding)
      (constraint : List char_code) (e : expression)

/-- `Cabs.asm_flag`. -/
def asm_flag : Type := encoding × List char_code

mutual

/-- `Cabs.definition`: declaration definition (at toplevel). -/
inductive definition : Type where
  | FUNDEF (specs : List spec_elem) (n : name) (decls : List definition)
      (body : statement) (l : loc)
  /-- `DECDEF`: global variable(s), or function prototype. -/
  | DECDEF (ing : List spec_elem × List init_name) (l : loc)
  | PRAGMA (s : string) (l : loc)
  | STATIC_ASSERT (e : expression) (l1 : loc) (c : constant) (l2 : loc)
      (l3 : loc)

/-- `Cabs.statement`. -/
inductive statement : Type where
  | NOP (l : loc)
  | COMPUTATION (e : expression) (l : loc)
  | BLOCK (stmts : List statement) (l : loc)
  | If (c : expression) (t : statement) (f : Option statement) (l : loc)
  | WHILE (c : expression) (body : statement) (l : loc)
  | DOWHILE (c : expression) (body : statement) (l : loc)
  | FOR (init : Option for_clause) (cond : Option expression)
      (next : Option expression) (body : statement) (l : loc)
  | BREAK (l : loc)
  | CONTINUE (l : loc)
  | RETURN (e : Option expression) (l : loc)
  | SWITCH (e : expression) (body : statement) (l : loc)
  | CASE (e : expression) (s : statement) (l : loc)
  | DEFAULT (s : statement) (l : loc)
  | LABEL (id : string) (s : statement) (l : loc)
  | GOTO (id : string) (l : loc)
  | ASM (cvs : List cvspec) (enc : encoding) (template : List char_code)
      (outputs : List asm_operand) (inputs : List asm_operand)
      (flags : List (encoding × List char_code)) (l : loc)
  /-- `DEFINITION`: definition or declaration of a variable or type. -/
  | DEFINITION (d : definition)

/-- `Cabs.for_clause`. -/
inductive for_clause : Type where
  | FC_EXP (e : expression)
  | FC_DECL (d : definition)

end

end LCC.Cparser
